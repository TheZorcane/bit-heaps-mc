"""Independent check: is there an XAG with t AND gates for a pair of sums?

Written from scratch (does not reuse the supplement's encoder). Model and normal forms:
  * gate j:  g_j = L_j * R_j, L_j and R_j are XORs of inputs and earlier gates (no constant term;
    sound: (L+a)(R+b) differs from L*R by an affine function of inputs and earlier gates, which every
    later form and every output can absorb).
  * t = rank of the targets modulo affine functions ("tight" case). Then span(g)+Aff = span(T)+Aff,
    so each gate is  g_j = sum_k s_jk T_k + (affine function of the inputs), and the matrix S = (s_jk)
    is invertible (otherwise span(g)+Aff would be smaller than span(T)+Aff).
Encoding: per row r of the truth table, g_j(r) is fixed by (s_j, a_j); L_j(r), R_j(r) are XORs;
g_j(r) = L_j(r) AND R_j(r).  S invertible  <=>  exists O with O*S = I over GF(2).
SAT answers are decoded and re-simulated on all inputs.
"""
import sys, itertools, time
from pysat.formula import IDPool
from pysat.solvers import Solver

def words(n, nw):
    return [[w * n + b for b in range(n)] for w in range(nw)]

def targets_pair(n, spec):
    """spec: list of two lists of word indices; returns (num_inputs, truth tables of nonlinear outputs)."""
    nw = 1 + max(max(s) for s in spec)
    N = nw * n
    T = []
    for s in spec:
        for bitpos in range(1, n):              # bit 0 is affine; keep bits 1..n-1
            tt = []
            for r in range(1 << N):
                tot = sum(((r >> (w * n)) & ((1 << n) - 1)) for w in s)
                tt.append((tot >> bitpos) & 1)
            T.append(tt)
    return N, T

def rank_mod_affine(N, tts):
    rows = []
    for tt in tts:
        a = list(tt)
        for i in range(N):                       # Moebius transform -> ANF
            for r in range(1 << N):
                if (r >> i) & 1:
                    a[r] ^= a[r ^ (1 << i)]
        rows.append(sum(1 << r for r in range(1 << N) if a[r] and bin(r).count('1') >= 2))
    rk = 0
    basis = []
    for v in rows:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v); rk += 1
    return rk

def solve(N, T, t, solver_name):
    pool = IDPool(); cls = []
    V = lambda *k: pool.id(k)
    F = V('false'); cls.append([-F])
    def xor_chain(lits):
        lits = [l for l in lits if l is not None]
        if not lits: return F
        cur = lits[0]
        for l in lits[1:]:
            o = pool.id(('x', len(cls), cur, l))
            cls.extend([[-o, cur, l], [-o, -cur, -l], [o, -cur, l], [o, cur, -l]])
            cur = o
        return cur
    def and2(a, b):
        o = pool.id(('a', len(cls), a, b))
        cls.extend([[-o, a], [-o, b], [o, -a, -b]])
        return o
    K = len(T)
    s = [[V('s', j, k) for k in range(K)] for j in range(t)]
    a = [[V('a', j, i) for i in range(N + 1)] for j in range(t)]          # affine part, last = const
    lam = [[[V('lam', j, sd, i) for i in range(N + j)] for sd in (0, 1)] for j in range(t)]
    # S invertible: O*S = I
    O = [[V('o', k, j) for j in range(t)] for k in range(K)]
    assert K == t
    for k in range(K):
        for l in range(K):
            prod = [and2(O[k][j], s[j][l]) for j in range(t)]
            x = xor_chain(prod)
            cls.append([x] if k == l else [-x])
    for r in range(1 << N):
        xr = [(r >> i) & 1 for i in range(N)]
        g = []
        for j in range(t):
            gj = xor_chain([s[j][k] for k in range(K) if T[k][r]] + [a[j][i] for i in range(N) if xr[i]] + [a[j][N]])
            sides = []
            for sd in (0, 1):
                terms = [lam[j][sd][i] for i in range(N) if xr[i]]
                terms += [and2(lam[j][sd][N + h], g[h]) for h in range(j)]
                sides.append(xor_chain(terms))
            # gj <-> sides0 & sides1
            cls.extend([[-gj, sides[0]], [-gj, sides[1]], [gj, -sides[0], -sides[1]]])
            g.append(gj)
    if solver_name == 'dump':
        return pool.top, cls
    t0 = time.time()
    with Solver(name=solver_name, bootstrap_with=cls) as S:
        res = S.solve()
        model = set(l for l in (S.get_model() or []) if l > 0)
    dt = time.time() - t0
    circ_ok = None
    if res:
        val = lambda v: 1 if v in model else 0
        circ_ok = True
        for r in range(1 << N):
            xr = [(r >> i) & 1 for i in range(N)]
            g = []
            for j in range(t):
                sides = []
                for sd in (0, 1):
                    v = 0
                    for i in range(N): v ^= val(lam[j][sd][i]) & xr[i]
                    for h in range(j): v ^= val(lam[j][sd][N + h]) & g[h]
                    sides.append(v)
                gj = sides[0] & sides[1]
                want = val(a[j][N])
                for k in range(K): want ^= val(s[j][k]) & T[k][r]
                for i in range(N): want ^= val(a[j][i]) & xr[i]
                if gj != want: circ_ok = False
                g.append(gj)
        # targets in span(g)+Aff follows from S invertible; double-check rank numerically
    return res, dt, len(cls), pool.top, circ_ok

if __name__ == '__main__':
    cases = [
        ('P_2 = (x+y+z, x+y+w) mod 4, t=2 [expect SAT]', 2, [[0, 1, 2], [0, 1, 3]], 2),
        ('control (x+y, z+w) mod 8, t=4 [expect SAT]', 3, [[0, 1], [2, 3]], 4),
        ('control (x+z, x+w) mod 8, t=4 [expect SAT]', 3, [[0, 1], [0, 2]], 4),
        ('P_3 = (x+y+z, x+y+w) mod 8, t=4 [claim: UNSAT]', 3, [[0, 1, 2], [0, 1, 3]], 4),
    ]
    solvers = sys.argv[1:] or ['cadical195', 'glucose4']
    for name, n, spec, t in cases:
        N, T = targets_pair(n, spec)
        rk = rank_mod_affine(N, T)
        assert rk == len(T) == t, (name, rk)
        for sv in solvers:
            res, dt, ncl, nv, ok = solve(N, T, t, sv)
            print(f'{name}: rank={rk} solver={sv} -> {"SAT" if res else "UNSAT"} '
                  f'({dt:.1f}s, {nv} vars, {ncl} clauses){"; decoded circuit re-simulated: " + str(ok) if res else ""}', flush=True)
