# Checks for the hand proof of MC(P_3)=5 (Proposition 7.4 of the revised paper).
import itertools
# ---------- 1. identities on all 2^12 inputs ----------
def bits(v,k): return [(v>>i)&1 for i in range(k)]
def maj(a,b,c): return (a&b)^(a&c)^(b&c)
ok=True
for x,y,z,w in itertools.product(range(8),repeat=4):
    X,Y,Z,W=bits(x,3),bits(y,3),bits(z,3),bits(w,3)
    A1=maj(X[0],Y[0],Z[0]); E1=maj(X[0],Y[0],W[0])
    A2=maj(X[1],Y[1],Z[1])^((X[1]^Y[1]^Z[1])&A1)
    E2=maj(X[1],Y[1],W[1])^((X[1]^Y[1]^W[1])&E1)
    SA=bits((x+y+z)%8,3); SE=bits((x+y+w)%8,3)
    ok &= SA==[X[0]^Y[0]^Z[0], X[1]^Y[1]^Z[1]^A1, X[2]^Y[2]^Z[2]^A2]
    ok &= SE==[X[0]^Y[0]^W[0], X[1]^Y[1]^W[1]^E1, X[2]^Y[2]^W[2]^E2]
print("1. output formulas:", ok)
# ---------- truth tables on the 8 variables of columns 0 and 1 ----------
# variable order: x0,y0,z0,w0,x1,y1,z1,w1
N=8; P=1<<N; FULL=(1<<P)-1
def tt(f):
    v=0
    for p in range(P):
        if f([(p>>i)&1 for i in range(N)]): v|=1<<p
    return v
var=[tt(lambda b,i=i:b[i]) for i in range(N)]
x0,y0,z0,w0,x1,y1,z1,w1=var
def AND(a,b): return a&b
def MAJ(a,b,c): return (a&b)^(a&c)^(b&c)
A1=MAJ(x0,y0,z0); E1=MAJ(x0,y0,w0)
A2=MAJ(x1,y1,z1)^((x1^y1^z1)&A1); E2=MAJ(x1,y1,w1)^((x1^y1^w1)&E1)
class Space:
    def __init__(s,vecs): s.b={}; [s.add(v) for v in vecs]
    def red(s,v):
        while v:
            p=v.bit_length()-1
            if p in s.b: v^=s.b[p]
            else: return v
        return 0
    def add(s,v):
        v=s.red(v)
        if v: s.b[v.bit_length()-1]=v; return True
        return False
Aff=[FULL]+var
dimA=len(Space(Aff).b)
dV=len(Space(Aff+[A1,E1,A2,E2]).b)-dimA
print("2. dim V mod Aff =",dV, "(expect 4); dim V2 mod Aff =", len(Space(Aff+[A1,E1]).b)-dimA)
# ---------- 3. exhaustive check of the key step ----------
SV=Space(Aff+[A1,E1,A2,E2]); SV2=Space(Aff+[A1,E1])
affs=[]
for m in range(1<<(N+1)):
    v=FULL if m&1 else 0
    for i in range(N):
        if (m>>(i+1))&1: v^=var[i]
    affs.append(v)
Us=[0,A1,E1,A1^E1]
Ls=[l^u for l in affs for u in Us]           # all elements of Aff + V2
inV=inV2=0; bad=0
for L in Ls:
    for R in Ls:
        g=L&R
        if SV.red(g)==0:
            inV+=1
            if SV2.red(g)==0: inV2+=1
            else: bad+=1
print("3. products (λ+Φ)(μ+Φ'), Φ,Φ' in V2:", len(Ls)**2, "| in V+Aff:", inV, "| of these not in V2+Aff:", bad)
# ---------- 4. the linear-algebra core ----------
MA=MAJ(x1,y1,z1); ME=MAJ(x1,y1,w1)
lin1=[]
for m in range(16):
    v=0
    for i in range(4):
        if (m>>i)&1: v^=var[4+i]
    lin1.append(v)
S0=Space(Aff); hits=[]
for g,d in [(1,0),(0,1),(1,1)]:
    target=(MA if g else 0)^(ME if d else 0)
    for l in lin1:
        for r in lin1:
            if S0.red((l&r)^target)!=0: continue   # (i) fails
            for a,a2,b,b2 in itertools.product((0,1),repeat=4):
                c1=(l if a2 else 0)^(r if a else 0); c2=(l if b2 else 0)^(r if b else 0)
                if c1==((x1^y1^z1) if g else 0) and c2==((x1^y1^w1) if d else 0): hits.append((g,d))
print("4. solutions of (i)+(ii) with (r,s)≠(0,0):", len(hits))
# spans of factor pairs
for name,Q in [("M_A",MA),("M_E",ME),("M_A+M_E",MA^ME)]:
    spans=set()
    for l in range(16):
        for r in range(16):
            if S0.red((lin1[l]&lin1[r])^Q)==0: spans.add(frozenset({0,l,r,l^r}))
    print("   factor spans of",name,":",[sorted(s) for s in spans])
