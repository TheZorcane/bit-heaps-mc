"""Computations cited as (computed) in the revised paper that are not in the original supplement.

1. Section 4: the algebraic degree of the most significant bit of x+y+2 mod 2^n is 2n-4 for 4 <= n <= 8.
2. Remark 5.4: for the heap (10,0) (Hamming weight of 10 bits mod 8), every Walsh coefficient of the top
   output bit B_2 alone has 2-adic valuation >= 4 (best single-output bound 6), while some XOR of outputs
   reaches FA = 7.

Needs numpy.  Run:  python3 extra_checks.py
"""
import numpy as np


def anf(vals, N):
    a = vals.astype(np.uint8).copy()
    for i in range(N):
        a = a.reshape(-1, 2, 1 << i)
        a[:, 1, :] ^= a[:, 0, :]
        a = a.reshape(-1)
    return a


def wht(v):
    a = v.astype(np.int64).copy()
    h, n = 1, v.size
    while h < n:
        a = a.reshape(-1, 2, h)
        x, y = a[:, 0, :].copy(), a[:, 1, :].copy()
        a[:, 0, :], a[:, 1, :] = x + y, x - y
        a = a.reshape(n)
        h *= 2
    return a


def v2(x):
    x = abs(int(x))
    return (x & -x).bit_length() - 1


ok = True
for n in range(4, 9):
    N = 2 * n
    X = np.arange(1 << N, dtype=np.int64)
    s = ((X & ((1 << n) - 1)) + (X >> n) + 2) % (1 << n)
    a = anf((s >> (n - 1)) & 1, N)
    deg = max(bin(int(i)).count('1') for i in np.nonzero(a)[0])
    print(f'msb(x+y+2 mod 2^{n}): degree {deg} (expected {2 * n - 4})')
    ok &= deg == 2 * n - 4

N = 10
X = np.arange(1 << N, dtype=np.int64)
w = sum((X >> i) & 1 for i in range(N))
outs = [(w >> j) & 1 for j in range(3)]


def best(masks):
    b = 0
    for u in masks:
        f = np.zeros_like(X)
        for j in range(3):
            if u >> j & 1:
                f ^= outs[j]
        W = wht(1 - 2 * f)
        nz = np.abs(W[W != 0])
        b = max(b, N - min(v2(t) for t in np.unique(nz)))
    return b


top, allm = best([4]), best(range(1, 8))
print(f'heap (10,0): best bound from B_2 alone {top} (expected 6); from all output XORs {allm} (expected 7)')
ok &= top == 6 and allm == 7
print('EXTRA CHECKS OK' if ok else 'EXTRA CHECKS FAILED')
