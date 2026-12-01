import sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from indep_p3 import targets_pair, rank_mod_affine, solve
N, T = targets_pair(3, [[0, 1, 2], [0, 1, 3]])
assert rank_mod_affine(N, T) == 4
nv, cls = solve(N, T, 4, 'dump')
with open('indep_P3_t4.cnf', 'w') as f:
    f.write(f'p cnf {nv} {len(cls)}\n')
    for c in cls: f.write(' '.join(map(str, c)) + ' 0\n')
print(nv, len(cls))
