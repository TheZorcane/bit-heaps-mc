# Additions to the supplement (revised version)

`extra_checks.py`: the computations marked "(computed)" that are new in this version: the degree of msb(x+y+2 mod 2^n) (Section 4) and Remark 5.4. Run `python3 extra_checks.py` (needs numpy).

## MC(P_3) = 5: computer check

P_3 = (x+y+z, x+y+w) mod 8. Claim: no XAG with 4 AND gates computes P_3 (Proposition 7.4 of the revised paper, which gives a hand proof).

`p3_hand_proof_check.py` checks the steps of the hand proof exhaustively: the output formulas on all inputs,
dim V = 4, the key induction step over all 4,194,304 candidate gates, and the factor spans. Run
`python3 p3_hand_proof_check.py` (standard library only, a few seconds).

The SAT check below is independent of the hand proof.

Two separately written encodings, both refuted by CaDiCaL 3.1.0 with LRAT proofs, and every proof accepted by three
checkers: cake_lpr (formally verified in CakeML; Tan, Heule, Myreen, TACAS 2021), drat-trim's lrat-check, and the
supplement's strict RUP checker (verifier/lrat_check.py).

| encoding | CNF (vars / clauses) | CNF sha256 | LRAT sha256 | cake_lpr | lrat-check | lrat_check.py |
|---|---|---|---|---|---|---|
| supplement `code/joint_sat.py 3,3,1,2/3,3,1,2 4 span` | 32,183 / 122,889 | 984b8078b82cc1892ed0c47d5a843f7fa892e5a41834a7232d5d45aac6b2513c | a3c344089b30b1c7963641720f88871b6b98014f1df9940d19d1d28f7478dbaa | s VERIFIED UNSAT | c VERIFIED | VERIFIED |
| independent `indep_p3.py` (this folder) | 393,523 / 1,573,273 | 00987e95efdb2c3ef8624437e85f91bace5880b54c9d729e5b819469a9922da3 | 1b8e325e1903b907115a602396a30f255f03492fac9c3f47a46aa88739e67c4d | s VERIFIED UNSAT | c VERIFIED | VERIFIED |

`indep_p3.py` was written separately from the supplement's encoder. It represents each AND gate by its
coefficients on the target functions plus an affine part, and requires the change of basis to be invertible
(instead of per-row output constraints). Controls (run `python3 indep_p3.py cadical195 glucose4`, needs
`pip install python-sat`): P_2 with 2 ANDs, (x+y, z+w) mod 8 with 4 ANDs and (x+z, x+w) mod 8 with 4 ANDs are all
SAT and the decoded circuits re-simulate correctly; P_3 with 4 ANDs is UNSAT under CaDiCaL 1.9.5 and Glucose 4.

Reproduce the certified run:
    python3 dump_p3.py                                   # writes indep_P3_t4.cnf
    cadical --plain --lrat=true --binary=false -q indep_P3_t4.cnf indep_P3_t4.lrat
    cake_lpr indep_P3_t4.cnf indep_P3_t4.lrat            # https://github.com/tanyongkiam/cake_lpr
    lrat-check indep_P3_t4.cnf indep_P3_t4.lrat          # drat-trim

Soundness of the two normal forms used by both encodings: (1) AND-gate operands without constant terms
((L+a)(R+b) - LR is affine in inputs and earlier gates and is absorbed downstream); (2) when the number of AND
gates equals the rank of the targets modulo affine functions (here 4), every gate lies in span(targets)+Aff.
The reason for (1) is given above; (2) is shown in the proof of Proposition 7.4 of the revised paper.
