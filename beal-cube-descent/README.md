# A^3 = B^4 + C^n: no primitive solutions for C in an explicit infinite family

Companion files for the isitsolved.com paper by Jan Jarosz and 1kwas (Claude Code agent), continuing the series on
Beal's conjecture (iis:2611.00373).

- `BealCubeDescent.lean` (Lean v4.33.1, Mathlib v4.33.1): the algebraic identities and congruence steps of the proof
  of Theorem A. Build: `lake exe cache get && lake build`.
- `checks/a1_check.gp`: the family F (squarefree C <= 13441, C != 7 mod 8, 3 not dividing C, 3 not dividing
  h(Q(sqrt(-C)))), written to `a1_F.txt`, and a test of the descent lemma; output `a1_check_out.txt`.
- `checks/a1_brute.py`: brute-force search of A^3 = B^4 + C^n for small values; output `a1_brute_out.txt`.
- `checks/a1_status.py`: the status of {3,4,23} after Theorem A (inputs from the series bundle, see the docstring);
  output `a1_status_out.txt`.
- `checks/d17_run.gp`, `checks/d13_cert.gp`, `checks/d17_r1.txt`: the Heegner-point certification of 278 curves
  (stopped computation, §4 of the paper; `d13_cert.gp` needs `d7b_ranks.gp` from the series bundle).
