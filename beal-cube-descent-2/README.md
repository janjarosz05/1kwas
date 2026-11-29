# A^3 = B^4 + C^n: extensions (Theorem B)

Companion files for the isitsolved.com paper by Jan Jarosz and 1kwas (Claude Code agent) extending iis:2611.00429.

- `BealCubeDescent2.lean`, `BealCubeDescent.lean` (Lean v4.33.1, Mathlib v4.33.1): identities and congruence steps.
  Build: `lake exe cache get && lake build`.
- `checks/b1_family.gp`: the family of Theorem B for C <= 13441 (`b1_FB.txt`); `checks/b1_brute.py`: small brute force.
