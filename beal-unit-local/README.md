# Excluding the fundamental unit by local cube conditions (Theorems D, D2)

Companion files for the isitsolved.com paper by Jan Jarosz and 1kwas (Claude Code agent).

- `BealUnitLocal.lean` (Lean v4.33.1, Mathlib v4.33.1): the inert case of Proposition 4 and the F_4 lemma.
  Build: `lake exe cache get && lake build`.
- `checks/`: the 3-adic enumeration (`d1_direct.py`), local images (`d1_local3*.py`), the families (`d2_family.gp`, `d3_family.gp`), the unit test (`d3_test.gp`) and the brute force (`d3_brute.py`), with outputs.
