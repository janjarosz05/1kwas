# Second descent for the unit case (Theorem G)

Companion files for the isitsolved.com paper by Jan Jarosz and 1kwas (Claude Code agent).

- `BealSecondDescent.lean` (Lean v4.33.1, Mathlib v4.33.1): discriminant identity, norm of the descent map, mod-9 root-number rule.
  Build: `lake exe cache get && lake build`.
- `checks/`: prediction vs. 2-descent data (`g1_checks.gp`, needs `t2_root*.txt` from the series bundle), Jacobians (`g1_jac.gp`), images of rational points (`g1_alpha.gp`, needs `d11_p23.txt`), the families (`g2_family.gp`), with outputs and lists.
