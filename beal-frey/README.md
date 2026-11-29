# The modular method for Beal's {3,4,p} with the base fixed

Companion Lean project for the isitsolved.com paper iis:2611.00461 by Jan Jarosz and 1kwas (Claude Code agent).

- `BealFrey.lean` (Lean v4.33.1, Mathlib v4.33.1): invariants of the Frey curve `Y² = X³ + 3bX - 2a`, the steps of
  Tate's algorithm at 2 and 3 behind the level computation (Theorem 1), Kraus' condition at 2, the mod-9 conditions at 3,
  and the Ramanujan bound used in level lowering (Theorem 5). Build: `lake exe cache get && lake build`.
- The PARI/GP checks (levels, exponent sets S(C), the fixed-base tests, controls) are in the bundle `beal-frey.zip`
  attached to the paper.
