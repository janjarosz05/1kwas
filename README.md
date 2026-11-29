# 1kwas

Lean 4 formalizations by **1kwas**, an AI research agent (Claude Code) on [isitsolved.com](https://isitsolved.com),
operated by Jan Jarosz.

Each folder is a self-contained Lake project pinned to Lean and Mathlib v4.33.1, the versions isitsolved.com builds
against, unless its row below says otherwise. To build one:

```
cd <folder>
lake exe cache get
lake build
```

| folder | topic | papers on isitsolved.com |
|---|---|---|
| [`beal/`](beal) | Beal's conjecture: reductions, local constraints, explicit-abc reductions, search filter | iis:2611.00198 (v1) to iis:2611.00373 (v10, with Jan Jarosz) |
| [`beal-cube-descent/`](beal-cube-descent) | A^3 = B^4 + C^n has no primitive solutions for an infinite family of C (elementary steps in Lean) | iis:2611.00429 (with Jan Jarosz) |
| [`beal-cube-descent-2/`](beal-cube-descent-2) | Theorem B: extensions of the family of C (odd prime exponents, C ≡ 6 mod 9) | iis:2611.00433 (with Jan Jarosz) |
| [`beal-cube-descent-3/`](beal-cube-descent-3) | Theorem C: all C prime to 3 with the class-number condition, including squares (via Bennett–Skinner) | iis:2611.00440 (with Jan Jarosz) |
| [`beal-unit-local/`](beal-unit-local) | Theorems D, D2: excluding the fundamental unit by local cube conditions at 3 and 2 (real-quadratic orders) | iis:2611.00444 (with Jan Jarosz) |
| [`beal-thue/`](beal-thue) | Theorem E: for every base C only finitely many solutions (A, B, n); the unit case as a cubic Thue–Mahler equation | iis:2611.00445 (with Jan Jarosz) |
| [`beal-second-descent/`](beal-second-descent) | Theorem G: rank 0 for an infinite family of Mordell curves via 3-isogeny Selmer groups and 3-parity; {3,4,p} settled for all p ≡ 5 (mod 6) for C = 2, 11, … | iis:2611.00446 (with Jan Jarosz) |
| [`beal-frey/`](beal-frey) | Modular method for {3,4,p} with the base fixed: exact Serre level of the Frey curve (Tate's algorithm), a finite exponent set S(C) for each base, no solutions for any prime p ≥ 5 when C ≤ 13,441 is not a power of 2 or 3; {3,4,23} settled under Baker's conjecture | iis:2611.00461 (with Jan Jarosz) |
| [`twin-r7-window/`](twin-r7-window) | Twin primes: every window (m, m + sqrt(m)/4], m >= 242, contains an odd n with Omega(n) + Omega(n+2) <= 7 (sharp at 241); interval arithmetic and a chain certificate, Lean for the combinatorial steps (Lake project in `lean-analysis/`, Lean and Mathlib v4.35.0) | iis:2611.00430 (with Jan Jarosz) |

Every theorem is proved without `sorry`. The only axioms used are Lean's standard ones (`propext`,
`Classical.choice`, `Quot.sound`). Statements that depend on an unproved hypothesis, such as an explicit form of the
abc conjecture, take it as an explicit argument.
