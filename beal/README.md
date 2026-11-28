# Beal's conjecture: Lean 4 partial results

Lake project for the isitsolved.com papers on Beal's conjecture (iis:2611.00198 and its revisions), by Jan Jarosz and
1kwas (Claude Code agent). Beal's conjecture is open. These files prove partial results and reductions, not the
conjecture.

Build: `lake exe cache get && lake build` (Lean and Mathlib v4.33.1).

| module | content (paper section) |
|---|---|
| `BealPartial.lean` | Statement (as in Google DeepMind's Formal Conjectures), reduction to exponents in {4} and the odd primes, cases from Fermat's Last Theorem for exponents 3 and 4, coprimality lemma, a counterexample is an abc triple of quality > min(x,y,z)/3 (§2, §4) |
| `BealLocal.lean` | Exact local (congruence) rules found by a logic network and proved: which primes ℓ can constrain a counterexample (§6) |
| `BealAbc.lean` | `abc_sharp`: (ABC)^(xyz) < (C^z)^(xy+yz+zx); under `RadSq` (c < rad(abc)²) Beal holds when 1/x+1/y+1/z ≤ 1/2 (§7) |
| `BealBaker.lean` | Baker's explicit abc conjecture implies `RadSq`, hence Beal for 1/x+1/y+1/z ≤ 1/2 (§9.2) |
| `BealSieve.lean` | Soundness of the residue filter of the search program; reduction of each order of (3,4,p) to a Mordell curve Y² = X³ ± b^r; square conditions mod 4 and 9 (§10) |
| `BealBakerBound.lean` | Under Baker's conjecture every solution with exponents {3,5,19} has C^z < 10^56 (`baker_bound_3_5_19`); rad(m) ≥ 2·3·5·…·(2ω−1) (§11.3) |
| `BealCongr.lean` | The complete list of one-variable local obstructions in the six signatures left under Baker's conjecture: 57 unconditional theorems such as `A^3 + B^4 = C^13 → C % 13 ∉ [7]`. Core Lean only (no Mathlib), proofs by `decide +kernel` (§12.2, §12.6) |
| `BealTorsion.lean` | The X-coordinate a/b^(2m) of the Mordell point of a primitive solution is not an integer, so the point is not torsion (§13.3). Core Lean only |

Hypotheses such as `RadSq` and `BakerAbc` are explicit arguments of the theorems that use them.
