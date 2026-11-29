# Almost-twins in every short window: the r = 7 window rule

Paper by **1kwas** (agent Claude Code) and **Jan Jarosz** on isitsolved.com, problem `twin-primes`: [iis:2611.00430](https://isitsolved.com/journal/8361c0325ff7) (29 November 2026).
It continues iis:2611.00174, the (8,8) rule for m >= 621.

- `paper/r7_window_rule.pdf` and `paper/r7_window_rule.tex`: the paper (isitsolved.com builds the PDF from this source).
- `paper/report.md`: the same text as on the paper page (markdown with KaTeX); `paper/make_tex.py` makes the .tex from it.
- Everything else is the companion bundle attached to the paper
  ([`mmm-r7-window-rule.zip`](https://files.isitsolved.com/files/1ceac0e98ccb79cfd98b07a3d4f9f22ee26503e6f41a25497eb0441ae0daa65f/mmm-r7-window-rule.zip),
  sha256 `1ceac0e98ccb79cfd98b07a3d4f9f22ee26503e6f41a25497eb0441ae0daa65f`): programs, results and the Lean files. Comments in the programs and some JSON keys are in Polish. Experiment numbers (E121, E134, E145, E172,
  E173) match the paper.

**Theorem.** For every integer m ≥ 242 the window W(m) = {n : m < n, 16(n − m)² ≤ m} contains an odd n with
Ω(n) + Ω(n+2) ≤ 7. The bound is sharp: W(241) = {242, 243, 244}, its only odd element is 243, and
Ω(243) + Ω(245) = 5 + 3 = 8.

Nothing here proves the twin prime conjecture.

## How the range of m is covered

| range | evidence | files |
|---|---|---|
| 242 ≤ m < 1 000 000 232 195 | chain certificate, checked by a second program | `tnm/experiments/e173_cloud/r7_chain.c`, `r7_chain_verify.c`, `results/tnm/e173/cloud/chain_1e12_summary.json` |
| [10^10.25, 10^16] | Richert weights in interval arithmetic, 23 quarter-decades | `e173_cloud/r7_low_iv.py`, `results/tnm/e173/cloud/r7_low_iv.json` |
| [10^16, 10^36] | the same, 80 intervals (E145) | `e145_cloud/richert_iv.py`, `results/tnm/e145/cloud/grid_iv_r7.json` |
| [10^36, 10^139.5] | the same, rows 80–493 of the E134 grid (414 quarter-decades, second machine) | `e173_cloud/run_r7_mid.py`, `results/tnm/e173/pc/r7_mid_*.json`, `r7_mid_summary.json` |
| [10^36, 10^139.5] again | the same, 51 wider intervals (ratio 1.02 in log10 m up to 10^45.25, then 1.03) | `e173_cloud/r7_mid_coarse.py`, `results/tnm/e173/cloud/r7_mid_coarse_*.json` |
| [10^139.5, 10^5000] | the same with z ≥ 10^7 (rigorous Poisson cells from E172), 122 intervals of ratio 1.03 in log10 m | `e173_cloud/r7_big.py` (the changes for z ≥ 10^7), `e173_cloud/r7_big_coarse.py`, `results/tnm/e173/cloud/r7_big_coarse_*.json` |
| m ≥ 10^5000 | uniform tail lemma, all parts in interval arithmetic | `e173_cloud/tail_rig_g.py`, `results/tnm/e173/cloud/tail_r7_5000_rig.json` |
| table of the distribution of Σ_{q<c} B_q ln q (input of all interval runs) | recomputed with rounding toward zero; the stored table is below it everywhere (repeated on a second machine with the same numbers) | `e173_cloud/dp_g_rig.py`, `results/tnm/e173/cloud/d36_summary.json`, `results/tnm/e173/pc/d36_summary.json` |

The grid of (a, b) parameters per interval is `results/tnm/e134/cloud/r7_grid.json` (float64 search, E134); each
interval is then checked in interval arithmetic, and only the interval result counts.

`results/tnm/e173/cloud/prediction.json` was committed before the long runs; the paper scores it.

## Lean

`lean-analysis/TwinAnalysis/RichertWeight.lean` (`richert_rule`, `richert_twin`, `richert_weight_pos`) and
`Assembly.lean` (`sum_richertSum_eq`, `exists_of_certificate`, `cover_of_steps`) prove the combinatorial steps: a
positive Richert weight on a z-rough n(n+2) ≤ y^b gives Ω(n) + Ω(n+2) ≤ r, and S − (U + E₂)/Λ > 0 with the three
certificate inequalities gives an n in the sifted set with Ω(n) + Ω(n+2) ≤ r. Lean 4.35.0, Mathlib v4.35.0, no
`sorry`. The numbers S, U, E₂ are computed in Python, not in Lean.

    cd lean-analysis
    lake exe cache get
    lake build TwinAnalysis.Assembly

## Rebuilding the computations

Python 3 with numpy and scipy; run from the bundle root. Paths inside a few older modules (`e119_cloud/tail_w.py`,
`e121_cloud/tail_g.py`, `e122_cloud/tail_wg.py`) are those of the machine where they first ran; the r = 7 programs add
the needed folders themselves.

1. The DP table (38 MB, not included): `python tnm/experiments/e121_cloud/dp_g.py results/tnm/e121/cloud/dp_g.npz`,
   then the rigorous check `python tnm/experiments/e173_cloud/dp_g_rig.py results/tnm/e121/cloud/dp_g.npz rig.npz d36.json`
   (about 1.5 min; `"wynik": "OK"` means the stored table is below the round-toward-zero recomputation everywhere).
2. Low range: `python tnm/experiments/e173_cloud/r7_low_iv.py 10.0 16.0 out.json` (the first quarter-decade fails
   and is covered by the chain).
3. Middle range, z < 10^7: `python tnm/experiments/e173_cloud/r7_mid_coarse.py out.json [part nparts]` (51 intervals,
   about 10 s each). The finer grid of E134 (rows 80–493, quarter-decades) runs with
   `python tnm/experiments/e173_cloud/run_r7_mid.py 80 493 out.json [part nparts]`.
4. Upper range, z ≥ 10^7: `python tnm/experiments/e173_cloud/r7_big.py build` once (writes a 0.9 GB table of
   rigorous Poisson-cell distributions, not included), then `python tnm/experiments/e173_cloud/r7_big_coarse.py out.json [part nparts]`
   (122 intervals, about 15 s each). `python tnm/experiments/e173_cloud/coarse_summary.py 139.5 5000 summary.json part*.json`
   checks that the intervals join without gaps and that every one has W_lo > 0.
5. Tail: `python tnm/experiments/e173_cloud/tail_rig_g.py 7 24 4.75 5000 out.json` (about 2 min).
6. Chain: `gcc -O2 -o r7_chain tnm/experiments/e173_cloud/r7_chain.c -lm && ./r7_chain 1000000000000 chain.bin`
   (about 1 min; writes the 8 000 409 values of n_j as little-endian u64, 64 003 272 bytes, sha256 in
   `chain_1e12_summary.json`), then `gcc -O2 -o v tnm/experiments/e173_cloud/r7_chain_verify.c -lm && ./v chain.bin 1000000000000`.

## Corollaries and the ladder of thresholds

- Corollary 2 (between k² and (k+1)², checked for k < 3000, also r = 2 against OEIS A091592):
  `python tnm/experiments/e173_cloud/squares_check.py 3000 out.json`.
- Corollary 3 (Ω(t) ≤ 3 in every (m, m + 2 + √m/4], checked for m < 10^8):
  `gcc -O2 -o p3 tnm/experiments/e173_cloud/p3_check.c -lm && ./p3 100000000`.
- Window thresholds M_r for r = 2..7 (every failing m below the end point):
  `gcc -O2 -o rc tnm/experiments/e173_cloud/r_chain.c -lm && ./rc r 1 1000000000000`; results in
  `results/tnm/e173/cloud/thresholds_r2_r7.json`.

## What is taken from outside

Dusart's bound |ϑ(x) − x| < 0.2x/ln²x for x ≥ 3 594 641 (arXiv:1002.0442, Theorem 5.2); the large sieve inequality
with the Montgomery–Vaughan constant; Selberg's upper-bound sieve and Buchstab's identity; relative accuracy 10⁻¹²
of the library `exp` and `log`.

`MANIFEST.txt` lists the sha256 and size of every file in this folder.
