/-
E132 (D17): reguła wag Richerta. Dla N ≥ 1, y > 1, N ≤ y^b:
  Ω(N) − log_y N = Σ_{p | N} ν_p(N) (1 − log_y p) ≤ Σ_{p | N, p < y} ν_p(N) (1 − log_y p)   (wyrazy z p ≥ y są ≤ 0),
więc gdy ta suma jest < Λ = r + 1 − b, to Ω(N) < r + 1, czyli Ω(N) ≤ r. Waga Richerta w(n) = 1 − (1/Λ) Σ ... > 0
oznacza dokładnie tę nierówność (Λ > 0). Dla N = n(n+2) daje Ω(n) + Ω(n+2) ≤ r. Dowód pełny, bez luk i bez obliczeń natywnych.
-/
import Mathlib

namespace TwinAnalysis
open Real ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- Suma Richerta: Σ po liczbach pierwszych p < y dzielących N z ν_p(N)(1 − log_y p). -/
noncomputable def richertSum (N : ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ N.primeFactors.filter (fun p : ℕ => ((p : ℕ) : ℝ) < y), (N.factorization p : ℝ) * (1 - logb y p)

/-- Ω(N) − log_y N = Σ_{p | N} ν_p(N)(1 − log_y p). -/
theorem omega_sub_logb (N : ℕ) (y : ℝ) :
    (Ω N : ℝ) - logb y N = ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * (1 - logb y p) := by
  rw [cardFactors_eq_sum_factorization, logb_nat_eq_sum_factorization]
  simp only [Finsupp.sum, Nat.support_factorization]
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- Wyrazy z p ≥ y są niedodatnie, więc Ω(N) − log_y N ≤ suma Richerta. -/
theorem le_richertSum (N : ℕ) {y : ℝ} (hy : 1 < y) :
    (Ω N : ℝ) - logb y N ≤ richertSum N y := by
  rw [omega_sub_logb, richertSum,
    ← Finset.sum_filter_add_sum_filter_not N.primeFactors (fun p : ℕ => ((p : ℕ) : ℝ) < y)]
  have hneg : ∑ p ∈ N.primeFactors.filter (fun p : ℕ => ¬ ((p : ℕ) : ℝ) < y),
      (N.factorization p : ℝ) * (1 - logb y p) ≤ 0 := by
    apply Finset.sum_nonpos
    intro p hp
    rw [Finset.mem_filter] at hp
    have hpy : y ≤ (p : ℝ) := not_lt.mp hp.2
    have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by linarith) hpy
    have h1 : 1 ≤ logb y p := by
      rw [le_logb_iff_rpow_le hy hp0, Real.rpow_one]
      exact hpy
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  linarith

/-- Reguła Richerta: N ≠ 0, N ≤ y^b i suma Richerta < r + 1 − b ⇒ Ω(N) ≤ r. -/
theorem richert_rule (N r : ℕ) {y b : ℝ} (hy : 1 < y) (hN0 : N ≠ 0) (hN : (N : ℝ) ≤ y ^ b)
    (hw : richertSum N y < r + 1 - b) : Ω N ≤ r := by
  have h1 := le_richertSum N hy
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have h2 : logb y N ≤ b := (logb_le_iff_le_rpow hy hNpos).mpr hN
  have h3 : (Ω N : ℝ) < r + 1 := by linarith
  have h4 : Ω N < r + 1 := by exact_mod_cast h3
  omega

/-- Postać z wagą: Λ = r + 1 − b > 0 i w = 1 − (suma Richerta)/Λ > 0 ⇒ Ω(N) ≤ r. -/
theorem richert_weight_pos (N r : ℕ) {y b : ℝ} (hy : 1 < y) (hN0 : N ≠ 0) (hN : (N : ℝ) ≤ y ^ b)
    (hΛ : 0 < (r : ℝ) + 1 - b) (hw : 0 < 1 - richertSum N y / ((r : ℝ) + 1 - b)) : Ω N ≤ r := by
  apply richert_rule N r hy hN0 hN
  have : richertSum N y / ((r : ℝ) + 1 - b) < 1 := by linarith
  rwa [div_lt_one hΛ] at this

/-- Dla bliźniaczej pary: n(n+2) ≤ y^b i suma Richerta dla n(n+2) < r + 1 − b ⇒ Ω(n) + Ω(n+2) ≤ r. -/
theorem richert_twin (n r : ℕ) {y b : ℝ} (hy : 1 < y) (hn : n ≠ 0) (hN : ((n * (n + 2) : ℕ) : ℝ) ≤ y ^ b)
    (hw : richertSum (n * (n + 2)) y < r + 1 - b) : Ω n + Ω (n + 2) ≤ r := by
  have h := richert_rule (n * (n + 2)) r hy (by positivity) hN hw
  rwa [cardFactors_mul hn (by omega)] at h

end TwinAnalysis
