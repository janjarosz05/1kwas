/-
E145 (D23c): składanie wyniku r = 7 z certyfikatów liczbowych.
Dla skończonego zbioru A (n z okna B, dla których n(n+2) nie ma dzielnika pierwszego < z) i wag Richerta
w(n) = 1 − R(n(n+2))/Λ, R = richertSum, Λ = r + 1 − b:
  1. tożsamość: Σ_{n∈A} R(n(n+2)) = Σ_{p∈P} (1 − log_y p) Σ_{i=1..K} #{n ∈ A : p^i ∣ n(n+2)}
     (P = liczby pierwsze < y, n(n+2) ≤ 2^K), czyli rozkład na S = #A, U (i = 1) i E2 (i ≥ 2), jak w ls_weighted/richert_iv;
  2. jeśli #A ≥ M·S, część i = 1 ≤ M·U, część i ≥ 2 ≤ M·E2 dla pewnego M > 0 (to dają oszacowania sita, liczone poza Lean)
     i S − (U + E2)/Λ > 0, to istnieje n ∈ A z Ω(n) + Ω(n+2) ≤ r;
  3. pokrycie: gdy własność zachodzi na każdym odcinku [c_i, c_{i+1}], i ≤ N, to zachodzi na [c_0, c_{N+1}] (bez monotoniczności).
Część analityczna (oszacowania sita i arytmetyka przedziałowa) zostaje w Pythonie; tu tylko kombinatoryka i logika.
-/
import Mathlib
import TwinAnalysis.RichertWeight

namespace TwinAnalysis
open Real ArithmeticFunction Finset
open scoped ArithmeticFunction.Omega

/-- Liczby pierwsze p < y (y > 0), jako zbiór skończony. -/
noncomputable def primesBelow' (y : ℝ) : Finset ℕ :=
  (Finset.range (⌈y⌉₊)).filter (fun p => p.Prime ∧ (p : ℝ) < y)

lemma mem_primesBelow' {y : ℝ} {p : ℕ} : p ∈ primesBelow' y ↔ p.Prime ∧ (p : ℝ) < y := by
  unfold primesBelow'
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    exact Nat.lt_ceil.mpr h.2

/-- Suma Richerta po stałym zbiorze liczb pierwszych P ⊇ {p < y}. -/
lemma richertSum_eq_sum_primesBelow (N : ℕ) (y : ℝ) :
    richertSum N y = ∑ p ∈ primesBelow' y, (N.factorization p : ℝ) * (1 - logb y p) := by
  unfold richertSum
  apply Finset.sum_subset
  · intro p hp
    rw [Finset.mem_filter] at hp
    rw [mem_primesBelow']
    exact ⟨Nat.prime_of_mem_primeFactors hp.1, hp.2⟩
  · intro p hp hnot
    rw [mem_primesBelow'] at hp
    have : p ∉ N.primeFactors := by
      intro h
      exact hnot (Finset.mem_filter.mpr ⟨h, hp.2⟩)
    rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]
    simp

/-- ν_p(N) jako liczba i ∈ [1, K] z p^i ∣ N, gdy N ≤ 2^K. -/
lemma factorization_eq_card_Icc {N p K : ℕ} (hp : p.Prime) (hN : N ≠ 0) (hK : N ≤ 2 ^ K) :
    N.factorization p = #{i ∈ Icc 1 K | p ^ i ∣ N} := by
  rw [Nat.factorization_eq_card_pow_dvd N hp, Nat.Ico_filter_pow_dvd_eq hp hN]
  exact hK.trans (Nat.pow_le_pow_left hp.two_le K)

/-- Tożsamość rozkładu: Σ_{n∈A} R(n(n+2)) = Σ_p (1 − log_y p) Σ_{i=1..K} #{n ∈ A : p^i ∣ n(n+2)}. -/
theorem sum_richertSum_eq (A : Finset ℕ) (y : ℝ) (K : ℕ)
    (hA : ∀ n ∈ A, n * (n + 2) ≠ 0 ∧ n * (n + 2) ≤ 2 ^ K) :
    ∑ n ∈ A, richertSum (n * (n + 2)) y =
      ∑ p ∈ primesBelow' y, (1 - logb y p) *
        ∑ i ∈ Icc 1 K, (#{n ∈ A | p ^ i ∣ n * (n + 2)} : ℝ) := by
  simp_rw [richertSum_eq_sum_primesBelow]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [mem_primesBelow'] at hp
  rw [mul_comm, Finset.sum_mul]
  have key : ∀ n ∈ A, ((n * (n + 2)).factorization p : ℝ) =
      ∑ i ∈ Icc 1 K, (if p ^ i ∣ n * (n + 2) then (1 : ℝ) else 0) := by
    intro n hn
    rw [factorization_eq_card_Icc hp.1 (hA n hn).1 (hA n hn).2, Finset.sum_boole]
  rw [Finset.sum_congr rfl (fun n hn => by rw [key n hn, Finset.sum_mul])]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, Finset.sum_boole]

/-- Dodatnia suma wag Richerta po A daje n ∈ A z Ω(n) + Ω(n+2) ≤ r. -/
theorem exists_of_richert_sum_pos (A : Finset ℕ) (r : ℕ) {y b : ℝ} (hy : 1 < y)
    (hΛ : 0 < (r : ℝ) + 1 - b)
    (hA : ∀ n ∈ A, n ≠ 0 ∧ ((n * (n + 2) : ℕ) : ℝ) ≤ y ^ b)
    (hpos : 0 < ∑ n ∈ A, (1 - richertSum (n * (n + 2)) y / ((r : ℝ) + 1 - b))) :
    ∃ n ∈ A, Ω n + Ω (n + 2) ≤ r := by
  have h0 : ∑ n ∈ A, (0 : ℝ) < ∑ n ∈ A, (1 - richertSum (n * (n + 2)) y / ((r : ℝ) + 1 - b)) := by
    simpa using hpos
  obtain ⟨n, hn, hw⟩ := Finset.exists_lt_of_sum_lt h0
  refine ⟨n, hn, ?_⟩
  have hn0 := (hA n hn).1
  have h := richert_weight_pos (n * (n + 2)) r hy (by positivity) (hA n hn).2 hΛ hw
  rwa [cardFactors_mul hn0 (by omega)] at h

/-- Składanie z certyfikatów: #A ≥ M·S, część i = 1 ≤ M·U, część i ≥ 2 ≤ M·E2, M > 0, S − (U + E2)/Λ > 0
⇒ istnieje n ∈ A z Ω(n) + Ω(n+2) ≤ r. -/
theorem exists_of_certificate (A : Finset ℕ) (r K : ℕ) {y b M S U E2 : ℝ} (hy : 1 < y)
    (hΛ : 0 < (r : ℝ) + 1 - b)
    (hA : ∀ n ∈ A, n ≠ 0 ∧ ((n * (n + 2) : ℕ) : ℝ) ≤ y ^ b ∧ n * (n + 2) ≤ 2 ^ K)
    (hM : 0 < M) (hS : M * S ≤ (#A : ℝ))
    (hU : ∑ p ∈ primesBelow' y, (1 - logb y p) * (#{n ∈ A | p ∣ n * (n + 2)} : ℝ) ≤ M * U)
    (hE : ∑ p ∈ primesBelow' y, (1 - logb y p) *
        ∑ i ∈ Icc 2 K, (#{n ∈ A | p ^ i ∣ n * (n + 2)} : ℝ) ≤ M * E2)
    (hW : 0 < S - (U + E2) / ((r : ℝ) + 1 - b)) :
    ∃ n ∈ A, Ω n + Ω (n + 2) ≤ r := by
  apply exists_of_richert_sum_pos A r hy hΛ (fun n hn => ⟨(hA n hn).1, (hA n hn).2.1⟩)
  set L := (r : ℝ) + 1 - b with hLdef
  have hsplit : ∀ p : ℕ, ∑ i ∈ Icc 1 K, (#{n ∈ A | p ^ i ∣ n * (n + 2)} : ℝ) ≤
      (#{n ∈ A | p ∣ n * (n + 2)} : ℝ) + ∑ i ∈ Icc 2 K, (#{n ∈ A | p ^ i ∣ n * (n + 2)} : ℝ) := by
    intro p
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      simp
    · have : Icc 1 K = insert 1 (Icc 2 K) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp)]
      simp
  have hid := sum_richertSum_eq A y K (fun n hn => ⟨by
      have := (hA n hn).1; positivity, (hA n hn).2.2⟩)
  -- część dodatnich wag: 1 − log_y p ≥ 0 dla p < y
  have hw0 : ∀ p ∈ primesBelow' y, 0 ≤ 1 - logb y p := by
    intro p hp
    rw [mem_primesBelow'] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
    have : logb y p < 1 := by
      rw [logb_lt_iff_lt_rpow hy hp0, Real.rpow_one]; exact hp.2
    linarith
  have hR : ∑ n ∈ A, richertSum (n * (n + 2)) y ≤ M * U + M * E2 := by
    rw [hid]
    calc ∑ p ∈ primesBelow' y, (1 - logb y p) *
          ∑ i ∈ Icc 1 K, (#{n ∈ A | p ^ i ∣ n * (n + 2)} : ℝ)
        ≤ ∑ p ∈ primesBelow' y, ((1 - logb y p) * (#{n ∈ A | p ∣ n * (n + 2)} : ℝ) +
            (1 - logb y p) * ∑ i ∈ Icc 2 K, (#{n ∈ A | p ^ i ∣ n * (n + 2)} : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hp
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (hsplit p) (hw0 p hp)
      _ = _ := Finset.sum_add_distrib
      _ ≤ M * U + M * E2 := add_le_add hU hE
  have hsum : ∑ n ∈ A, (1 - richertSum (n * (n + 2)) y / L) =
      (#A : ℝ) - (∑ n ∈ A, richertSum (n * (n + 2)) y) / L := by
    rw [Finset.sum_sub_distrib, Finset.sum_div]
    simp
  rw [hsum]
  have h1 : (∑ n ∈ A, richertSum (n * (n + 2)) y) / L ≤ M * ((U + E2) / L) := by
    rw [div_le_iff₀ hΛ]
    have : M * ((U + E2) / L) * L = M * U + M * E2 := by field_simp
    linarith
  have h2 : 0 < M * (S - (U + E2) / L) := mul_pos hM hW
  nlinarith

/-- Pokrycie odcinkami: P na każdym [c_i, c_{i+1}] (i ≤ N) ⇒ P na [c_0, c_{N+1}] (monotoniczność c niepotrzebna). -/
theorem cover_of_steps (c : ℕ → ℝ) (P : ℝ → Prop) :
    ∀ N : ℕ, (∀ i ≤ N, ∀ x, c i ≤ x → x ≤ c (i + 1) → P x) → ∀ x, c 0 ≤ x → x ≤ c (N + 1) → P x := by
  intro N
  induction N with
  | zero =>
    intro h x h0 h1
    exact h 0 le_rfl x h0 h1
  | succ N ih =>
    intro h x h0 h1
    by_cases hx : x ≤ c (N + 1)
    · exact ih (fun i hi => h i (by omega)) x h0 hx
    · exact h (N + 1) le_rfl x (le_of_lt (not_le.mp hx)) h1

/-- Siatka E142/E145: log10 m w [16, 36] krokiem 1/4 (80 odcinków). -/
theorem cover_grid_16_36 (P : ℝ → Prop)
    (h : ∀ i : ℕ, i ≤ 79 → ∀ x : ℝ, 16 + (i : ℝ) / 4 ≤ x → x ≤ 16 + ((i + 1 : ℕ) : ℝ) / 4 → P x) :
    ∀ x : ℝ, 16 ≤ x → x ≤ 36 → P x := by
  intro x h0 h1
  have := cover_of_steps (fun i : ℕ => 16 + (i : ℝ) / 4) P 79 h x (by simpa using h0) (by norm_num; linarith)
  exact this

end TwinAnalysis
