import Mathlib
import BealPartial

/-!
# Beal's conjecture under the hypothesis `c < rad(abc)²` (question D1)

`RadSq`: every coprime `a + b = c` has `c < rad(abc)²`. This is a weak explicit form of the abc conjecture; every
known abc triple satisfies it (the largest known quality is 1.6299 < 2), and Baker's explicit abc conjecture implies
it (see the paper). Under `RadSq`, Beal holds for every signature with `1/x + 1/y + 1/z ≤ 1/2`, i.e.
`2(xy + yz + zx) ≤ xyz` (`beal_of_radSq`), for example whenever all exponents are at least 6.

The key inequality, without any hypothesis: for `A^x + B^y = C^z` with `A, B ≥ 1`,
`(ABC)^(xyz) < (C^z)^(xy + yz + zx)` (`abc_sharp`). With `rad(A^x B^y C^z) = rad(ABC) ≤ ABC` this says that the
abc triple `(A^x, B^y, C^z)` has quality greater than `1/(1/x + 1/y + 1/z)`.
-/

namespace BealAbc

open BealPartial

/-- The radical: the product of the distinct prime factors. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem rad_le {n : ℕ} (hn : n ≠ 0) : rad n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

theorem rad_pow_mul {A B C x y z : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) : rad (A ^ x * B ^ y * C ^ z) = rad (A * B * C) := by
  unfold rad
  rw [Nat.primeFactors_mul (mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB)) (pow_ne_zero _ hC),
    Nat.primeFactors_mul (pow_ne_zero _ hA) (pow_ne_zero _ hB), Nat.primeFactors_pow _ hx,
    Nat.primeFactors_pow _ hy, Nat.primeFactors_pow _ hz, Nat.primeFactors_mul (mul_ne_zero hA hB) hC,
    Nat.primeFactors_mul hA hB]

/-- The hypothesis `c < rad(abc)²` for every coprime `a + b = c`. -/
def RadSq : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b → c < rad (a * b * c) ^ 2

/-- `(ABC)^(xyz) < (C^z)^(xy + yz + zx)` for every solution with `A, B ≥ 1` and positive exponents. -/
theorem abc_sharp {A B C x y z : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : A ^ x + B ^ y = C ^ z) : (A * B * C) ^ (x * y * z) < (C ^ z) ^ (x * y + y * z + z * x) := by
  have hAx0 : 0 < A ^ x := Nat.pos_of_ne_zero (pow_ne_zero x hA)
  have hBy0 : 0 < B ^ y := Nat.pos_of_ne_zero (pow_ne_zero y hB)
  have hAx : A ^ x < C ^ z := by omega
  have hBy : B ^ y < C ^ z := by omega
  have e1 : A ^ (x * y * z) = (A ^ x) ^ (y * z) := by rw [← pow_mul, mul_assoc]
  have e2 : B ^ (x * y * z) = (B ^ y) ^ (z * x) := by
    rw [← pow_mul]; congr 1; ring
  have e3 : C ^ (x * y * z) = (C ^ z) ^ (x * y) := by
    rw [← pow_mul]; congr 1; ring
  have i1 : (A ^ x) ^ (y * z) < (C ^ z) ^ (y * z) := Nat.pow_lt_pow_left hAx (mul_ne_zero hy hz)
  have i2 : (B ^ y) ^ (z * x) < (C ^ z) ^ (z * x) := Nat.pow_lt_pow_left hBy (mul_ne_zero hz hx)
  have hCz0 : 0 < C ^ z := lt_of_le_of_lt (Nat.zero_le _) hAx
  calc (A * B * C) ^ (x * y * z) = A ^ (x * y * z) * B ^ (x * y * z) * C ^ (x * y * z) := by
        rw [mul_pow, mul_pow]
    _ = (A ^ x) ^ (y * z) * (B ^ y) ^ (z * x) * (C ^ z) ^ (x * y) := by rw [e1, e2, e3]
    _ < (C ^ z) ^ (y * z) * (C ^ z) ^ (z * x) * (C ^ z) ^ (x * y) := by
        apply Nat.mul_lt_mul_of_lt_of_le _ le_rfl (Nat.pos_of_ne_zero (pow_ne_zero _ hCz0.ne'))
        exact Nat.mul_lt_mul_of_lt_of_le i1 i2.le (Nat.pos_of_ne_zero (pow_ne_zero _ hCz0.ne'))
    _ = (C ^ z) ^ (x * y + y * z + z * x) := by rw [← pow_add, ← pow_add]; congr 1; ring

/-- **D1.** Under `RadSq`, Beal holds for every signature with `2(xy + yz + zx) ≤ xyz`. -/
theorem beal_of_radSq (H : RadSq) {x y z : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z)
    (hs : 2 * (x * y + y * z + z * x) ≤ x * y * z) : BealFor x y z := by
  intro A B C hA hB hC hsum
  rw [gcd_triple]
  by_contra hlt
  have hle := not_lt.mp hlt
  have hg : Nat.gcd A (Nat.gcd B C) = 1 := by
    have : 0 < Nat.gcd A (Nat.gcd B C) := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hA)
    omega
  obtain ⟨hAB, -, -⟩ := coprime_of_gcd_eq_one (by omega) (by omega) (by omega) hsum hg
  have hcop : Nat.Coprime (A ^ x) (B ^ y) := Nat.Coprime.pow x y hAB
  have h1 := H (A ^ x) (B ^ y) (C ^ z) (Nat.pos_of_ne_zero (pow_ne_zero _ hA))
    (Nat.pos_of_ne_zero (pow_ne_zero _ hB)) hsum hcop
  have h2 : rad (A ^ x * B ^ y * C ^ z) ≤ A * B * C := by
    rw [rad_pow_mul hA hB hC (by omega) (by omega) (by omega)]
    exact rad_le (mul_ne_zero (mul_ne_zero hA hB) hC)
  have h3 : C ^ z < (A * B * C) ^ 2 := lt_of_lt_of_le h1 (Nat.pow_le_pow_left h2 2)
  have h4 := abc_sharp hA hB (by omega) (by omega) (by omega) hsum
  have hxyz : x * y * z ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)
  have h5 : (C ^ z) ^ (x * y * z) < ((A * B * C) ^ 2) ^ (x * y * z) := Nat.pow_lt_pow_left h3 hxyz
  have h6 : ((A * B * C) ^ 2) ^ (x * y * z) = ((A * B * C) ^ (x * y * z)) ^ 2 := by ring
  have h7 : ((A * B * C) ^ (x * y * z)) ^ 2 < ((C ^ z) ^ (x * y + y * z + z * x)) ^ 2 :=
    Nat.pow_lt_pow_left h4 (by norm_num)
  have h8 : ((C ^ z) ^ (x * y + y * z + z * x)) ^ 2 = (C ^ z) ^ (2 * (x * y + y * z + z * x)) := by ring
  have hC1 : 0 < C ^ z := Nat.pos_of_ne_zero (pow_ne_zero _ hC)
  have h9 : (C ^ z) ^ (2 * (x * y + y * z + z * x)) ≤ (C ^ z) ^ (x * y * z) := Nat.pow_le_pow_right hC1 hs
  have := lt_of_lt_of_le (((h5.trans_eq h6).trans h7).trans_eq h8) h9
  exact lt_irrefl _ this

/-- For example: under `RadSq`, Beal holds whenever all three exponents are at least 6. -/
theorem beal_of_radSq_ge_six (H : RadSq) {x y z : ℕ} (hx : 6 ≤ x) (hy : 6 ≤ y) (hz : 6 ≤ z) :
    BealFor x y z := by
  apply beal_of_radSq H (by omega) (by omega) (by omega)
  have a1 : 6 * (y * z) ≤ x * (y * z) := Nat.mul_le_mul_right _ hx
  have a2 : 6 * (z * x) ≤ y * (z * x) := Nat.mul_le_mul_right _ hy
  have a3 : 6 * (x * y) ≤ z * (x * y) := Nat.mul_le_mul_right _ hz
  nlinarith [a1, a2, a3]

/-- Under `RadSq`, Beal's conjecture follows from the signatures with `xyz < 2(xy + yz + zx)`. -/
theorem bealConjecture_of_radSq (H : RadSq)
    (Hsmall : ∀ x y z : ℕ, 3 ≤ x → 3 ≤ y → 3 ≤ z → x * y * z < 2 * (x * y + y * z + z * x) →
      BealFor x y z) : bealConjecture := by
  rw [bealConjecture_iff]
  intro x y z hx hy hz
  rcases lt_or_ge (x * y * z) (2 * (x * y + y * z + z * x)) with h | h
  · exact Hsmall x y z hx hy hz h
  · exact beal_of_radSq H hx hy hz h

end BealAbc

#print axioms BealAbc.abc_sharp
#print axioms BealAbc.beal_of_radSq
#print axioms BealAbc.beal_of_radSq_ge_six
#print axioms BealAbc.bealConjecture_of_radSq
