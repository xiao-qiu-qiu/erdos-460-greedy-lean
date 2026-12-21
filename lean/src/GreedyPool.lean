import GreedyStability

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset
open scoped Classical

noncomputable section
namespace Erdos460.Exchange

variable {b : Bool} {n t y d e p r : ℕ} {A : Finset ℕ}

def oddPool (t : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ t.primesBelow, if p = 2 then 0 else 1 / (2*(p : ℝ)+x)

theorem price_mono (r : ℕ) {x y : ℕ} (h : x ≤ y) : price r x ≤ price r y := by
  unfold price
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨h1,h2⟩ := Nat.mem_primesBelow.mp hp
    exact Nat.mem_primesBelow.mpr ⟨by omega,h2⟩
  intros
  positivity

theorem thresholds :
    (price 1 y ≤ 1 ↔ y < 14) ∧ (price 2 y ≤ 1/2 ↔ y < 7) := by
  have h13 : price 1 13 ≤ 1 := by
    rw [price,show Nat.primesBelow (13+1-1) = {2,3,5,7,11} by decide]
    norm_num
  have h14 : 1 < price 1 14 := by
    rw [price,show Nat.primesBelow (14+1-1) = {2,3,5,7,11,13} by decide]
    norm_num
  have h6 : price 2 6 ≤ 1/2 := by
    rw [price,show Nat.primesBelow (6+1-2) = {2,3} by decide]
    norm_num
  have h7 : 1/2 < price 2 7 := by
    rw [price,show Nat.primesBelow (7+1-2) = {2,3,5} by decide]
    norm_num
  constructor
  · constructor
    · intro h
      by_contra! hy
      exact h14.not_ge ((price_mono 1 hy).trans h)
    exact fun h => (price_mono 1 (show y ≤ 13 by omega)).trans h13
  constructor
  · intro h
    by_contra! hy
    exact h7.not_ge ((price_mono 2 hy).trans h)
  exact fun h => (price_mono 2 (show y ≤ 6 by omega)).trans h6

/-- The tangent as a function of 1/x, taken at x = 9. -/
theorem tangent {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    1 / (a+x) ≤ a / (a+9)^2 + 81 / (a+9)^2 * (1/x) := by
  field_simp
  nlinarith only [mul_nonneg ha.le (sq_nonneg (x - 9))]

theorem small_scaled {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (h : y * oddPool t y ≤ 1) : oddPool t x ≤ 1/x := by
  have hy := hx.trans_le hxy
  rw [le_div_iff₀ hx, mul_comm]
  apply le_trans _ h
  unfold oddPool
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro p hp
  split
  · simp
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hxy hp0]

theorem pool_gap {x : ℝ} (hx : 0 < x) (ht : t ≤ y) :
    price 1 t - oddPool t x ≤ price 1 y - oddPool y x := by
  rw [price, price, Nat.add_sub_cancel, Nat.add_sub_cancel, oddPool, oddPool,
    ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨h1,h2⟩ := Nat.mem_primesBelow.mp hp
    exact Nat.mem_primesBelow.mpr ⟨by omega,h2⟩
  intro p hp _
  have h : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesBelow hp
  apply sub_nonneg.mpr
  split
  · positivity
  exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)

/-- Three exact, overlapping bounds. In the last interval the gap
to the full prime sum can only increase beyond 24. -/
theorem medium_pools {x : ℝ} (hx : 0 < x) :
    oddPool 8 x - 1/x < price 1 18 - 1 ∧
    oddPool 12 x - 1/x < price 1 20 - 1 ∧
    oddPool 24 x - 1/x < price 1 24 - 1 := by
  have h3 := tangent (a := 6) (by norm_num) hx
  have h5 := tangent (a := 10) (by norm_num) hx
  have h7 := tangent (a := 14) (by norm_num) hx
  have h11 := tangent (a := 22) (by norm_num) hx
  have h13 := tangent (a := 26) (by norm_num) hx
  have h17 := tangent (a := 34) (by norm_num) hx
  have h19 := tangent (a := 38) (by norm_num) hx
  have h23 := tangent (a := 46) (by norm_num) hx
  have h0 : 0 ≤ x⁻¹ := by positivity
  norm_num at h3 h5 h7 h11 h13 h17 h19 h23
  have p8 : Nat.primesBelow 8 = {2,3,5,7} := by decide
  have p12 : Nat.primesBelow 12 = {2,3,5,7,11} := by decide
  have p18 : Nat.primesBelow 18 = {2,3,5,7,11,13,17} := by decide
  have p20 : Nat.primesBelow 20 = {2,3,5,7,11,13,17,19} := by decide
  have p24 : Nat.primesBelow 24 = {2,3,5,7,11,13,17,19,23} := by decide
  unfold oddPool price
  simp only [Nat.add_sub_cancel,p8,p12,p18,p20,p24]
  constructor
  · norm_num
    linarith only [h0,h3,h5,h7]
  constructor
  · norm_num
    linarith only [h0,h3,h5,h7,h11]
  norm_num
  linarith only [h0,h3,h5,h7,h11,h13,h17,h19,h23]

end Erdos460.Exchange
