import GreedyRows
import GreedySquares
import GreedyLayer

open Finset

namespace Erdos460

private theorem gain_pointwise (b : Bool) {s : ℝ} (hs : 1 < s) (p n : ℕ) :
    wt s n * (gain b n p)^2 ≤
      ∑ d ∈ Icc p n, portion s p (n-d) * (1 / (d : ℝ))^2 := by
  have hnneg (d : ℕ) (_ : d ∈ Icc p n) :
      0 ≤ portion s p (n-d) * (1 / (d : ℝ))^2 :=
    mul_nonneg (portion_nonneg _ _ _) (sq_nonneg _)
  by_cases h : (row b n p).Nonempty
  · obtain ⟨d,hd⟩ := h
    obtain ⟨hlt,_,hle,hne,hmin⟩ := row_spec hd
    have single : row b n p = {d} := by
      exact eq_singleton_iff_unique_mem.mpr
        ⟨hd,fun x hx => card_le_one.mp row_unique x hx d hd⟩
    rw [gain, single, sum_singleton]
    refine le_trans ?_ (single_le_sum hnneg (mem_Icc.mpr ⟨hle,hlt.le⟩))
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [portion, ite_eq_left (And.intro hne hmin)]
    exact one_div_le_one_div_of_le
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)) _)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le n d))
        (zero_lt_one.trans hs).le)
  · rw [gain, not_nonempty_iff_eq_empty.mp h, sum_empty, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact sum_nonneg hnneg

private theorem gain_second (b : Bool) {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime)
    (N : ℕ) :
    (∑ n ∈ range (N+1), wt s n * gain b n p)^2 ≤
      restMass s 0 * (2 / (p : ℝ) * layer s p) := by
  have hmass : (∑ n ∈ range (N+1), wt s n) ≤ restMass s 0 := by
    simpa [restMass] using
      (wt_summable hs).sum_le_tsum (range (N+1)) (fun n _ => wt_nonneg s n)
  have hsquare : (∑ n ∈ range (N+1), wt s n * (gain b n p)^2) ≤
      2 / (p : ℝ) * layer s p :=
    (sum_le_sum fun n _ => gain_pointwise b hs p n).trans (shifted_square_bound hs hp N)
  have hpos (n : ℕ) (_ : n ∈ range (N+1)) :
      0 ≤ wt s n * (gain b n p)^2 := mul_nonneg (wt_nonneg s n) (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul hmass hsquare (sum_nonneg hpos) (restMass_nonneg s 0))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun n _ => wt_nonneg s n) hpos
  intro n _
  exact le_of_eq (by ring)

/-- The cost of a layer is paid by the drop of the square root of the remaining mass. -/
theorem layer_cost {p y z D : ℝ} (hp : 0 < p) (hz : 0 ≤ z) (hy : z ≤ y)
    (hsplit : y^2 = D + z^2) (hbound : y^2 ≤ 4*p*D) :
    2 / p * D ≤ 36 * (y-z)^2 := by
  have hd : D ≤ 2*y*(y-z) := by nlinarith only [hsplit, sq_nonneg (y-z)]
  have hy' : y ≤ 8*p*(y-z) := by
    rcases (hz.trans hy).eq_or_lt with h | h
    · rw [← h]
      exact mul_nonneg (by positivity) (by linarith)
    apply le_of_mul_le_mul_left _ h
    calc
      y * y = y^2 := by ring
      _ ≤ 4*p*D := hbound
      _ ≤ 4*p*(2*y*(y-z)) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = y * (8*p*(y-z)) := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith only [hd, mul_le_mul_of_nonneg_right hy' (sub_nonneg.mpr hy),
    mul_nonneg hp.le (sq_nonneg (y-z))]

theorem gain_bound (b : Bool) {s : ℝ} (hs : 1 < s) {N : ℕ}
    (hsmall : ∀ p : ℕ, 1 ≤ p → p ≤ N → (p : ℝ)^s ≤ 4 * p)
    {p : ℕ} (hle : p ≤ N) :
    (∑ n ∈ range (N+1), wt s n * gain b n p) ≤
      6 * Real.sqrt (restMass s 0) *
        (Real.sqrt (restMass s p) - Real.sqrt (restMass s (p+1))) := by
  have hlayer : 0 ≤ layer s p := tsum_nonneg (portion_nonneg s p)
  have hsplit := restMass_split hs p
  have hmono : Real.sqrt (restMass s (p+1)) ≤ Real.sqrt (restMass s p) :=
    Real.sqrt_le_sqrt (by linarith only [hlayer,hsplit])
  have hdiff := sub_nonneg.mpr hmono
  have hpos := mul_nonneg
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (Real.sqrt_nonneg (restMass s 0))) hdiff
  by_cases hp : p.Prime
  · have hpow := (layer_lower hs hp).trans
      (mul_le_mul_of_nonneg_right (hsmall p hp.one_le hle) hlayer)
    have cost := layer_cost (Nat.cast_pos.mpr hp.pos) (Real.sqrt_nonneg _) hmono
      (D := layer s p) (by rw [Real.sq_sqrt (restMass_nonneg _ _),
        Real.sq_sqrt (restMass_nonneg _ _)]; exact hsplit)
      (by rw [Real.sq_sqrt (restMass_nonneg _ _)]; exact hpow)
    apply le_of_sq_le_sq _ hpos
    refine (gain_second b hs hp N).trans ?_
    refine (mul_le_mul_of_nonneg_left cost (restMass_nonneg s 0)).trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (restMass_nonneg _ _)]
    exact le_of_eq (by ring)
  · have hempty (n : ℕ) : row b n p = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun ⟨_,hd⟩ => hp (row_spec hd).2.1)
    simpa [gain,hempty] using hpos

theorem weighted_mean (b : Bool) {s : ℝ} (hs : 1 < s) {N : ℕ}
    (hsmall : ∀ p : ℕ, 1 ≤ p → p ≤ N → (p : ℝ)^s ≤ 4 * p) :
    (∑ n ∈ range (N+1), wt s n * properSum b n) ≤ 6 * restMass s 0 := by
  let f := fun p => Real.sqrt (restMass s p)
  calc
    _ = ∑ p ∈ range (N+1), ∑ n ∈ range (N+1), wt s n * gain b n p := by
      rw [sum_comm]
      refine sum_congr rfl fun n hn => ?_
      rw [properSum_eq b (Nat.lt_succ_iff.mp (mem_range.mp hn)), mul_sum]
    _ ≤ ∑ p ∈ range (N+1), 6 * f 0 * (f p - f (p+1)) :=
      sum_le_sum fun p hp => gain_bound b hs hsmall (Nat.lt_succ_iff.mp (mem_range.mp hp))
    _ = 6 * f 0 * (f 0 - f (N+1)) := by rw [← mul_sum, sum_range_sub']
    _ ≤ 6 * f 0 * f 0 :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _))
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    _ = 6 * restMass s 0 := by rw [mul_assoc, ← sq, Real.sq_sqrt (restMass_nonneg _ _)]

end Erdos460
