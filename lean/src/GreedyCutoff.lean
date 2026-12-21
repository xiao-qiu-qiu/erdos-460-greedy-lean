import GreedyWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset

namespace Erdos460

private theorem cutoff_block {N k : ℕ} {s : ℝ} (hN : 0 < N) (hk : 0 < k)
    (hs : 1 < s) (hscale : (N : ℝ) ^ s = 2 * N) :
    (∑ r ∈ range N, wt s (k * N + r)) ≤ wt s k / 2 := by
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden : ((k * N : ℕ) : ℝ) ^ s = (N : ℝ) * ((k : ℝ) ^ s * 2) := by
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg k) hN'.le, hscale]
    ring
  calc
    (∑ r ∈ range N, wt s (k * N + r)) ≤ ∑ _r ∈ range N, wt s (k * N) := by
      refine sum_le_sum ?_
      intro r _
      have hpos : 0 < ((k * N : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hk hN)
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos s)
        (Real.rpow_le_rpow hpos.le (Nat.cast_le.mpr (Nat.le_add_right (k * N) r))
          (zero_lt_one.trans hs).le)
    _ = (N : ℝ) * wt s (k * N) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ = wt s k / 2 := by
      unfold wt
      rw [hden, ← mul_div_assoc, mul_div_mul_left _ _ hN'.ne', div_div]

private theorem cutoff_prefix {N : ℕ} {s : ℝ} (hN : 0 < N) (hs : 1 < s)
    (hscale : (N : ℝ) ^ s = 2 * N) (k : ℕ) :
    (∑ n ∈ range ((k + 1) * N), wt s n) ≤
      (∑ n ∈ range N, wt s n) + (∑ n ∈ range (k + 1), wt s n) / 2 := by
  induction k with
  | zero =>
    rw [zero_add, one_mul]
    exact le_add_of_nonneg_right
      (div_nonneg (sum_nonneg (fun n _ => wt_nonneg s n)) (by norm_num))
  | succ k ih =>
    rw [Nat.succ_mul (k + 1) N, sum_range_add, sum_range_succ (wt s) (k + 1),
      add_div, ← add_assoc]
    exact add_le_add ih (cutoff_block hN (Nat.succ_pos k) hs hscale)

private theorem cutoff_mass {N : ℕ} {s : ℝ} (hN : 0 < N) (hs : 1 < s)
    (hscale : (N : ℝ) ^ s = 2 * N) :
    restMass s 0 ≤ 2 * ∑ n ∈ range N, wt s n := by
  have htotal : restMass s 0 = ∑' n : ℕ, wt s n := by
    unfold restMass
    refine tsum_congr fun n => ?_
    rw [ite_eq_left (show n = 1 ∨ 0 ≤ n.minFac from Or.inr (Nat.zero_le _))]
  have hbound : (∑' n : ℕ, wt s n) ≤
      (∑ n ∈ range N, wt s n) + (∑' n : ℕ, wt s n) / 2 := by
    refine Real.tsum_le_of_sum_range_le (wt_nonneg s) ?_
    intro k
    have hle : k ≤ (k + 1) * N :=
      (Nat.le_succ k).trans (Nat.le_mul_of_pos_right (k + 1) hN)
    calc
      (∑ n ∈ range k, wt s n) ≤ ∑ n ∈ range ((k + 1) * N), wt s n :=
        sum_le_sum_of_subset_of_nonneg (range_mono hle) (fun n _ _ => wt_nonneg s n)
      _ ≤ (∑ n ∈ range N, wt s n) + (∑ n ∈ range (k + 1), wt s n) / 2 :=
        cutoff_prefix hN hs hscale k
      _ ≤ (∑ n ∈ range N, wt s n) + (∑' n : ℕ, wt s n) / 2 := by
        have hsum := (wt_summable hs).sum_le_tsum (range (k + 1))
          (fun n _ => wt_nonneg s n)
        exact add_le_add le_rfl (div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2))
  rw [htotal]
  linarith only [hbound]

theorem weight_cutoff (N : ℕ) (hN : 3 ≤ N) :
    ∃ s : ℝ, 1 < s ∧ (∀ p : ℕ, 1 ≤ p → p ≤ N → (p : ℝ)^s ≤ 4 * p) ∧
      restMass s 0 ≤ 4 * ∑ n ∈ Finset.range (N+1), wt s n := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 := zero_lt_one.trans hN1
  let t := Real.logb (N : ℝ) 2
  have ht : 0 < t := Real.logb_pos hN1 (by norm_num)
  have htN : (N : ℝ) ^ t = 2 := Real.rpow_logb hN0 hN1.ne' (by norm_num)
  have hs : 1 < t + 1 := by linarith only [ht]
  have hscale : (N : ℝ) ^ (t + 1) = 2 * N := by
    rw [Real.rpow_add hN0, Real.rpow_one, htN]
  refine ⟨t + 1, hs, ?_, ?_⟩
  · intro p hp hpN
    have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
    have hpt : (p : ℝ) ^ t ≤ 2 :=
      (Real.rpow_le_rpow hp0.le (Nat.cast_le.mpr hpN) ht.le).trans htN.le
    rw [Real.rpow_add hp0, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hpt.trans (by norm_num : (2 : ℝ) ≤ 4)) hp0.le
  · have hmass := cutoff_mass (by omega : 0 < N) hs hscale
    have hprefix : 0 ≤ ∑ n ∈ range N, wt (t + 1) n :=
      sum_nonneg (fun n _ => wt_nonneg (t + 1) n)
    rw [sum_range_succ]
    linarith only [hmass, hprefix, wt_nonneg (t + 1) N]

end Erdos460
