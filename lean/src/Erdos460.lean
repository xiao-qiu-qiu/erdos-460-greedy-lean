import GreedyMean
import GreedyCutoff

open Filter Finset

namespace Erdos460

theorem wt_le_one {s : ℝ} (hs : 1 < s) (n : ℕ) : wt s n ≤ 1 := by
  have hs0 := zero_lt_one.trans hs
  by_cases hn : n = 0
  · simp [wt,hn,Real.zero_rpow hs0.ne']
  have hbase : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  exact one_div_le_one_div_of_le zero_lt_one
    (Real.one_le_rpow hbase hs0.le) |>.trans (by norm_num)

private theorem lower_mass {N : ℕ} {s : ℝ}
    (hsmall : ∀ p : ℕ, 1 ≤ p → p ≤ N → (p : ℝ)^s ≤ 4 * p) :
    (∑ n ∈ range (N+1), 1 / (n : ℝ)) ≤ 4 * ∑ n ∈ range (N+1), wt s n := by
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  by_cases hn0 : n = 0
  · rw [hn0, Nat.cast_zero, div_zero]
    exact mul_nonneg (by norm_num) (wt_nonneg _ _)
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hpow := hsmall n (Nat.one_le_iff_ne_zero.mpr hn0) (Nat.lt_succ_iff.mp (mem_range.mp hn))
  rw [wt, ← mul_div_assoc, mul_one, div_le_div_iff₀ hp (Real.rpow_pos_of_pos hp _), one_mul]
  exact hpow

private theorem deficit (b : Bool) {K : ℕ} (hK : ∀ n ≥ K, 25 ≤ properSum b n)
    {N : ℕ} {s : ℝ} (hs : 1 < s) :
    25 * (∑ n ∈ range (N+1), wt s n) ≤
      (∑ n ∈ range (N+1), wt s n * properSum b n) + 25 * K := by
  have hinit : (∑ _ ∈ (range (N+1)).filter (fun n => n < K), (25 : ℝ)) ≤ 25*K := by
    have hin : (range (N+1)).filter (fun n => n < K) ⊆ range K :=
      fun _ hn => mem_range.mpr (mem_filter.mp hn).2
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((card_le_card hin).trans
      (card_range K).le)) (by norm_num)
  refine le_trans ?_ (add_le_add le_rfl hinit)
  rw [sum_filter, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun n _ => ?_
  split
  · have hnonneg : 0 ≤ properSum b n := sum_nonneg fun _ _ => by positivity
    exact (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 25) (wt_le_one hs n)).trans
      (le_add_of_nonneg_left (mul_nonneg (wt_nonneg s n) hnonneg))
  · rename_i h
    rw [add_zero, mul_comm (25 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hK n (le_of_not_gt h)) (wt_nonneg s n)

/-- For either initial convention there are arbitrarily large inputs with
non-rough reciprocal sum below 25. -/
theorem proper_frequently_small (b : Bool) (K : ℕ) :
    ∃ n ≥ K, properSum b n < 25 := by
  by_contra! hK
  apply Real.not_summable_one_div_natCast
  refine summable_of_sum_range_le (c := 100 * (K : ℝ)) (fun _ => by positivity) ?_
  intro m
  let N := max m 3
  obtain ⟨s,hs,hsmall,hcut⟩ := weight_cutoff N (le_max_right _ _)
  have hmean := weighted_mean b hs hsmall
  have hdef := deficit b hK (N := N) hs
  calc
    _ ≤ ∑ n ∈ range (N+1), 1 / (n : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (range_mono ((le_max_left m 3).trans (Nat.le_succ N)))
        (fun _ _ _ => by positivity)
    _ ≤ 4 * ∑ n ∈ range (N+1), wt s n := lower_mass hsmall
    _ ≤ 100 * (K : ℝ) := by linarith only [hcut,hmean,hdef]

theorem proper_not_tendsto (b : Bool) : ¬ Tendsto (properSum b) atTop atTop := by
  intro h
  obtain ⟨K,hK⟩ := eventually_atTop.1 (h.eventually (eventually_ge_atTop 25))
  obtain ⟨n,hn,hl⟩ := proper_frequently_small b K
  exact hl.not_ge (hK n hn)

/-- Negative answer to the second question with the original zero test. -/
theorem erdos_460.parts.ii : ¬ Filter.Tendsto (properSum true) Filter.atTop Filter.atTop :=
  proper_not_tendsto true

theorem selected_six : selected true 6 = {1, 5} := by decide

theorem selected_six_variant : selected false 6 = {1, 2, 3, 5} := by decide

end Erdos460
