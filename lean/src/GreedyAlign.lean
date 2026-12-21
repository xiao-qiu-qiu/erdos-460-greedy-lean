import GreedySift
import Erdos460

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset Filter

namespace Erdos460

private theorem align_reciprocal {s : ℝ} {n : ℕ} (hn : 0 < n)
    (hscale : (n : ℝ) ^ s ≤ 4 * n) :
    1 / (n : ℝ) ≤ 4 * wt s n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold wt
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hn' (Real.rpow_pos_of_pos hn' s), one_mul]
  exact hscale

theorem aligned_mass {s : ℝ} (hs : 1 < s) {Q N : ℕ} (hq : 1 ≤ Q)
    (hsmall : ∀ p : ℕ, 1 ≤ p → p ≤ N → (p : ℝ)^s ≤ 4 * p)
    (hcut : restMass s 0 ≤ 4 * ∑ n ∈ Finset.range (N+1), wt s n) :
    restMass s 0 ≤ 16 * (Q : ℝ) * (∑ n ∈ aligned Q N, wt s n) + 16 * Q := by
  -- Keep the first two blocks separate, since wt s 0 vanishes.
  let tail := (range (N + 1)).filter (fun n => ¬ n < 2 * Q)
  let encode : ℕ → ℕ × ℕ := fun n => (Q * (n / Q) - 1, n % Q)
  have hdata (n : ℕ) (hn : n ∈ tail) :
      0 < (encode n).1 ∧ (encode n).1 ≤ n ∧
      (encode n).2 + ((encode n).1 + 1) = n ∧ (encode n).1 + 1 = Q * (n / Q) := by
    have hlarge : ¬ n < 2 * Q := (mem_filter.mp hn).2
    have hmod := Nat.mod_lt n hq
    have hdiv := Nat.mod_add_div n Q
    dsimp only [encode]
    omega
  have hinj : Set.InjOn encode (↑tail : Set ℕ) := by
    intro n hn m hm heq
    have h1 := (hdata n hn).2.2.1
    rw [heq] at h1
    exact h1.symm.trans (hdata m hm).2.2.1
  have hsub : tail.image encode ⊆ aligned Q N ×ˢ range Q := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
    have hnN := mem_range.mp (mem_filter.mp hn).1
    obtain ⟨_, hle, _, heq⟩ := hdata n hn
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (hle.trans_lt hnN), ?_⟩,
      mem_range.mpr (Nat.mod_lt n hq)⟩
    exact ⟨n / Q, heq⟩
  have htail : (∑ n ∈ tail, wt s n) ≤
      (Q : ℝ) * (4 * ∑ n ∈ aligned Q N, wt s n) := by
    calc
      _ ≤ ∑ y ∈ aligned Q N ×ˢ range Q, 4 * wt s y.1 := by
        refine Finset.sum_le_sum_of_injOn encode hinj hsub ?_ ?_
        · intro n hn
          obtain ⟨hpos, hle, _, _⟩ := hdata n hn
          have hnN := mem_range.mp (mem_filter.mp hn).1
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
          have hden : ((encode n).1 : ℝ) ≤ (n : ℝ) ^ s :=
            (Nat.cast_le.mpr hle).trans (Real.self_le_rpow_of_one_le hn1 hs.le)
          exact (one_div_le_one_div_of_le (Nat.cast_pos.mpr hpos) hden).trans
            (align_reciprocal hpos (hsmall _ hpos (by omega)))
        · intro y _ _
          exact mul_nonneg (by norm_num) (wt_nonneg s y.1)
      _ = _ := by
        rw [sum_product_right]
        change (∑ _i ∈ range Q, ∑ n ∈ aligned Q N, 4 * wt s n) = _
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  have hearly : (∑ n ∈ (range (N + 1)).filter (fun n => n < 2 * Q), wt s n) ≤
      2 * (Q : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ range (2 * Q), (1 : ℝ) := by
        refine (sum_le_sum (s := (range (N + 1)).filter (fun n => n < 2 * Q))
          (fun n _ => wt_le_one hs n)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg
          (fun _ hn => mem_range.mpr (mem_filter.mp hn).2) (fun _ _ _ => zero_le_one)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat]
  have hsplit := sum_filter_add_sum_filter_not (range (N + 1)) (fun n => n < 2 * Q) (wt s)
  change (∑ n ∈ (range (N + 1)).filter (fun n => n < 2 * Q), wt s n) +
    (∑ n ∈ tail, wt s n) = _ at hsplit
  have hq' : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  linarith only [hcut, hearly, htail, hsplit, hq']

theorem huge_cutoff (L : ℝ) (K : ℕ) :
    ∃ (N : ℕ) (s : ℝ), K ≤ N ∧ 1 < s ∧
      (∀ p : ℕ, 1 ≤ p → p ≤ N → (p : ℝ)^s ≤ 4 * p) ∧
      restMass s 0 ≤ 4 * (∑ n ∈ Finset.range (N+1), wt s n) ∧ L < restMass s 0 := by
  obtain ⟨N, hbig, hN⟩ := ((Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (4 * L))).and (eventually_ge_atTop (max K 3))).exists
  obtain ⟨s, hs, hsmall, hcut⟩ := weight_cutoff N ((le_max_right K 3).trans hN)
  refine ⟨N, s, (le_max_left K 3).trans hN, hs, hsmall, hcut, ?_⟩
  have hcmp : (∑ i ∈ range N, (1 / ((i : ℝ) + 1))) ≤
      4 * ∑ i ∈ range N, wt s (i + 1) := by
    rw [mul_sum]
    refine sum_le_sum ?_
    intro i hi
    have h := align_reciprocal (n := i + 1) (Nat.succ_pos i) (hsmall (i + 1) (Nat.succ_pos i)
      (mem_range.mp hi))
    simpa only [Nat.cast_succ] using h
  have htotal : restMass s 0 = ∑' n : ℕ, wt s n := by
    unfold restMass
    refine tsum_congr fun n => ?_
    rw [ite_eq_left (show n = 1 ∨ 0 ≤ n.minFac from Or.inr (Nat.zero_le _))]
  have hsum := (wt_summable hs).sum_le_tsum (range (N + 1)) (fun n _ => wt_nonneg s n)
  rw [sum_range_succ' (wt s) N, ← htotal] at hsum
  change 4 * L < ∑ i ∈ range N, (1 / ((i : ℝ) + 1)) at hbig
  linarith only [hbig, hcmp, hsum, wt_nonneg s 0]

end Erdos460
