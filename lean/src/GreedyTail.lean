import GreedySift
import GreedyPeaks
import GreedyMean

open Finset

namespace Erdos460

theorem telescope_interval (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    (∑ p ∈ Ico a b, (f p - f (p+1))) = f a - f b := by
  have hs := sum_range_add_sum_Ico (fun p => f p - f (p+1)) h
  rw [sum_range_sub',sum_range_sub'] at hs
  linarith only [hs]

private theorem mass_decreases {s : ℝ} (hs : 1 < s) :
    Antitone (restMass s) := by
  apply antitone_nat_of_succ_le
  intro n
  have h : 0 ≤ layer s n := tsum_nonneg (portion_nonneg s n)
  rw [restMass_split hs n]
  exact le_add_of_nonneg_left h

/-- The cutoff B depends on the requested error, never on the later value of s. -/
theorem small_tail (Q A : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ B ≥ A, ∀ {s : ℝ} {N : ℕ}, 1 < s → B ≤ N →
      (∀ p : ℕ, 1 ≤ p → p ≤ N → (p : ℝ)^s ≤ 4 * p) →
      (Q : ℝ) * Real.sqrt (restMass s (B+1)) ≤ δ * Real.sqrt (restMass s 0) := by
  obtain ⟨S,hS,hbig⟩ := large_primes (4 * (Q : ℝ)^2 / δ^2)
  let B := max A (S.sup id)
  have hB (p : ℕ) (hp : p ∈ S) : p ≤ B :=
    le_trans (le_sup (f := id) hp) (le_max_right _ _)
  refine ⟨B,le_max_left _ _,?_⟩
  intro s N hs hBN hsmall
  have hbound : (4 * (Q : ℝ)^2 / δ^2) * restMass s (B+1) ≤ 4 * restMass s 0 := by
    calc
      _ ≤ (∑ p ∈ S, 1 / (p : ℝ)) * restMass s (B+1) :=
        mul_le_mul_of_nonneg_right hbig.le (restMass_nonneg _ _)
      _ ≤ 4 * ∑ p ∈ S, layer s p := by
        rw [sum_mul,mul_sum]
        apply sum_le_sum
        intro p hp
        have hp' := (hS p hp).1
        have hmass := (mass_decreases hs (le_trans (hB p hp) (Nat.le_succ B))).trans
          ((layer_lower hs hp').trans
            (mul_le_mul_of_nonneg_right (hsmall p hp'.one_le ((hB p hp).trans hBN))
              (tsum_nonneg (portion_nonneg s p))))
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (Nat.cast_pos.mpr hp'.pos)]
        linarith only [hmass]
      _ ≤ 4 * ∑ p ∈ range (B+1), layer s p := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg
          (fun p hp => mem_range.mpr (Nat.lt_succ_of_le (hB p hp)))
          (fun p _ _ => tsum_nonneg (portion_nonneg s p))
      _ ≤ 4 * restMass s 0 := by
        have hdiff (p : ℕ) : layer s p = restMass s p - restMass s (p+1) := by
          linarith only [restMass_split hs p]
        simp only [hdiff,sum_range_sub']
        linarith only [restMass_nonneg s (B+1)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hd)] at hbound
  apply le_of_sq_le_sq _ (mul_nonneg hd.le (Real.sqrt_nonneg _))
  rw [mul_pow,mul_pow, Real.sq_sqrt (restMass_nonneg _ _),
    Real.sq_sqrt (restMass_nonneg _ _)]
  linarith only [hbound]

noncomputable def subtotal (b : Bool) (s : ℝ) (Q N p : ℕ) : ℝ :=
  ∑ n ∈ aligned Q N, wt s n * gain b n p

theorem subtotal_nonneg (b : Bool) (s : ℝ) (Q N p : ℕ) : 0 ≤ subtotal b s Q N p :=
  sum_nonneg fun n _ => mul_nonneg (wt_nonneg _ _) (sum_nonneg fun _ _ => by positivity)

theorem aligned_tail (b : Bool) {s δ : ℝ} {B N Q : ℕ}
    (hs : 1 < s) (hBN : B ≤ N)
    (hsmall : ∀ p : ℕ, 1 ≤ p → p ≤ N → (p : ℝ)^s ≤ 4 * p)
    (htail : (Q : ℝ) * Real.sqrt (restMass s (B+1)) ≤ δ * Real.sqrt (restMass s 0)) :
    Q * (∑ p ∈ Ico (B+1) (N+1), subtotal b s Q N p) ≤ 6 * δ * restMass s 0 := by
  let f := fun p => Real.sqrt (restMass s p)
  have hbound : (∑ p ∈ Ico (B+1) (N+1), subtotal b s Q N p) ≤ 6 * f 0 * f (B+1) := by
    calc
      _ ≤ ∑ p ∈ Ico (B+1) (N+1), 6 * f 0 * (f p - f (p+1)) := by
        apply sum_le_sum
        intro p hp
        refine le_trans ?_ (gain_bound b hs hsmall (Nat.lt_succ_iff.mp (mem_Ico.mp hp).2))
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun n _ _ => mul_nonneg (wt_nonneg _ _) (sum_nonneg fun _ _ => by positivity))
      _ ≤ 6 * f 0 * f (B+1) := by
        rw [← mul_sum, telescope_interval f (Nat.succ_le_succ hBN)]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _))
          (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  calc
    _ ≤ Q * (6 * f 0 * f (B+1)) := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
    _ = 6 * f 0 * (Q * f (B+1)) := by ring
    _ ≤ 6 * f 0 * (δ * f 0) :=
      mul_le_mul_of_nonneg_left htail (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    _ = 6 * δ * restMass s 0 := by
      rw [show 6 * f 0 * (δ * f 0) = 6 * δ * (f 0)^2 by ring,
        Real.sq_sqrt (restMass_nonneg _ _)]

end Erdos460
