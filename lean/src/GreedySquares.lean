import GreedyWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset

namespace Erdos460

private theorem shifted_portion_le_layer {s : ℝ} (hs : 1 < s) (p d N : ℕ) :
    (∑ n ∈ Icc d N, portion s p (n - d)) ≤ layer s p := by
  have hinj : Set.InjOn (fun n => n - d) (↑(Icc d N) : Set ℕ) := by
    intro n hn m hm heq
    have hdn := (mem_Icc.mp hn).1
    have hdm := (mem_Icc.mp hm).1
    change n - d = m - d at heq
    omega
  calc
    _ = ∑ m ∈ (Icc d N).image (fun n => n - d), portion s p m := by
      rw [sum_image hinj]
    _ ≤ layer s p :=
      (portion_summable hs p).sum_le_tsum _ (fun m _ => portion_nonneg s p m)

theorem reciprocal_squares_le {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (∑ d ∈ Icc p N, (1 / (d : ℝ)) ^ 2) ≤ 2 / (p : ℝ) := by
  rcases le_or_gt p N with h | h
  · let f : ℕ → ℝ := fun d => -(2 / (d : ℝ))
    calc
      _ ≤ ∑ d ∈ Icc p N, (f (d + 1) - f d) := by
        refine sum_le_sum ?_
        intro d hd
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast hp.one_le.trans (mem_Icc.mp hd).1
        have hd0 : 0 < (d : ℝ) := zero_lt_one.trans_le hd1
        simp only [f, Nat.cast_add, Nat.cast_one]
        field_simp
        linarith only [hd1]
      _ = f (N + 1) - f p := sum_Icc_sub h f
      _ ≤ 2 / (p : ℝ) := by
        change -(2 / ((N + 1 : ℕ) : ℝ)) - -(2 / (p : ℝ)) ≤ 2 / (p : ℝ)
        rw [sub_neg_eq_add]
        exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))
  · rw [Icc_eq_empty_of_lt h, sum_empty]
    positivity

theorem shifted_square_bound {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (∑ n ∈ range (N + 1), ∑ d ∈ Icc p n,
      portion s p (n - d) * (1 / (d : ℝ)) ^ 2) ≤ 2 / (p : ℝ) * layer s p := by
  have hmass : 0 ≤ layer s p := tsum_nonneg (portion_nonneg s p)
  calc
    _ = ∑ d ∈ Icc p N, ∑ n ∈ Icc d N,
        portion s p (n - d) * (1 / (d : ℝ)) ^ 2 := by
      refine Finset.sum_comm' (t := fun n => Icc p n) (s' := fun d => Icc d N)
        (f := fun n d => portion s p (n - d) * (1 / (d : ℝ)) ^ 2) ?_
      intro n d
      simp only [mem_range, mem_Icc]
      omega
    _ ≤ ∑ d ∈ Icc p N, (1 / (d : ℝ)) ^ 2 * layer s p := by
      refine sum_le_sum ?_
      intro d _
      rw [← sum_mul, mul_comm _ (layer s p)]
      exact mul_le_mul_of_nonneg_right (shifted_portion_le_layer hs p d N) (sq_nonneg _)
    _ ≤ 2 / (p : ℝ) * layer s p := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (reciprocal_squares_le hp N) hmass

end Erdos460
