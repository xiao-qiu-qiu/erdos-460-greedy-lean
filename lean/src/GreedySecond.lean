import GreedyTail
import GreedyShift
import GreedyEarly
import GreedySparse

open Finset
open scoped Classical

namespace Erdos460

noncomputable def err (A B : ℕ) : ℝ :=
  ((A.factorial : ℝ) * period A B + 1) * A.factorial

theorem err_nonneg (A B : ℕ) : 0 ≤ err A B := by
  unfold err
  positivity

noncomputable def scale (s : ℝ) (A N : ℕ) : ℝ :=
  (A.factorial : ℝ) * ∑ n ∈ aligned A.factorial N, wt s n

theorem scale_nonneg (s : ℝ) (A N : ℕ) : 0 ≤ scale s A N :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => wt_nonneg _ _)

private theorem restricted_square (b : Bool) {s : ℝ} (hs : 1 < s) {A p n : ℕ}
    (ha : 1 ≤ A) (hap : A < p) (hn : A.factorial ∣ n+1) :
    wt s n * (gain b n p)^2 ≤
      ∑ d ∈ permitted A p n, charge s A p (n-d) * (1 / (d : ℝ))^2 := by
  have hpos (d : ℕ) (_ : d ∈ permitted A p n) :
      0 ≤ charge s A p (n-d) * (1 / (d : ℝ))^2 :=
    mul_nonneg (charge_nonneg _ _ _ _) (sq_nonneg _)
  by_cases h : (row b n p).Nonempty
  · obtain ⟨d,hd⟩ := h
    obtain ⟨hlt,hp,hle,_,hmin⟩ := row_spec hd
    have single : row b n p = {d} :=
      eq_singleton_iff_unique_mem.mpr ⟨hd,fun x hx => card_le_one.mp row_unique x hx d hd⟩
    have good : d ∈ permitted A p n :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hle,hlt.le⟩,aligned_permitted ha le_rfl hn hap hd⟩
    have hm : hit A p (n-d) := by
      refine ⟨?_,hp,hap,by rw [← hmin]; exact Nat.minFac_dvd _⟩
      intro q hq _ hlt' hdvd
      exact hlt'.not_ge (hmin ▸ Nat.minFac_le_of_dvd hq.two_le hdvd)
    rw [gain,single,sum_singleton]
    refine le_trans ?_ (single_le_sum hpos good)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [charge,ite_eq_left hm]
    exact one_div_le_one_div_of_le
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)) _)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le n d))
        (zero_lt_one.trans hs).le)
  · rw [gain,not_nonempty_iff_eq_empty.mp h,sum_empty,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact sum_nonneg hpos

private theorem restricted_shift (b : Bool) {s : ℝ} (hs : 1 < s) {A B p : ℕ}
    (ha : 1 ≤ A) (hap : A < p) (hpb : p ≤ B) (N : ℕ) :
    (∑ n ∈ aligned A.factorial N, wt s n * (gain b n p)^2) * A.factorial ≤
      (∑ d ∈ permitted A p N, (1 / (d : ℝ))^2) * (chargeMass s A p + err A B) := by
  calc
    _ ≤ (∑ n ∈ aligned A.factorial N, ∑ d ∈ permitted A p n,
        charge s A p (n-d) * (1 / (d : ℝ))^2) * (A.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right (sum_le_sum fun n hn =>
        restricted_square b hs ha hap (mem_filter.mp hn).2) (Nat.cast_nonneg _)
    _ = (∑ d ∈ permitted A p N, ∑ n ∈ (aligned A.factorial N).filter (fun n => d ≤ n),
        charge s A p (n-d) * (1 / (d : ℝ))^2) * (A.factorial : ℝ) := by
      congr 1
      apply sum_comm'
      intro n d
      simp only [aligned,permitted,mem_filter,mem_range,mem_Icc]
      omega
    _ ≤ _ := by
      rw [sum_mul,sum_mul]
      refine sum_le_sum fun d _ => ?_
      rw [← sum_mul,mul_comm _ ((1 / (d : ℝ))^2),mul_assoc]
      exact mul_le_mul_of_nonneg_left (shifted_charge (A := A) hs hpb d N) (sq_nonneg _)

/-- Weighted Cauchy within the chosen progression. The middle prime layers
gain the small factor totient(A)/A, without losing the density of the progression. -/
theorem aligned_second (b : Bool) {s δ : ℝ} (hs : 1 < s) {A B p : ℕ}
    (ha : 1 ≤ A) (hap : A < p) (hpb : p ≤ B) (hp : p.Prime)
    (hdensity : (A.totient : ℝ) ≤ δ^2*A) (N : ℕ) :
    ((A.factorial : ℝ) * subtotal b s A.factorial N p)^2 ≤
      scale s A N * (δ^2 * (8 / (p : ℝ)) * (chargeMass s A p + err A B)) := by
  have hpos (n : ℕ) (_ : n ∈ aligned A.factorial N) :
      0 ≤ wt s n * (gain b n p)^2 := mul_nonneg (wt_nonneg s n) (sq_nonneg _)
  have hcs : (subtotal b s A.factorial N p)^2 ≤
      (∑ n ∈ aligned A.factorial N, wt s n) *
      (∑ n ∈ aligned A.factorial N, wt s n * (gain b n p)^2) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun n _ => wt_nonneg s n) hpos
    intro n _
    exact le_of_eq (by ring)
  have hsp : (∑ d ∈ permitted A p N, (1 / (d : ℝ))^2) ≤ δ^2 * (8 / (p : ℝ)) := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr ha : (0 : ℝ) < A)
    refine (sparse_squares ha hap.le hp N).trans ?_
    refine (mul_le_mul_of_nonneg_left hdensity (by positivity : (0 : ℝ) ≤ 8 / (p : ℝ))).trans ?_
    exact le_of_eq (by ring)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans ?_
  rw [show (A.factorial : ℝ)^2 * ((∑ n ∈ aligned A.factorial N, wt s n) *
      (∑ n ∈ aligned A.factorial N, wt s n * (gain b n p)^2)) =
      scale s A N * ((∑ n ∈ aligned A.factorial N, wt s n * (gain b n p)^2) *
        A.factorial) by unfold scale; ring]
  apply mul_le_mul_of_nonneg_left _ (scale_nonneg _ _ _)
  exact (restricted_shift b hs ha hap hpb N).trans
    (mul_le_mul_of_nonneg_right hsp (add_nonneg (chargeMass_nonneg _ _ _) (err_nonneg _ _)))

end Erdos460
