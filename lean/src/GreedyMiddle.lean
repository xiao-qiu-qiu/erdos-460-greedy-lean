import GreedyMass
import GreedySecond

open Finset

namespace Erdos460

private theorem with_error {p D E x : ℝ} (hp : 1 ≤ p) (he : 0 ≤ E) (hx : 0 ≤ x)
    (h : 2 / p * D ≤ 36 * x^2) :
    8 / p * (D + E) ≤ (12*x + 4*Real.sqrt E)^2 := by
  have h8 : 8 / p ≤ 8 := div_le_self (by norm_num) hp
  rw [mul_add, show 8 / p * D = 4 * (2 / p * D) by ring]
  nlinarith only [h,he,mul_le_mul_of_nonneg_right h8 he,Real.sq_sqrt he,
    mul_nonneg hx (Real.sqrt_nonneg E)]

private theorem single_middle (b : Bool) {s δ : ℝ} {A B N p : ℕ}
    (hs : 1 < s) (hd : 0 < δ) (ha : 1 ≤ A) (hap : A < p) (hpb : p ≤ B) (hbn : B ≤ N)
    (hdensity : (A.totient : ℝ) ≤ δ^2*A)
    (hsmall : ∀ q : ℕ, 1 ≤ q → q ≤ N → (q : ℝ)^s ≤ 4 * q) :
    A.factorial * subtotal b s A.factorial N p ≤
      δ * Real.sqrt (scale s A N) *
        (12 * (Real.sqrt (freeMass s A p) - Real.sqrt (freeMass s A (p+1))) +
          4 * Real.sqrt (err A B)) := by
  have he := err_nonneg A B
  have hw := scale_nonneg s A N
  have hm := chargeMass_nonneg s A p
  have hsplit := freeMass_split hs A p
  have hmono : Real.sqrt (freeMass s A (p+1)) ≤ Real.sqrt (freeMass s A p) :=
    Real.sqrt_le_sqrt (by linarith only [hsplit,hm])
  have hdiff := sub_nonneg.mpr hmono
  have hpos := mul_nonneg (mul_nonneg hd.le (Real.sqrt_nonneg (scale s A N)))
    (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hdiff)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg (err A B))))
  by_cases hp : p.Prime
  · have hpower := (charge_lower hs hp hap).trans
      (mul_le_mul_of_nonneg_right (hsmall p hp.one_le (hpb.trans hbn)) hm)
    have hcost := layer_cost (Nat.cast_pos.mpr hp.pos) (Real.sqrt_nonneg _) hmono
      (D := chargeMass s A p)
      (by rw [Real.sq_sqrt (freeMass_nonneg _ _ _),Real.sq_sqrt (freeMass_nonneg _ _ _)]
          exact hsplit)
      (by rw [Real.sq_sqrt (freeMass_nonneg _ _ _)]; exact hpower)
    have hrow := with_error (by exact_mod_cast hp.one_le) he hdiff hcost
    apply le_of_sq_le_sq _ hpos
    refine (aligned_second b hs ha hap hpb hp hdensity N).trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hw, mul_assoc (δ^2), ← mul_assoc,
      mul_comm (scale s A N)]
    exact mul_le_mul_of_nonneg_left hrow (mul_nonneg (sq_nonneg _) hw)
  · have hempty (n : ℕ) : row b n p = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun ⟨_,hd'⟩ => hp (row_spec hd').2.1)
    simpa [subtotal,gain,hempty] using hpos

theorem aligned_middle (b : Bool) {s δ : ℝ} {A B N : ℕ}
    (hs : 1 < s) (hd : 0 < δ) (ha : 1 ≤ A) (hab : A ≤ B) (hbn : B ≤ N)
    (hdensity : (A.totient : ℝ) ≤ δ^2*A)
    (hsmall : ∀ q : ℕ, 1 ≤ q → q ≤ N → (q : ℝ)^s ≤ 4 * q)
    (herr : (B : ℝ)^2 * err A B ≤ restMass s 0) (hw : restMass s 0 ≤ 32 * scale s A N) :
    A.factorial * (∑ p ∈ Ico (A+1) (B+1), subtotal b s A.factorial N p) ≤
      96 * δ * scale s A N := by
  let f := fun p => Real.sqrt (freeMass s A p)
  have he : (B : ℝ) * Real.sqrt (err A B) ≤ Real.sqrt (restMass s 0) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow,Real.sq_sqrt (err_nonneg _ _),Real.sq_sqrt (restMass_nonneg _ _)]
    exact herr
  have hz : Real.sqrt (restMass s 0) ≤ 6 * Real.sqrt (scale s A N) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (restMass_nonneg _ _),mul_pow,Real.sq_sqrt (scale_nonneg _ _ _)]
    linarith only [hw,scale_nonneg s A N]
  have hsum : (∑ p ∈ Ico (A+1) (B+1), (12*(f p - f (p+1)) + 4*Real.sqrt (err A B))) ≤
      16 * Real.sqrt (restMass s 0) := by
    rw [sum_add_distrib, ← mul_sum, telescope_interval f (Nat.succ_le_succ hab),
      sum_const,nsmul_eq_mul,Nat.card_Ico]
    have hc : ((B+1-(A+1) : ℕ) : ℝ) ≤ B := by exact_mod_cast (by omega : B+1-(A+1) ≤ B)
    have hstart : f (A+1) = Real.sqrt (restMass s 0) := by simp only [f,freeMass_start]
    rw [hstart]
    have hlast : 0 ≤ f (B+1) := Real.sqrt_nonneg _
    linarith only [he,hlast,mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (err A B))]
  calc
    _ ≤ ∑ p ∈ Ico (A+1) (B+1), δ * Real.sqrt (scale s A N) *
          (12 * (f p - f (p+1)) + 4 * Real.sqrt (err A B)) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hp
      exact single_middle b hs hd ha h₁ (Nat.lt_succ_iff.mp h₂) hbn hdensity hsmall
    _ ≤ δ * Real.sqrt (scale s A N) * (16 * (6 * Real.sqrt (scale s A N))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hsum.trans (mul_le_mul_of_nonneg_left hz (by norm_num))) (by positivity)
    _ = 96 * δ * scale s A N := by
      calc
        _ = 96 * δ * (Real.sqrt (scale s A N))^2 := by ring
        _ = _ := by rw [Real.sq_sqrt (scale_nonneg _ _ _)]

end Erdos460
