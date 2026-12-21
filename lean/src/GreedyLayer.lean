import GreedyWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace Erdos460

private theorem rest_summable {s : ℝ} (hs : 1 < s) (p : ℕ) :
    Summable (fun m : ℕ => if m = 1 ∨ p ≤ m.minFac then wt s m else 0) := by
  refine (wt_summable hs).of_nonneg_of_le ?_ ?_
  · intro m
    split
    · exact wt_nonneg s m
    · exact le_rfl
  · intro m
    split
    · exact le_rfl
    · exact wt_nonneg s m

theorem restMass_split {s : ℝ} (hs : 1 < s) (p : ℕ) :
    restMass s p = layer s p + restMass s (p + 1) := by
  unfold restMass layer
  rw [← (portion_summable hs p).tsum_add (rest_summable hs (p + 1))]
  refine tsum_congr fun m => ?_
  unfold portion
  by_cases h : m ≠ 1 ∧ m.minFac = p
  · have hin : m = 1 ∨ p ≤ m.minFac := Or.inr h.2.ge
    have hout : ¬ (m = 1 ∨ p + 1 ≤ m.minFac) := by omega
    rw [ite_eq_left h, ite_eq_left hin, ite_eq_right hout, add_zero]
  · have he : (m = 1 ∨ p ≤ m.minFac) ↔ (m = 1 ∨ p + 1 ≤ m.minFac) := by omega
    simp only [ite_eq_right h, zero_add, he]

private theorem mul_mem_layer {p m : ℕ} (hp : p.Prime) (hm : m = 1 ∨ p ≤ m.minFac) :
    p * m ≠ 1 ∧ (p * m).minFac = p := by
  have hd : p ∣ p * m := dvd_mul_right p m
  have hne : p * m ≠ 1 := fun h => hp.not_dvd_one (h ▸ hd)
  refine ⟨hne, le_antisymm (Nat.minFac_le_of_dvd hp.two_le hd) ?_⟩
  have hq := Nat.minFac_prime hne
  rcases hq.dvd_mul.mp (Nat.minFac_dvd (p * m)) with h | h
  · exact hp.minFac_eq.ge.trans (Nat.minFac_le_of_dvd hq.two_le h)
  · exact Nat.le_minFac.mp hm _ hq h

theorem layer_lower {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    restMass s p ≤ (p : ℝ)^s * layer s p := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hps := Real.rpow_pos_of_pos hpR s
  have hinj : Function.Injective (fun m : ℕ => p * m) :=
    fun _ _ h => Nat.mul_left_cancel hp.pos h
  unfold restMass layer
  rw [← (portion_summable hs p).tsum_mul_left ((p : ℝ)^s)]
  refine (rest_summable hs p).tsum_le_tsum_of_inj (fun m => p * m) hinj
    (fun m _ => mul_nonneg hps.le (portion_nonneg s p m)) ?_
    ((portion_summable hs p).mul_left ((p : ℝ)^s))
  intro m
  by_cases hm : m = 1 ∨ p ≤ m.minFac
  · rw [ite_eq_left hm, portion, ite_eq_left (mul_mem_layer hp hm)]
    apply le_of_eq
    unfold wt
    rw [Nat.cast_mul, Real.mul_rpow hpR.le (Nat.cast_nonneg m),
      ← mul_div_assoc, mul_div_mul_left _ _ hps.ne']
  · rw [ite_eq_right hm]
    exact mul_nonneg hps.le (portion_nonneg s p (p * m))

theorem restMass_nonneg (s : ℝ) (p : ℕ) : 0 ≤ restMass s p := by
  unfold restMass
  refine tsum_nonneg fun m => ?_
  split
  · exact wt_nonneg s m
  · exact le_rfl

end Erdos460
