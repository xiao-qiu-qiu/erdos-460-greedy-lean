import GreedySift
import GreedyLayer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open scoped Classical

namespace Erdos460

private theorem free_summable {s : ℝ} (hs : 1 < s) (A p : ℕ) :
    Summable (fun m : ℕ => if pass A p m then wt s m else 0) := by
  refine (wt_summable hs).of_nonneg_of_le ?_ ?_
  · intro m
    split
    · exact wt_nonneg s m
    · exact le_rfl
  · intro m
    split
    · exact le_rfl
    · exact wt_nonneg s m

theorem freeMass_split {s : ℝ} (hs : 1 < s) (A p : ℕ) :
    freeMass s A p = chargeMass s A p + freeMass s A (p + 1) := by
  unfold freeMass chargeMass
  rw [← (charge_summable hs A p).tsum_add (free_summable hs A (p + 1))]
  refine tsum_congr fun m => ?_
  unfold charge
  by_cases h : hit A p m
  · have hout : ¬ pass A (p + 1) m := by
      intro hm
      exact hm p h.2.1 h.2.2.1 (Nat.lt_succ_self p) h.2.2.2
    rw [ite_eq_left h, ite_eq_left h.1, ite_eq_right hout, add_zero]
  · have he : pass A p m ↔ pass A (p + 1) m := by
      constructor
      · intro hm q hq ha hqp hd
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hqp) with hlt | heq
        · exact hm q hq ha hlt hd
        · subst q
          exact h ⟨hm, hq, ha, hd⟩
      · intro hm q hq ha hqp
        exact hm q hq ha (Nat.lt_succ_of_lt hqp)
    simp only [ite_eq_right h, zero_add, he]

theorem freeMass_start (s : ℝ) (A : ℕ) :
    freeMass s A (A + 1) = restMass s 0 := by
  unfold freeMass restMass
  refine tsum_congr fun m => ?_
  have hin : pass A (A + 1) m := by
    intro q _ ha hq
    exact (not_lt_of_ge (Nat.le_of_lt_succ hq) ha).elim
  have hrest : m = 1 ∨ 0 ≤ m.minFac := Or.inr (Nat.zero_le _)
  rw [ite_eq_left hin, ite_eq_left hrest]

theorem freeMass_nonneg (s : ℝ) (A p : ℕ) : 0 ≤ freeMass s A p := by
  unfold freeMass
  refine tsum_nonneg fun m => ?_
  split
  · exact wt_nonneg s m
  · exact le_rfl

private theorem mul_mem_charge {A p m : ℕ} (hp : p.Prime) (ha : A < p)
    (hm : pass A p m) : hit A p (p * m) := by
  refine ⟨?_, hp, ha, dvd_mul_right p m⟩
  intro q hq haq hqp hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact (not_le_of_gt hqp) (hp.minFac_eq.ge.trans (Nat.minFac_le_of_dvd hq.two_le h))
  · exact hm q hq haq hqp h

theorem charge_lower {s : ℝ} (hs : 1 < s) {A p : ℕ} (hp : p.Prime) (ha : A < p) :
    freeMass s A p ≤ (p : ℝ)^s * chargeMass s A p := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hps := Real.rpow_pos_of_pos hpR s
  have hinj : Function.Injective (fun m : ℕ => p * m) :=
    fun _ _ h => Nat.mul_left_cancel hp.pos h
  unfold freeMass chargeMass
  rw [← (charge_summable hs A p).tsum_mul_left ((p : ℝ)^s)]
  refine (free_summable hs A p).tsum_le_tsum_of_inj (fun m => p * m) hinj
    (fun m _ => mul_nonneg hps.le (charge_nonneg s A p m)) ?_
    ((charge_summable hs A p).mul_left ((p : ℝ)^s))
  intro m
  by_cases hm : pass A p m
  · rw [ite_eq_left hm, charge, ite_eq_left (mul_mem_charge hp ha hm)]
    apply le_of_eq
    unfold wt
    rw [Nat.cast_mul, Real.mul_rpow hpR.le (Nat.cast_nonneg m),
      ← mul_div_assoc, mul_div_mul_left _ _ hps.ne']
  · rw [ite_eq_right hm]
    exact mul_nonneg hps.le (charge_nonneg s A p (p * m))

end Erdos460
