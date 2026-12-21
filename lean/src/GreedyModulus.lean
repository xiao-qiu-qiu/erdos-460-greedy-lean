import GreedyPeaks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset

namespace Erdos460

theorem choose_sparse_modulus {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℕ, 1 ≤ T ∧ (T.totient : ℝ) ≤ ε * T := by
  obtain ⟨P, hprime, hs⟩ := large_primes (-Real.log ε)
  have hP : ∀ p ∈ P, Nat.Prime p := fun p hp => (hprime p hp).1
  have hsum : -Real.log ε < ∑ p ∈ P, (p : ℝ)⁻¹ := by
    simpa only [one_div] using hs
  let T := ∏ p ∈ P, p
  have hT : 0 < T := prod_pos fun p hp => (hP p hp).pos
  have hfactors : T.primeFactors = P := Nat.primeFactors_prod hP
  have hφ : (T.totient : ℝ) = (T : ℝ) * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors T)
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
      Rat.cast_one, Rat.cast_inv, hfactors] using h
  refine ⟨T, hT, ?_⟩
  rw [hφ, mul_comm ε]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg T)
  calc
    ∏ p ∈ P, (1 - (p : ℝ)⁻¹)
        ≤ ∏ p ∈ P, Real.exp (-(p : ℝ)⁻¹) :=
      prod_le_prod₀ (fun p _ => sub_nonneg.mpr (Nat.cast_inv_le_one p))
        (fun _ _ => Real.one_sub_le_exp_neg _)
    _ = Real.exp (-(∑ p ∈ P, (p : ℝ)⁻¹)) := by
      rw [← Real.exp_sum, sum_neg_distrib]
    _ ≤ Real.exp (Real.log ε) := by
      apply Real.exp_le_exp.mpr
      simpa only [neg_neg] using neg_le_neg hsum.le
    _ = ε := Real.exp_log he

end Erdos460
