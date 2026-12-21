import GreedyAlign
import GreedyModulus
import GreedyMiddle

/-!
# Small non-rough sums in prescribed factorial residue classes

Taking the auxiliary modulus large enough puts every point of the average
beyond the requested threshold. The same congruence forces large rough sums.
-/

open Finset
open scoped Classical

namespace Erdos460

private theorem sparse_above (D : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ A : ℕ, D < A ∧ (A.totient : ℝ) ≤ δ^2 * A := by
  obtain ⟨A, ha, h⟩ := choose_sparse_modulus
    (show 0 < min (δ^2) (1 / ((D : ℝ) + 1)) by positivity)
  have ha' : 0 ≤ (A : ℝ) := by positivity
  refine ⟨A, ?_, h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha')⟩
  have ht : (1 : ℝ) ≤ A.totient := by
    exact_mod_cast (show 1 ≤ A.totient from Nat.totient_pos.mpr ha)
  have hle := ht.trans (h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha'))
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul] at hle
  exact_mod_cast hle

/-- The same endpoint works for both conventions, even with a prescribed
factorial modulus. -/
theorem factorial_troughs {ε : ℝ} (he : 0 < ε) (D : ℕ) :
    ∃ n ≥ D, D.factorial ∣ n + 1 ∧ ∀ b : Bool, properSum b n < ε := by
  let δ := ε / 1024
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨A, hA, hdensity⟩ := sparse_above D hd
  obtain ⟨B, hab, htail⟩ := small_tail A.factorial A hd
  obtain ⟨N, s, hbn, hs, hsmall, hcut, hlarge⟩ :=
    huge_cutoff ((B : ℝ)^2 * err A B + 32 * A.factorial) B
  have hq : 0 < (A.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have herror := mul_nonneg (sq_nonneg (B : ℝ)) (err_nonneg A B)
  have herr : (B : ℝ)^2 * err A B ≤ restMass s 0 := by linarith only [hlarge, hq]
  have hmass := aligned_mass hs (Nat.factorial_pos A) hsmall hcut
  have hw : restMass s 0 ≤ 32 * scale s A N := by
    unfold scale
    linarith only [hmass, hlarge, herror]
  have hwpos : 0 < scale s A N := by linarith only [hw, hq, hlarge, herror]
  let T := aligned A.factorial N
  have upper (b : Bool) :
      A.factorial * (∑ n ∈ T, wt s n * properSum b n) ≤ 288 * δ * scale s A N := by
    let g := subtotal b s A.factorial N
    have hsum : (∑ n ∈ T, wt s n * properSum b n) = ∑ p ∈ range (N+1), g p := by
      unfold g subtotal
      rw [sum_comm (s := range (N+1))]
      refine sum_congr rfl fun n hn => ?_
      rw [properSum_eq b (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hn).1)), mul_sum]
    have hzero : (∑ p ∈ range (A+1), g p) = 0 := by
      unfold g subtotal
      rw [sum_comm]
      refine sum_eq_zero fun n hn => ?_
      rw [← mul_sum, early_zero b (mem_filter.mp hn).2, mul_zero]
    rw [hsum, ← sum_range_add_sum_Ico g (Nat.succ_le_succ hbn),
      ← sum_range_add_sum_Ico g (Nat.succ_le_succ hab), hzero, zero_add, mul_add]
    have hm := aligned_middle b hs hd (by omega : 1 ≤ A) hab hbn hdensity hsmall herr hw
    have ht := aligned_tail b hs hbn hsmall (htail hs hbn hsmall)
    unfold g
    linarith only [hm, ht, mul_le_mul_of_nonneg_left hw hd.le]
  have good : ∃ n ∈ T, properSum true n + properSum false n < ε := by
    by_contra! h
    have lower : ε * scale s A N ≤ A.factorial * (∑ n ∈ T, wt s n * properSum true n) +
        A.factorial * (∑ n ∈ T, wt s n * properSum false n) := by
      rw [scale, mul_left_comm, ← mul_add, ← sum_add_distrib, mul_sum]
      apply mul_le_mul_of_nonneg_left _ hq.le
      refine sum_le_sum fun n hn => ?_
      rw [← mul_add, mul_comm ε]
      exact mul_le_mul_of_nonneg_left (h n hn) (wt_nonneg s n)
    have h₁ := upper true
    have h₂ := upper false
    unfold δ at h₁ h₂
    linarith only [h₁, h₂, lower, mul_pos he hwpos]
  obtain ⟨n, hn, hsmallSum⟩ := good
  have hdiv := (mem_filter.mp hn).2
  have := (Nat.self_le_factorial A).trans (Nat.le_of_dvd (Nat.succ_pos n) hdiv)
  refine ⟨n, by omega, (Nat.factorial_dvd_factorial hA.le).trans hdiv, ?_⟩
  have hnonneg (b : Bool) : 0 ≤ properSum b n := sum_nonneg fun _ _ => by positivity
  intro b
  cases b <;> linarith only [hsmallSum, hnonneg true, hnonneg false]

/-- At common troughs the complementary weight can exceed any given bound. -/
theorem separated_troughs {ε : ℝ} (he : 0 < ε) (C : ℝ) (K : ℕ) :
    ∃ n ≥ K, ∀ b : Bool, properSum b n < ε ∧ C < roughSum b n := by
  obtain ⟨P, hp, hlarge⟩ := large_primes C
  let D := max K (P.sup id)
  obtain ⟨n, hn, hdiv, hsmall⟩ := factorial_troughs he D
  refine ⟨n, (le_max_left _ _).trans hn, fun b => ⟨hsmall b, ?_⟩⟩
  let f := fun p : ℕ => p - 1
  have hin : P.image f ⊆ (selected b n).filter (Rough n) := by
    intro d hd
    obtain ⟨p, hP, rfl⟩ := mem_image.mp hd
    have hpd : p ≤ D := (le_sup (f := id) hP).trans (le_max_right _ _)
    have hp5 := (hp p hP).2
    have hpos : 0 < f p := by unfold f; omega
    have hlt : f p < n := by unfold f; omega
    have hr : Rough n (f p) := by
      rintro ⟨q, hq, hle, hqd⟩
      have hqp : q < p := by unfold f at hle; omega
      have hdvd := Nat.dvd_sub ((Nat.dvd_factorial hq.pos (hqp.le.trans hpd)).trans hdiv) hqd
      rw [show n + 1 - (n - f p) = p by unfold f; omega] at hdvd
      exact hqp.ne ((Nat.prime_dvd_prime_iff_eq hq (hp p hP).1).mp hdvd)
    exact mem_filter.mpr ⟨rough_selected hpos hlt hr, hr⟩
  have hinj : Set.InjOn f (↑P : Set ℕ) := by
    intro p h₁ q h₂ h
    have := (hp p h₁).2
    have := (hp q h₂).2
    unfold f at h
    omega
  calc
    C < ∑ p ∈ P, 1 / (p : ℝ) := hlarge
    _ ≤ ∑ d ∈ P.image f, 1 / (d : ℝ) := by
      rw [sum_image hinj]
      refine sum_le_sum fun p hP => ?_
      have := (hp p hP).2
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by unfold f; omega))
        (Nat.cast_le.mpr (Nat.sub_le p 1))
    _ ≤ roughSum b n := sum_le_sum_of_subset_of_nonneg hin fun _ _ _ => by positivity

end Erdos460
