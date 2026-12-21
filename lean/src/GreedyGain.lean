import GreedyBill

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset
open scoped Classical

noncomputable section
namespace Erdos460.Exchange

variable {b : Bool} {n y i e p q : ℕ} {A P : Finset ℕ}

theorem trial_bound (M : ℕ) (hi : i < M^2) : trial M i ≤ M^3 + 1 := by
  have h := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hi)
  rw [show M * M^2 = M^3 by ring] at h
  exact Nat.succ_le_succ h

theorem prime_average_total (hy : 2 < y) :
    let M := primorial y
    (∑ i ∈ range (M^2), bill (trial M i) y (M^3)) ≤
      (M : ℝ)^2 * (3 * y.primesBelow.card / y) := by
  intro M
  have hm : y < M := lt_primorial_self hy
  have hm0 : 0 < M := by omega
  have hm3 : y ≤ M^3 := hm.le.trans (Nat.le_self_pow (by decide) _)
  have hk : 0 < (M : ℝ) := by exact_mod_cast hm0
  have hy' : 0 < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
  have hle : (y : ℝ) ≤ M := Nat.cast_le.mpr hm.le
  rw [show (∑ i ∈ range (M^2), bill (trial M i) y (M^3)) =
      ∑ p ∈ y.primesBelow, ∑ i ∈ range (M^2),
        ∑ q ∈ (Ioc y (M^3)).filter Nat.Prime, fee (trial M i) p q from sum_comm]
  calc
    _ ≤ ∑ _p ∈ y.primesBelow, (2 * ((M^2 : ℕ) : ℝ) * (1 / y) +
        ((M^3 : ℕ) : ℝ) * (1 / ((M^2 : ℕ) : ℝ))) :=
      sum_le_sum fun _ h => average_prime hy hm3 (pow_pos hm0 _) (Nat.mem_primesBelow.mp h).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      push_cast
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg y.primesBelow.card : (0:ℝ) ≤ _)]

theorem simultaneous (hy : 2 < y) :
    let M := primorial y
    ∃ n, y+1 < n ∧ n ≤ M^3+1 ∧ M ∣ n-1 ∧ ∀ b : Bool,
      mass (replacements y.primesBelow) - 1 - 3 * y.primesBelow.card / (y : ℝ) ≤
        optimum b n - totalSum b n := by
  intro M
  have hm : y < M := lt_primorial_self hy
  have hm0 : 0 < M := by omega
  let c := 3 * (y.primesBelow.card : ℝ) / y
  have he : ∃ i ∈ range (M^2), bill (trial M i) y (M^3) ≤ c := by
    by_contra! h
    have hs := sum_lt_sum_of_nonempty (s := range (M^2)) (f := fun _ => c)
      (g := fun i => bill (trial M i) y (M^3)) ⟨0,mem_range.mpr (pow_pos hm0 _)⟩ h
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow] at hs
    exact hs.not_ge (prime_average_total hy)
  obtain ⟨i,hi,hc⟩ := he
  have hh := trial_aligned hy i
  have hn := trial_bound M (mem_range.mp hi)
  refine ⟨trial M i,hh.1,hn,?_,?_⟩
  · rw [trial,Nat.add_sub_cancel]
    exact dvd_mul_right _ _
  intro b
  exact (sub_le_sub_left hc _).trans (exchange_lower b hh hn)

theorem half_sum (y : ℕ) :
    (∑ p ∈ y.primesBelow, 1 / (p : ℝ)) / 2 ≤ mass (replacements y.primesBelow) := by
  rw [sum_div,mass,replacements,sum_image (Nat.succ_injective.injOn)]
  apply sum_le_sum
  intro p hp
  have h := (Nat.mem_primesBelow.mp hp).2.two_le
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (show p+1 ≤ p*2 by omega)

theorem unbounded (C : ℝ) (K : ℕ) :
    ∃ n ≥ K, ∀ b : Bool, totalSum b n + C < optimum b n := by
  obtain ⟨P,hp,hlarge⟩ := large_primes (2*(C+4))
  let y := max 3 (max K (P.sup id+1))
  have hy : 2 < y := by unfold y; omega
  have hsub : P ⊆ y.primesBelow := by
    intro p h
    have hle : p ≤ P.sup id := le_sup (f := id) h
    exact Nat.mem_primesBelow.mpr ⟨by unfold y; omega,(hp p h).1⟩
  have hsum : (∑ p ∈ P, 1 / (p : ℝ)) ≤ ∑ p ∈ y.primesBelow, 1 / (p : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hsize : y.primesBelow.card ≤ y := by
    exact (card_le_card (show y.primesBelow ⊆ range y from
      fun _ h => mem_range.mpr (Nat.mem_primesBelow.mp h).1)).trans (card_range y).le
  have hc : 3 * (y.primesBelow.card : ℝ) / y ≤ 3 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (show 0 < y by omega) : 0 < (y:ℝ))]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsize) (by norm_num)
  obtain ⟨n,hn,_,_,h⟩ := simultaneous hy
  refine ⟨n,by unfold y at hn; omega,?_⟩
  intro b
  linarith only [h b,half_sum y,hlarge,hsum,hc]

end Erdos460.Exchange
