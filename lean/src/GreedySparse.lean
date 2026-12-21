import GreedySift
import GreedySquares

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset

namespace Erdos460

private theorem shifted_reciprocal_sq {d i : ℕ} (hd : 0 < d) (hi : i ≤ d) :
    (1 / (d : ℝ)) ^ 2 ≤ 4 * (1 / ((d + i : ℕ) : ℝ)) ^ 2 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdi : (0 : ℝ) < ((d + i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h : 1 / (d : ℝ) ≤ 2 * (1 / ((d + i : ℕ) : ℝ)) := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hd' hdi, one_mul]
    exact_mod_cast (show d + i ≤ 2 * d by omega)
  calc
    _ ≤ (2 * (1 / ((d + i : ℕ) : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = 4 * (1 / ((d + i : ℕ) : ℝ)) ^ 2 := by ring

theorem sparse_squares {T p : ℕ} (ht : 0 < T) (htp : T ≤ p) (hp : p.Prime) (N : ℕ) :
    (∑ d ∈ permitted T p N, (1 / (d : ℝ)) ^ 2) * (T : ℝ) ≤
      8 / (p : ℝ) * T.totient := by
  let units := (range T).filter (Nat.Coprime T)
  have hcard : units.card = T.totient := rfl
  -- The residue of d + 1 and the translated point determine i modulo T.
  let encode : ℕ × ℕ → ℕ × ℕ := fun x => (x.1 + x.2, (x.1 + 1) % T)
  have hinj : Set.InjOn encode (↑(permitted T p N ×ˢ range T) : Set (ℕ × ℕ)) := by
    rintro ⟨d, i⟩ hdi ⟨e, j⟩ hej heq
    have hi : i < T := mem_range.mp (mem_product.mp hdi).2
    have hj : j < T := mem_range.mp (mem_product.mp hej).2
    have hsum : d + i = e + j := congrArg Prod.fst heq
    have hmod : d + 1 ≡ e + 1 [MOD T] := congrArg Prod.snd heq
    have hadd : d + 1 + i = e + 1 + j := by omega
    have hij : i ≡ j [MOD T] := hmod.add_left_cancel (by rw [Nat.ModEq, hadd])
    rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hij
    exact Prod.ext (show d = e by omega) hij
  have hsub : (permitted T p N ×ˢ range T).image encode ⊆ Icc p (N + T) ×ˢ units := by
    intro y hy
    obtain ⟨⟨d, i⟩, hdi, rfl⟩ := mem_image.mp hy
    obtain ⟨hd, hi⟩ := mem_product.mp hdi
    obtain ⟨hdN, hcop⟩ := mem_filter.mp hd
    obtain ⟨hpd, hdn⟩ := mem_Icc.mp hdN
    have hiT : i < T := mem_range.mp hi
    have hc : Nat.Coprime T (d + 1) := hcop
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec] at hc
    have hunit : Nat.Coprime T ((d + 1) % T) :=
      (Nat.coprime_iff_gcd_eq_one.mpr hc).symm
    change (d + i, (d + 1) % T) ∈ Icc p (N + T) ×ˢ units
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hpd.trans (Nat.le_add_right d i),
      Nat.add_le_add hdn hiT.le⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ ht), hunit⟩⟩
  calc
    _ = ∑ x ∈ permitted T p N ×ˢ range T, (1 / (x.1 : ℝ)) ^ 2 := by
      rw [sum_product_right]
      change _ = ∑ _i ∈ range T, ∑ d ∈ permitted T p N, (1 / (d : ℝ)) ^ 2
      rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ Icc p (N + T) ×ˢ units, 4 * (1 / (y.1 : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum_of_injOn encode hinj hsub ?_ ?_
      · rintro ⟨d, i⟩ hdi
        obtain ⟨hd, hi⟩ := mem_product.mp hdi
        have hpd : p ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
        have hiT : i < T := mem_range.mp hi
        exact shifted_reciprocal_sq (hp.pos.trans_le hpd) (hiT.le.trans (htp.trans hpd))
      · intro y _ _
        positivity
    _ = (4 * ∑ d ∈ Icc p (N + T), (1 / (d : ℝ)) ^ 2) * (T.totient : ℝ) := by
      rw [sum_product_right]
      change (∑ _r ∈ units, ∑ d ∈ Icc p (N + T), 4 * (1 / (d : ℝ)) ^ 2) = _
      rw [sum_const, nsmul_eq_mul, hcard, ← mul_sum, mul_comm]
    _ ≤ (4 * (2 / (p : ℝ))) * (T.totient : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Erdos460.reciprocal_squares_le hp (N + T))
          (by norm_num)) (by positivity)
    _ = 8 / (p : ℝ) * T.totient := by ring

end Erdos460
