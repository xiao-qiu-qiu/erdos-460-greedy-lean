import GreedySift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset
open scoped Classical

namespace Erdos460

private theorem factorial_coprime_period (A B : ℕ) :
    Nat.Coprime A.factorial (period A B) := by
  unfold period
  refine Nat.coprime_prod_right_iff.mpr ?_
  intro q hq
  obtain ⟨hAB, hprime⟩ := mem_filter.mp hq
  exact (hprime.coprime_factorial_of_lt (mem_Ioc.mp hAB).1).symm

private theorem prime_dvd_period {A B q : ℕ} (hq : q.Prime) (ha : A < q) (hb : q ≤ B) :
    q ∣ period A B := by
  unfold period
  exact dvd_prod_of_mem (fun r : ℕ => r) (mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha, hb⟩, hq⟩)

private theorem shift_charge_le {s : ℝ} (hs : 1 < s) {A B p m i : ℕ}
    (hp : p ≤ B) (hi : i * period A B < m) :
    charge s A p m ≤ charge s A p (m - i * period A B) := by
  have hmod : m - i * period A B ≡ m [MOD period A B] := by
    rw [Nat.modEq_iff_dvd' (Nat.sub_le _ _), Nat.sub_sub_self hi.le]
    exact dvd_mul_left _ _
  by_cases h : hit A p m
  · obtain ⟨hpass, hprime, ha, hd⟩ := h
    have hnew : hit A p (m - i * period A B) := by
      refine ⟨?_, hprime, ha, (hmod.dvd_iff (prime_dvd_period hprime ha hp)).mpr hd⟩
      intro q hq haq hqp hdiv
      exact hpass q hq haq hqp
        ((hmod.dvd_iff (prime_dvd_period hq haq (hqp.le.trans hp))).mp hdiv)
    unfold charge
    rw [ite_eq_left (show hit A p m from ⟨hpass, hprime, ha, hd⟩), ite_eq_left hnew]
    unfold wt
    exact one_div_le_one_div_of_le
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)) _)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le _ _))
        (zero_lt_one.trans hs).le)
  · rw [charge, ite_eq_right h]
    exact charge_nonneg _ _ _ _

-- The common shifted value fixes i * L modulo Q, hence fixes the copy index i.
private theorem shift_inj {Q L d : ℕ} {T : Finset ℕ} (hcop : Nat.Coprime Q L)
    (hT : ∀ n ∈ T, Q ∣ n + 1 ∧ Q * L < n - d) :
    Set.InjOn (fun x : ℕ × ℕ => x.1 - d - x.2 * L) ↑(T ×ˢ range Q) := by
  rintro ⟨n, i⟩ hn ⟨m, j⟩ hm heq
  obtain ⟨hnQ, hnL⟩ := hT n (mem_product.mp hn).1
  obtain ⟨hmQ, hmL⟩ := hT m (mem_product.mp hm).1
  have hi : i < Q := mem_range.mp (mem_product.mp hn).2
  have hj : j < Q := mem_range.mp (mem_product.mp hm).2
  have hin := (Nat.mul_le_mul_right L hi.le).trans_lt hnL
  have hjm := (Nat.mul_le_mul_right L hj.le).trans_lt hmL
  change n - d - i * L = m - d - j * L at heq
  have hmul : i * L ≡ j * L [MOD Q] := by
    apply Nat.ModEq.add_left_cancel' (n - d - i * L + d + 1)
    rw [show n - d - i * L + d + 1 + i * L = n + 1 by omega,
        show n - d - i * L + d + 1 + j * L = m + 1 by omega]
    exact hnQ.modEq_zero_nat.trans hmQ.zero_modEq_nat
  have hij := (Nat.ModEq.cancel_right_of_coprime hcop.gcd_eq_one hmul).eq_of_lt_of_lt hi hj
  subst j
  have hnm : n = m := by omega
  subst m
  rfl

private theorem long_charge {s : ℝ} (hs : 1 < s) {A B p Q d : ℕ} (hp : p ≤ B)
    (hcop : Nat.Coprime Q (period A B)) (T : Finset ℕ)
    (hT : ∀ n ∈ T, Q ∣ n + 1 ∧ Q * period A B < n - d) :
    (∑ n ∈ T, charge s A p (n - d)) * (Q : ℝ) ≤ chargeMass s A p := by
  let f : ℕ × ℕ → ℕ := fun x => x.1 - d - x.2 * period A B
  have hinj : Set.InjOn f ↑(T ×ˢ range Q) := shift_inj hcop hT
  calc
    _ = ∑ x ∈ T ×ˢ range Q, charge s A p (x.1 - d) := by
      rw [sum_product, sum_mul]
      refine sum_congr rfl fun n _ => ?_
      change charge s A p (n - d) * (Q : ℝ) = ∑ _i ∈ range Q, charge s A p (n - d)
      rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ T ×ˢ range Q, charge s A p (f x) := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨hn, hi⟩ := mem_product.mp hx
      have hstep := Nat.mul_le_mul_right (period A B) (mem_range.mp hi).le
      exact shift_charge_le hs hp (hstep.trans_lt (hT x.1 hn).2)
    _ = ∑ m ∈ (T ×ˢ range Q).image f, charge s A p m := by
      rw [sum_image hinj]
    _ ≤ chargeMass s A p :=
      (charge_summable hs A p).sum_le_tsum _ (fun m _ => charge_nonneg s A p m)

private theorem short_charge {s : ℝ} (hs : 1 < s) (A p d M : ℕ) (T : Finset ℕ)
    (hT : ∀ n ∈ T, d ≤ n ∧ n - d ≤ M) :
    (∑ n ∈ T, charge s A p (n - d)) ≤ (M : ℝ) + 1 := by
  have hc : T.card ≤ (range (M + 1)).card := by
    refine card_le_card_of_injOn (fun n => n - d) ?_ ?_
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (hT n hn).2)
    · intro n hn m hm heq
      have hdn := (hT n hn).1
      have hdm := (hT m hm).1
      change n - d = m - d at heq
      omega
  rw [card_range] at hc
  calc
    _ ≤ ∑ _n ∈ T, (1 : ℝ) := by
      refine sum_le_sum fun n _ => ?_
      unfold charge
      split
      · have hs0 := zero_lt_one.trans hs
        by_cases h : n - d = 0
        · simp [wt, h, Real.zero_rpow hs0.ne']
        have hbase : (1 : ℝ) ≤ ((n - d : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
        exact (one_div_le_one_div_of_le zero_lt_one (Real.one_le_rpow hbase hs0.le)).trans
          (by norm_num)
      · exact zero_le_one
    _ ≤ (M : ℝ) + 1 := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hc

theorem shifted_charge {s : ℝ} (hs : 1 < s) {A B p : ℕ} (hp : p ≤ B) (d N : ℕ) :
    (∑ n ∈ (aligned A.factorial N).filter (fun n => d ≤ n), charge s A p (n - d)) *
      (A.factorial : ℝ) ≤ chargeMass s A p +
        ((A.factorial : ℝ) * period A B + 1) * A.factorial := by
  let T := (aligned A.factorial N).filter (fun n => d ≤ n)
  let M := A.factorial * period A B
  rw [← sum_filter_add_sum_filter_not T (fun n => M < n - d), add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg A.factorial))
  · refine long_charge (d := d) hs hp (factorial_coprime_period A B) _ ?_
    intro n hn
    obtain ⟨hnT, hlarge⟩ := mem_filter.mp hn
    have halign : n ∈ aligned A.factorial N := (mem_filter.mp hnT).1
    unfold aligned at halign
    exact ⟨(mem_filter.mp halign).2, hlarge⟩
  · rw [← Nat.cast_mul]
    refine short_charge hs A p d M _ ?_
    intro n hn
    obtain ⟨hnT, hsmall⟩ := mem_filter.mp hn
    exact ⟨(mem_filter.mp hnT).2, le_of_not_gt hsmall⟩

end Erdos460
