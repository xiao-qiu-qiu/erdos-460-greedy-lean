import GreedyPhase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset
open scoped Classical

noncomputable section
namespace Erdos460.Exchange

variable {b : Bool} {n y d e p q r : ℕ} {A : Finset ℕ}

/-- Charge the good points injectively to primes. A unique exceptional
new point may instead be paid for out of a removed point other than r. -/
theorem one_exception (ha : prefixOK b n y A)
    (hh : r ∈ initial b n y \ A) (hmin : ∀ e ∈ initial b n y \ A, r ≤ e)
    (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q)
    (bad : ℕ → ℕ → ℕ → Prop)
    (unique : ∀ d ∈ A \ initial b n y, ∀ e q, blocked b n y A d e q → bad d e q →
      ∀ v ∈ A \ initial b n y, ∀ u s, blocked b n y A v u s → bad v u s → d = v)
    (extra : ∀ d ∈ A \ initial b n y, ∀ e q, blocked b n y A d e q → bad d e q → e ≠ r)
    (good : ∀ d ∈ A \ initial b n y, ∀ e q, blocked b n y A d e q → ¬ bad d e q →
      1 / (d : ℝ) ≤ f q) :
    loss b n y A ≤ (∑ q ∈ (y+1-r).primesBelow, f q) - 1/(r : ℝ) := by
  let S := A \ initial b n y
  choose! e p h using fun d (hd : d ∈ S) => obstruction ha hd
  have cost (B : Finset ℕ) (hB : B ⊆ S) (hgood : ∀ d ∈ B, ¬ bad d (e d) (p d)) :
      mass B ≤ ∑ q ∈ (y+1-r).primesBelow, f q := by
    refine sum_le_sum_of_injOn p ?_ ?_ ?_ (fun q _ _ => hf q)
    · intro d hd k hk he
      obtain ⟨_,_,hp,hpd,_⟩ := h d (hB hd)
      have hpk := (h k (hB hk)).2.2.2.1
      rw [← he] at hpk
      exact different_labels ha.1 hp (mem_sdiff.mp (hB hd)).1 (mem_sdiff.mp (hB hk)).1 hpd hpk
    · rintro q hq
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
      have ht := h d (hB hd)
      have hde := (mem_sdiff.mp (hB hd)).1
      have hm := hmin _ ht.1
      have hed := ht.2.1
      have hdy := ha.2 d hde
      have hl := (label_distance ha hde ht).2
      exact Nat.mem_primesBelow.mpr ⟨by omega,ht.2.2.1⟩
    intro d hd
    exact good d (hB hd) _ _ (h d (hB hd)) (hgood d hd)
  rw [loss, mass_difference]
  by_cases hall : ∀ d ∈ S, ¬ bad d (e d) (p d)
  · exact sub_le_sub (cost S (Subset.refl _) hall) (mass_point hh)
  push Not at hall
  obtain ⟨d,hd,hbad⟩ := hall
  have hcost := cost (S.erase d) (erase_subset _ _) (by
    intro v hv hvb
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    exact hne (unique v hv _ _ (h v hv) hvb d hd _ _ (h d hd) hbad))
  have he := (h d hd).1
  have hne := extra d hd _ _ (h d hd) hbad
  have hef := mass_point (mem_erase.mpr ⟨hne,he⟩)
  have he0 := ((initial_ok b n y).1.1 _ (mem_sdiff.mp he).1).1
  have hle : 1 / (d : ℝ) ≤ 1 / (e d : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr he0) (Nat.cast_le.mpr (h d hd).2.1.le)
  have remove (B : Finset ℕ) (x : ℕ) (hx : x ∈ B) :
      mass B = mass (B.erase x) + 1 / (x : ℝ) :=
    (sum_erase_add B (fun i : ℕ => 1 / (i : ℝ)) hx).symm
  rw [remove _ d hd,remove _ r hh]
  linarith only [hcost,hef,hle]

/-- Without the right residue, either the prime is unused or the cost
of its new point is absorbed entirely by the second removal. -/
theorem missing_prime (ha : prefixOK b n y A) (hr : 1 ≤ r)
    (hh : r ∈ initial b n y \ A) (hmin : ∀ e ∈ initial b n y \ A, r ≤ e)
    (hp : p ∈ (y+1-r).primesBelow) (hmiss : ¬ p ∣ n-r) :
    loss b n y A ≤ price r y - 1/(r : ℝ) - charge p r := by
  let f := fun q : ℕ => if q = p then (0 : ℝ) else charge q r
  have hs : ∑ q ∈ (y+1-r).primesBelow, f q = price r y - charge p r := by
    rw [← sum_erase_add _ _ hp,show price r y =
      ∑ q ∈ (y+1-r).primesBelow, charge q r from rfl,
      ← sum_erase_add _ (fun q => charge q r) hp, add_sub_cancel_right,
      show f p = 0 from ite_eq_left rfl, add_zero]
    exact sum_congr rfl fun q hq => ite_eq_right (mem_erase.mp hq).1
  rw [sub_right_comm, ← hs]
  apply one_exception ha hh hmin f _ (fun _ _ q => q = p)
  · rintro d hd e q h rfl v hv u s hv' rfl
    exact different_labels ha.1 h.2.2.1 (mem_sdiff.mp hd).1 (mem_sdiff.mp hv).1
      h.2.2.2.1 hv'.2.2.2.1
  · rintro d hd e q h rfl rfl
    exact hmiss h.2.2.2.2
  · intro d hd e q h hgood
    have ht := hmin e h.1
    have hed := h.2.1
    have hl := (label_distance ha (mem_sdiff.mp hd).1 h).2
    rw [show f q = charge q r from ite_eq_right hgood]
    unfold charge
    exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (by omega))
  intro q
  dsimp [f,charge]
  split <;> positivity

def adjusted (n r q : ℕ) : ℝ :=
  if q ∣ n-r then charge q r else charge (2*q) (r+1)

/-- Once an even source at r was dropped, all other dropped sources
are odd. Outside the one possible new even source, a wrong residue
therefore costs at least two steps of that prime. -/
theorem all_phases (ha : prefixOK b n y A) (hr : 1 ≤ r)
    (hh : r ∈ initial b n y \ A) (hmin : ∀ e ∈ initial b n y \ A, r ≤ e)
    (heven : 2 ∣ n-r) :
    loss b n y A ≤ (∑ q ∈ (y+1-r).primesBelow, adjusted n r q) - 1/(r : ℝ) := by
  apply one_exception ha hh hmin (adjusted n r) _ (fun d e _ => 2 ∣ n-d ∧ e ≠ r)
  · intro d hd e q _ h v hv u s _ k
    exact different_labels ha.1 Nat.prime_two (mem_sdiff.mp hd).1 (mem_sdiff.mp hv).1 h.1 k.1
  · intro d hd e q _ ht
    exact ht.2
  · intro d hd e q h hg
    have hem := hmin e h.1
    have hed := h.2.1
    obtain ⟨hdiv,hle⟩ := label_distance ha (mem_sdiff.mp hd).1 h
    unfold adjusted charge
    split
    · exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (by omega))
    rename_i hmiss
    have hne : e ≠ r := by
      rintro rfl
      exact hmiss h.2.2.2.2
    have h1 : ¬2 ∣ n-d := fun hd => hg ⟨hd,hne⟩
    have h2 : ¬2 ∣ n-e := fun he => hne (different_labels (initial_ok b n y).1
      Nat.prime_two (mem_sdiff.mp h.1).1 (mem_sdiff.mp hh).1 he heven)
    have hq : ¬ 2 ∣ q := fun hq => h1 (hq.trans h.2.2.2.1)
    have hdn := (ha.1.1 d (mem_sdiff.mp hd).1).2
    have hu := Nat.dvd_sub hdiv (dvd_refl q)
    have hv := Nat.le_of_dvd (show 0 < d-e-q by omega) hu
    exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (by omega))
  intro q
  unfold adjusted charge
  split <;> positivity

end Erdos460.Exchange
