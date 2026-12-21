import GreedyPool

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset
open scoped Classical

noncomputable section
namespace Erdos460.Exchange

variable {b : Bool} {n t y d e p r : ℕ} {A : Finset ℕ}

/-- A retained even source forces an odd label and a double step. -/
theorem locked_step (ha : prefixOK b n y A) (hl : locked b n y A)
    (hd : d ∈ A \ initial b n y) (h : blocked b n y A d e p) :
    p ≠ 2 ∧ 2*p+e ≤ d := by
  obtain ⟨hdiv,hle⟩ := label_distance ha (mem_sdiff.mp hd).1 h
  have h1 := avoids_two ha hl hd
  have h2 : ¬2 ∣ n-e := by
    obtain ⟨hi,ho⟩ := mem_sdiff.mp h.1
    have he := (initial_ok b n y).1
    intro heven
    rcases hl with ⟨hb,hn⟩ | ⟨r,hr,hr2⟩
    · exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,heven,hn⟩ (he.2.1 e hi hb)
    obtain ⟨hr,ha'⟩ := mem_inter.mp hr
    exact ho ((different_labels he Nat.prime_two hi hr heven hr2).symm ▸ ha')
  have hp : ¬ 2 ∣ p := fun k => h1 (k.trans h.2.2.2.1)
  have hdn := (ha.1.1 d (mem_sdiff.mp hd).1).2
  have hed := h.2.1
  have hu := Nat.dvd_sub hdiv (dvd_refl p)
  have hv := Nat.le_of_dvd (show 0 < d-e-p by omega) hu
  constructor <;> omega

theorem locked_scope (ha : prefixOK b n y A) (hl : locked b n y A)
    (hr : r ∈ initial b n y \ A) (hmin : ∀ e ∈ initial b n y \ A, r ≤ e)
    (ht : ∀ p, 2*p+r ≤ y → p < t) :
    loss b n y A ≤ oddPool t r - 1 / (r : ℝ) := by
  have hm : mass (A \ initial b n y) ≤ oddPool t r := by
    apply labels_le ha (fun q => if q = 2 then 0 else 1 / (2*(q : ℝ)+r)) _ t.primesBelow
    · intro d hd e p h
      obtain ⟨hp,hstep⟩ := locked_step ha hl hd h
      have hdy := ha.2 d (mem_sdiff.mp hd).1
      have hre := hmin e h.1
      have hp0 := h.2.2.1.pos
      refine ⟨Nat.mem_primesBelow.mpr ⟨ht p (by omega),h.2.2.1⟩,?_⟩
      rw [ite_eq_right hp]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show 2*p+r ≤ d by omega)
    intro p
    split <;> positivity
  rw [loss,mass_difference]
  exact sub_le_sub hm (mass_point hr)

theorem short_lock (ha : prefixOK b n y A) (hl : locked b n y A)
    (hr : r ∈ initial b n y \ A) (hmin : ∀ e ∈ initial b n y \ A, r ≤ e)
    (hy : y ≤ 17) : loss b n y A ≤ 0 := by
  have hr0 := ((initial_ok b n y).1.1 _ (mem_sdiff.mp hr).1).1
  have hx : (0 : ℝ) < r := Nat.cast_pos.mpr hr0
  have reduce (t : ℕ) (a : ℝ) (ht : ∀ p, 2*p+r ≤ y → p < t)
      (h : (r : ℝ) ≤ a) (hb : a * oddPool t a ≤ 1) : loss b n y A ≤ 0 :=
    (locked_scope ha hl hr hmin ht).trans (sub_nonpos.mpr (small_scaled hx h hb))
  by_cases h3 : r ≤ 3
  · apply reduce 9 3 (by intros; omega) (by exact_mod_cast h3)
    rw [oddPool,show Nat.primesBelow 9 = {2,3,5,7} by decide]
    norm_num
  by_cases h7 : r ≤ 7
  · apply reduce 7 7 (by intros; omega) (by exact_mod_cast h7)
    rw [oddPool,show Nat.primesBelow 7 = {2,3,5} by decide]
    norm_num
  have hry := (initial_ok b n y).2 r (mem_sdiff.mp hr).1
  apply reduce 5 17 (by intros; omega) (by exact_mod_cast (show r ≤ 17 by omega))
  rw [oddPool,show Nat.primesBelow 5 = {2,3} by decide]
  norm_num

theorem locked_sharp (ha : prefixOK b n y A) (hl : locked b n y A) :
    loss b n y A ≤ 0 ∨ loss b n y A < price 1 y - 1 := by
  by_cases hne : (initial b n y \ A).Nonempty
  · let r := (initial b n y \ A).min' hne
    have hr : r ∈ initial b n y \ A := min'_mem _ hne
    have hmin : ∀ e ∈ initial b n y \ A, r ≤ e := fun e he => min'_le _ _ he
    have hr0 := ((initial_ok b n y).1.1 _ (mem_sdiff.mp hr).1).1
    have hx : (0 : ℝ) < r := Nat.cast_pos.mpr hr0
    by_cases h17 : y ≤ 17
    · exact .inl (short_lock ha hl hr hmin h17)
    right
    obtain ⟨h8,h12,h24⟩ := medium_pools hx
    by_cases h19 : y ≤ 19
    · have c := locked_scope ha hl hr hmin (t := 10) (by intros; omega)
      rw [oddPool,show Nat.primesBelow 10 = Nat.primesBelow 8 by decide,
          ← oddPool] at c
      exact c.trans_lt (h8.trans_le (sub_le_sub (price_mono 1 (by omega)) le_rfl))
    by_cases h23 : y ≤ 23
    · have c := locked_scope ha hl hr hmin (t := 12) (by intros; omega)
      exact c.trans_lt (h12.trans_le (sub_le_sub (price_mono 1 (by omega)) le_rfl))
    have c := locked_scope ha hl hr hmin (t := y) (by intros; omega)
    have hg := pool_gap hx (show 24 ≤ y by omega)
    linarith only [c,hg,h24]
  left
  rw [loss,mass_difference,not_nonempty_iff_eq_empty.mp hne]
  have hs : A \ initial b n y = ∅ := by
    by_contra h
    obtain ⟨d,hd⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨e,_,he⟩ := obstruction ha hd
    exact hne ⟨e,he.1⟩
  rw [hs,sub_self]

end Erdos460.Exchange
