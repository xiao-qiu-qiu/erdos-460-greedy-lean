import GreedyBranch
import GreedyNeighbor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset
open scoped Classical

namespace Erdos460.SquareClock

variable {U a b p q : ℕ}

/-- Full scan of the sources U,U-1,...,1. Includes the source U. -/
def Picked (U a : ℕ) : Prop :=
  0 < a ∧ a ≤ U ∧ (a = U ∨ U-a ∈ selected true U)

theorem zero_scan (ha : 0 < a) (hlt : a < U) :
    Picked U a ↔ U-a ∈ selected true U := by
  simp [Picked, ha, hlt.le, hlt.ne]

theorem shift_scan (ha : 0 < a) (hle : a ≤ U) :
    Picked U a ↔ U+1-a ∈ selected false (U+1) := by
  rw [selected_neighbor (ha.trans_le hle), mem_insert, mem_image]
  constructor
  · rintro ⟨_,_,he | hs⟩
    · left
      omega
    · exact Or.inr ⟨U-a, hs, by omega⟩
  · rintro (he | ⟨d,hd,he⟩)
    · exact ⟨ha,hle,Or.inl (by omega)⟩
    · exact ⟨ha,hle,Or.inr (by rwa [show U-a = d by omega])⟩

theorem unique_owner (hp : p.Prime) (ha : Picked U a) (hb : Picked U b)
    (hpa : p ∣ a) (hpb : p ∣ b) : a = b := by
  have h0 (m : ℕ) (hm : Picked U m) (hpm : p ∣ m) (hpu : p ∣ U) : m = U := by
    rcases hm.2.2 with he | hs
    · exact he
    exact (Forest.selected_avoids hs hp hpu (Nat.dvd_sub hpu hpm)).elim
  by_cases hd : p ∣ U
  · exact (h0 a ha hpa hd).trans (h0 b hb hpb hd).symm
  have hs := ha.2.2.resolve_left (fun h => hd (h ▸ hpa))
  have ht := hb.2.2.resolve_left (fun h => hd (h ▸ hpb))
  have h₁ : p ∣ U - (U-a) := by rwa [Nat.sub_sub_self ha.2.1]
  have h₂ : p ∣ U - (U-b) := by rwa [Nat.sub_sub_self hb.2.1]
  have he := Forest.owner_unique hp hs ht h₁ h₂
  have := ha.2.1
  have := hb.2.1
  omega

theorem obstruction (ha : 0 < a) (hu : a ≤ U) (h : ¬Picked U a) :
    ∃ b p, Picked U b ∧ a < b ∧ p.Prime ∧ p ∣ a ∧ p ∣ b := by
  have hlt : a < U := lt_of_le_of_ne hu (fun he => h ⟨ha,hu,Or.inl he⟩)
  rw [zero_scan ha hlt, scan_iff (by omega) (by omega)] at h
  push Not at h
  obtain ⟨d,hd,hbad⟩ := h
  rw [Nat.sub_sub_self hu] at hbad
  obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have := mem_prefix_le hd
  refine ⟨U-d,p,⟨by omega,by omega,?_⟩,by omega,hp,hpa,hpb⟩
  by_cases hz : d = 0
  · left
    omega
  right
  rw [Nat.sub_sub_self (by omega : d ≤ U)]
  exact mem_filter.mpr ⟨prefix_mono true U (by omega : U-a-1 ≤ U-1) hd,by omega⟩

theorem first_multiple (hp : p.Prime) (h : p ≤ U) :
    ∃ a, Picked U a ∧ p ∣ a := by
  by_cases hs : Picked U p
  · exact ⟨p,hs,dvd_refl _⟩
  obtain ⟨a,q,ha,_,hq,hqp,hqa⟩ := obstruction hp.pos h hs
  rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqp] at hqa
  exact ⟨a,ha,hqa⟩

/-- A prime cannot wait beyond its own square. -/
theorem by_square (hp : p.Prime) (h : p*p ≤ U) (ha : Picked U a) (hpa : p ∣ a) :
    p*p ≤ a := by
  by_cases hs : Picked U (p*p)
  · exact (unique_owner hp hs ha (dvd_mul_right _ _) hpa).le
  obtain ⟨b,q,hb,hlt,hq,hqpp,hqb⟩ := obstruction (Nat.mul_pos hp.pos hp.pos) h hs
  have hqp : q ∣ p := (hq.dvd_mul.mp hqpp).elim id id
  rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqp] at hqb
  exact hlt.le.trans (unique_owner hp hb ha hqb hpa).le

end Erdos460.SquareClock
