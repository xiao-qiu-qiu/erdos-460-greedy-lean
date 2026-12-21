import GreedyParity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset
open scoped Classical

noncomputable section
namespace Erdos460.Exchange

variable {b : Bool} {n y d e p q r : ℕ} {A B : Finset ℕ}

def candidate (y : ℕ) := insert 2 (replacements y.primesBelow)

def shiftOne (A : Finset ℕ) := insert 1 (A.image Nat.succ)

theorem two_rough (h : aligned n y) (hy : 2 ≤ y) : Rough n 2 := by
  rintro ⟨p,hp,h2,hd⟩
  have h1 := h.2 p hp (by omega)
  have hn := h.1
  apply hp.not_dvd_one
  have he := Nat.dvd_sub h1 hd
  rwa [show n-1-(n-2) = 1 by omega] at he

theorem initial_one (b : Bool) (h : aligned n y) (hy : 2 ≤ y) :
    initial b n y = {1, 2} := by
  have hn := h.1
  have h1 := first_selected b (show 1 < n by omega)
  ext d
  rw [mem_insert, mem_singleton]
  constructor
  · intro hd
    obtain ⟨hs,hdy⟩ := mem_filter.mp hd
    have h0 := (mem_filter.mp hs).2.1
    by_contra! hbad
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show d-1 ≠ 1 by omega)
    have hpy : p ≤ y := (Nat.le_of_dvd (by omega : 0 < d-1) hpd).trans (by omega)
    have hd1 := h.2 p hp hpy
    have hd' := Nat.dvd_sub hd1 hpd
    rw [show n-1-(d-1) = n-d by omega] at hd'
    exact hbad.1 (unique hp hs h1 hd' hd1)
  · rintro (rfl | rfl)
    · exact mem_filter.mpr ⟨h1, by omega⟩
    exact mem_filter.mpr ⟨rough_selected (by omega) (by omega) (two_rough h hy),hy⟩

theorem initial_shift (hn : 0 < n) (y : ℕ) :
    initial false (n+1) (y+1) = shiftOne (initial true n y) := by
  ext d
  rw [initial, selected_neighbor hn, shiftOne, initial, mem_filter, mem_insert,
    mem_insert, mem_image, mem_image]
  constructor
  · rintro ⟨rfl | ⟨e,he,rfl⟩,hu⟩
    · exact .inl rfl
    exact .inr ⟨e,mem_filter.mpr ⟨he,by omega⟩,rfl⟩
  rintro (rfl | ⟨e,he,rfl⟩)
  · exact ⟨.inl rfl,by omega⟩
  obtain ⟨he,hle⟩ := mem_filter.mp he
  exact ⟨.inr ⟨e,he,rfl⟩,by omega⟩

theorem two_compatible (h : aligned n y) (hp : p ∈ y.primesBelow) :
    (n-2).Coprime (n-(p+1)) := by
  have hn := h.1
  obtain ⟨hpy,hprime⟩ := Nat.mem_primesBelow.mp hp
  have := hprime.two_le
  apply Nat.coprime_of_dvd
  intro q hq h1 h2
  have hle := distance_bound (show p+1 < n by omega) (show 2 < p+1 by omega) h1 h2
  have he := Nat.dvd_sub (h.2 q hq (by omega)) h1
  apply hq.not_dvd_one
  rwa [show n-1-(n-2) = 1 by omega] at he

theorem two_out (y : ℕ) : 2 ∉ replacements y.primesBelow := by
  intro he
  obtain ⟨p,hp,h⟩ := mem_image.mp he
  have := Nat.two_le_of_mem_primesBelow hp
  omega

theorem candidate_ok (b : Bool) (h : aligned n y) (hy : 2 ≤ y) :
    prefixOK b n y (candidate y) := by
  have hn := h.1
  have hs : 2 ∈ selected b n := rough_selected (by omega) (by omega) (two_rough h hy)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro d hd
    rcases mem_insert.mp hd with rfl|hd
    · omega
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    have := Nat.lt_of_mem_primesBelow hp
    omega
  · intro d hd hb
    rcases mem_insert.mp hd with rfl|hd
    · exact (selected_feasible b n).2.1 _ hs hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    exact seed_ok h (Nat.lt_of_mem_primesBelow hp)
  · intro d hd e he hne
    rcases mem_insert.mp hd with rfl|hd <;> rcases mem_insert.mp he with rfl|he
    · exact False.elim (hne rfl)
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      exact two_compatible h hp
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
      exact (two_compatible h hp).symm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp he
    exact compatible h hp hq (fun eq => hne (congrArg Nat.succ eq))
  intro d hd
  rcases mem_insert.mp hd with rfl|hd
  · exact hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
  exact Nat.lt_of_mem_primesBelow hp

theorem prefix_shift (hn : 0 < n) (ha : prefixOK true n y A) :
    prefixOK false (n+1) (y+1) (shiftOne A) := by
  refine ⟨⟨?_,by simp,?_⟩,?_⟩
  · intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · omega
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    have := (ha.1.1 p hp).2
    omega
  · intro d hd e he hne
    rcases mem_insert.mp hd with rfl|hd <;> rcases mem_insert.mp he with rfl|he
    · exact False.elim (hne rfl)
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      simpa using (ha.1.2.1 p hp rfl).symm
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
      simpa using ha.1.2.1 p hp rfl
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp he
    simpa using ha.1.2.2 p hp q hq (fun eq => hne (congrArg Nat.succ eq))
  intro d hd
  rcases mem_insert.mp hd with rfl|hd
  · omega
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
  exact Nat.succ_le_succ (ha.2 p hp)

theorem attains_one (b : Bool) (h : aligned n y) (hy : 2 ≤ y) :
    loss b n y (candidate y) = price 1 y - 1 := by
  rw [loss, initial_one b h hy, mass, candidate, sum_insert (two_out y),
    mass, price, Nat.add_sub_cancel, replacements, sum_image (Nat.succ_injective.injOn)]
  norm_num
  ring_nf

theorem attains_two (h : aligned n y) (hy : 2 ≤ y) :
    loss false (n+1) (y+1) (shiftOne (candidate y)) = price 2 (y+1) - 1/2 := by
  have hn : 0 < n := by have := h.1; omega
  have h1 : 1 ∉ (candidate y).image Nat.succ := by
    intro he
    obtain ⟨d,hd,hd1⟩ := mem_image.mp he
    have := ((candidate_ok true h hy).1.1 d hd).1
    omega
  rw [loss, initial_shift hn, initial_one true h hy, mass, shiftOne, sum_insert h1,
    sum_image (Nat.succ_injective.injOn), candidate, sum_insert (two_out y),
    replacements, sum_image (Nat.succ_injective.injOn), mass, shiftOne, price,
    show y+1+1-2 = y by omega]
  norm_num
  ring_nf

theorem maximizer_one (h : aligned n y) (hy : 2 ≤ y) (hp : 3 ≤ price 1 y) :
    ∀ b : Bool, prefixOK b n y (candidate y) ∧
      loss b n y (candidate y) = price 1 y - 1 ∧
      ∀ m S, 1 < m → prefixOK b m y S → (b = true ∨ ¬2 ∣ m) →
        loss b m y S ≤ loss b n y (candidate y) := by
  intro b
  refine ⟨candidate_ok b h hy,attains_one b h hy,?_⟩
  intro m S hm hs lock
  rw [attains_one b h hy]
  cases b
  · exact unseeded_odd hs hm (by omega) hp (lock.resolve_left (by decide))
  exact seeded_bound hs hm (by omega) hp

theorem maximizer_two (h : aligned n y) (hy : 2 ≤ y) (hp : 3 ≤ price 1 (y+1)) :
    let D := shiftOne (candidate y)
    prefixOK false (n+1) (y+1) D ∧
      loss false (n+1) (y+1) D = price 2 (y+1) - 1/2 ∧
      ∀ m S, 2 < m → prefixOK false m (y+1) S →
        loss false m (y+1) S ≤ loss false (n+1) (y+1) D := by
  intro D
  have hn : 0 < n := by have := h.1; omega
  refine ⟨prefix_shift hn (candidate_ok true h hy),attains_two h hy,?_⟩
  intro m S hm hs
  unfold D
  rw [attains_two h hy]
  exact unseeded_bound hs hm (by omega) hp

end Erdos460.Exchange
