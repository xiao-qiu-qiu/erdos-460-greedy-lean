import GreedyExchange

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset
open scoped Classical

noncomputable section
namespace Erdos460.Exchange

variable {b : Bool} {n y d e p q r : ℕ} {A B : Finset ℕ}

def initial (b : Bool) (n y : ℕ) := (selected b n).filter (· ≤ y)

def prefixOK (b : Bool) (n y : ℕ) (A : Finset ℕ) : Prop :=
  feasible b n A ∧ ∀ d ∈ A, d ≤ y

def price (r y : ℕ) : ℝ := ∑ p ∈ (y+1-r).primesBelow, 1 / ((p+r : ℕ) : ℝ)

def loss (b : Bool) (n y : ℕ) (A : Finset ℕ) : ℝ :=
  mass A - mass (initial b n y)

theorem initial_ok (b : Bool) (n y : ℕ) : prefixOK b n y (initial b n y) := by
  have t := selected_feasible b n
  exact ⟨⟨fun _ h => t.1 _ (mem_filter.mp h).1,
    fun _ h => t.2.1 _ (mem_filter.mp h).1,
    fun _ h _ k => t.2.2 _ (mem_filter.mp h).1 _ (mem_filter.mp k).1⟩,
    fun _ h => (mem_filter.mp h).2⟩

theorem first_initial (b : Bool) (hn : 1 < n) (hy : 1 ≤ y) :
    1 ∈ initial b n y := mem_filter.mpr ⟨first_selected b hn, hy⟩

theorem second_initial (hn : 2 < n) (hy : 2 ≤ y) :
    2 ∈ initial false n y := by
  refine mem_filter.mpr ⟨?_, hy⟩
  cases n with
  | zero => omega
  | succ m =>
    rw [selected_neighbor (by omega : 0 < m)]
    exact mem_insert_of_mem (mem_image_of_mem Nat.succ (first_selected true (by omega)))

theorem no_zero_false (n t : ℕ) : 0 ∉ greedyPrefix false n t := by
  induction t with
  | zero => simp [greedyPrefix]
  | succ t ih =>
    rw [greedyPrefix]
    split <;> simp [ih]

theorem different_labels (ha : feasible b n A) (hp : p.Prime)
    (hd : d ∈ A) (he : e ∈ A) (hpd : p ∣ n-d) (hpe : p ∣ n-e) : d = e := by
  by_contra h
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpd,hpe⟩ (ha.2.2 d hd e he h)

def blocked (b : Bool) (n y : ℕ) (A : Finset ℕ) (d e p : ℕ) : Prop :=
  e ∈ initial b n y \ A ∧ e < d ∧ p.Prime ∧ p ∣ n-d ∧ p ∣ n-e

/-- Every new point was blocked by a genuinely removed positive point. -/
theorem obstruction (ha : prefixOK b n y A) (hf : d ∈ A \ initial b n y) :
    ∃ e p, blocked b n y A d e p := by
  obtain ⟨hd, ho⟩ := mem_sdiff.mp hf
  obtain ⟨hd0, hdn⟩ := ha.1.1 d hd
  have hdy := ha.2 d hd
  have hbad : d ∉ selected b n := fun h => ho (mem_filter.mpr ⟨h, hdy⟩)
  rw [scan_iff hd0 hdn] at hbad
  push Not at hbad
  obtain ⟨e, he, hc⟩ := hbad
  have hed := mem_prefix_le he
  have h0 : 0 < e := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    cases b
    · exact no_zero_false n _ he
    · exact hc (by simpa using ha.1.2.1 d hd rfl)
  obtain ⟨p,hp,hpd,hpe⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hi : e ∈ selected b n :=
    mem_filter.mpr ⟨prefix_mono b n (by omega : d-1 ≤ n-1) he, by omega⟩
  refine ⟨e,p,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi,by omega⟩,?_⟩,by omega,hp,hpd,hpe⟩
  intro hea
  have := different_labels ha.1 hp hd hea hpd hpe
  omega

theorem mass_difference (A B : Finset ℕ) :
    mass A - mass B = mass (A \ B) - mass (B \ A) := by
  have h (S T : Finset ℕ) : mass (S \ T) + mass (S ∩ T) = mass S := by
    have hst : S ∩ T ⊆ S := inter_subset_left
    rw [mass, mass, mass, ← sum_sdiff hst]
    simp
  have h' := h B A
  rw [inter_comm B A] at h'
  linarith only [h A B,h']

theorem mass_point (hd : d ∈ A) : 1 / (d : ℝ) ≤ mass A :=
  single_le_sum (f := fun k : ℕ => 1 / (k : ℝ)) (fun _ _ => by positivity) hd

theorem mass_nonneg (A : Finset ℕ) : 0 ≤ mass A := sum_nonneg fun _ _ => by positivity

theorem labels_le (ha : prefixOK b n y A)
    (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) (P : Finset ℕ)
    (hw : ∀ d ∈ A \ initial b n y, ∀ e p, blocked b n y A d e p →
        p ∈ P ∧ 1 / (d : ℝ) ≤ f p) :
    mass (A \ initial b n y) ≤ ∑ p ∈ P, f p := by
  choose! e p h using fun d hd => obstruction ha (d := d) hd
  refine sum_le_sum_of_injOn p ?_ ?_ ?_ (fun q _ _ => hf q)
  · intro d hd k hk he
    obtain ⟨_,_,hp,hpd,_⟩ := h d hd
    have hpk := (h k hk).2.2.2.1
    rw [← he] at hpk
    exact different_labels ha.1 hp (mem_sdiff.mp hd).1 (mem_sdiff.mp hk).1 hpd hpk
  · rintro q hq
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
    exact (hw d hd _ _ (h d hd)).1
  intro d hd
  exact (hw d hd _ _ (h d hd)).2

theorem label_distance (ha : prefixOK b n y A) (hd : d ∈ A)
    (h : blocked b n y A d e p) : p ∣ d-e ∧ p ≤ d-e := by
  obtain ⟨_,hed,_,hpd,hpe⟩ := h
  have hn := (ha.1.1 d hd).2
  refine ⟨?_, distance_bound hn hed hpe hpd⟩
  rw [show d-e = n-e-(n-d) by omega]
  exact Nat.dvd_sub hpe hpd

theorem priced (ha : prefixOK b n y A) (hr : 1 ≤ r)
    (hmin : ∀ e ∈ initial b n y \ A, r ≤ e) :
    mass (A \ initial b n y) ≤ price r y := by
  apply labels_le ha (fun p => 1 / ((p+r : ℕ) : ℝ)) (fun _ => by positivity)
  intro d hd e p h
  have hde := (mem_sdiff.mp hd).1
  have hdy := ha.2 d hde
  have hed := h.2.1
  have hp := (label_distance ha hde h).2
  have he := hmin e h.1
  refine ⟨Nat.mem_primesBelow.mpr ⟨by omega,h.2.2.1⟩,?_⟩
  exact one_div_le_one_div_of_le (by positivity)
    (Nat.cast_le.mpr (by omega))

end Erdos460.Exchange
