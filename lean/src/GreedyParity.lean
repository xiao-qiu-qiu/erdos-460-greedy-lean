import GreedyFront

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset
open scoped Classical

noncomputable section
namespace Erdos460.Exchange

variable {b : Bool} {n y d e p q r : ℕ} {A B : Finset ℕ}

def locked (b : Bool) (n y : ℕ) (A : Finset ℕ) : Prop :=
  (b = true ∧ 2 ∣ n) ∨ ∃ r ∈ initial b n y ∩ A, 2 ∣ n-r

theorem avoids_two (ha : prefixOK b n y A) (hl : locked b n y A)
    (hd : d ∈ A \ initial b n y) : ¬2 ∣ n-d := by
  obtain ⟨ha',ho⟩ := mem_sdiff.mp hd
  intro h
  rcases hl with ⟨hb,hn⟩ | ⟨r,hr,hr2⟩
  · exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,h,hn⟩ (ha.1.2.1 d ha' hb)
  obtain ⟨hr,hr'⟩ := mem_inter.mp hr
  exact ho ((different_labels ha.1 Nat.prime_two ha' hr' h hr2).symm ▸ hr)

theorem even_step (ha : prefixOK b n y A) (hl : locked b n y A)
    (hd : d ∈ A \ initial b n y) (h : blocked b n y A d e p) :
    2*p+1 ≤ d := by
  obtain ⟨hdiv,hle⟩ := label_distance ha (mem_sdiff.mp hd).1 h
  have h1 := avoids_two ha hl hd
  have h2 : ¬2 ∣ n-e := by
    obtain ⟨hi,ho⟩ := mem_sdiff.mp h.1
    have he := (initial_ok b n y).1
    intro h
    rcases hl with ⟨hb,hn⟩ | ⟨r,hr,hr2⟩
    · exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,h,hn⟩ (he.2.1 e hi hb)
    obtain ⟨hr,ha'⟩ := mem_inter.mp hr
    exact ho ((different_labels he Nat.prime_two hi hr h hr2).symm ▸ ha')
  have hpd := h.2.2.2.1
  have hp : ¬ 2 ∣ p := fun h => h1 (h.trans hpd)
  have hdn := (ha.1.1 d (mem_sdiff.mp hd).1).2
  have he0 := ((initial_ok b n y).1.1 e (mem_sdiff.mp h.1).1).1
  have hed := h.2.1
  have hu := Nat.dvd_sub hdiv (dvd_refl p)
  have hv := Nat.le_of_dvd (show 0 < d-e-p by omega) hu
  omega

theorem locked_cost (ha : prefixOK b n y A) (hl : locked b n y A) :
    3 * loss b n y A ≤ 2 * price 1 y := by
  have hm : mass (A \ initial b n y) ≤
      ∑ p ∈ (y+1-1).primesBelow, (2 / 3 : ℝ) * (1 / ((p+1 : ℕ) : ℝ)) := by
    apply labels_le ha (fun p => (2 / 3 : ℝ) * (1 / ((p+1 : ℕ) : ℝ))) (fun _ => by positivity)
    intro d hd e p hp
    have h := even_step ha hl hd hp
    have hdy := ha.2 d (mem_sdiff.mp hd).1
    have hpos := hp.2.2.1.pos
    refine ⟨Nat.mem_primesBelow.mpr ⟨by omega, hp.2.2.1⟩,?_⟩
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have h3 : 3 * ((p+1 : ℕ) : ℝ) ≤ 2 * d := by
      exact_mod_cast (show 3*(p+1) ≤ 2*d by omega)
    field_simp
    linarith only [h3]
  rw [← mul_sum] at hm
  rw [loss, mass_difference, price]
  linarith only [hm, mass_nonneg (initial b n y \ A)]

theorem lost_point (ha : prefixOK b n y A) (hr : 1 ≤ r)
    (hh : r ∈ initial b n y \ A) (hmin : ∀ e ∈ initial b n y \ A, r ≤ e) :
    loss b n y A ≤ price r y - 1 / (r : ℝ) := by
  rw [loss,mass_difference]
  exact sub_le_sub (priced ha hr hmin) (mass_point hh)

/-- Decreasing reciprocal differences over the primes telescope when
filled in with the nonnegative differences at the other integers. -/
theorem shift_reserve (hy : 2 ≤ y) :
    (∑ p ∈ y.primesBelow, 1 / ((p+1 : ℕ) : ℝ)) -
      (∑ p ∈ y.primesBelow, 1 / ((p+2 : ℕ) : ℝ)) ≤
        1/3 - 1/((y+1 : ℕ) : ℝ) := by
  induction y, hy using Nat.le_induction with
  | base =>
    rw [show Nat.primesBelow 2 = ∅ by decide]
    norm_num
  | succ k _ ih =>
    rw [Nat.primesBelow_succ]
    split
    · rw [sum_insert (Nat.notMem_primesBelow k),sum_insert (Nat.notMem_primesBelow k)]
      change _ ≤ 1/3 - 1/((k+2 : ℕ) : ℝ)
      linarith only [ih]
    · apply ih.trans
      apply sub_le_sub_left
      exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (by omega))

theorem price_difference (hy : 2 < y) : price 1 y - price 2 y ≤ 1/3 := by
  cases y with
  | zero => omega
  | succ k =>
    have h := shift_reserve (show 2 ≤ k by omega)
    rw [price, price, Nat.add_sub_cancel, show k.succ + 1 - 2 = k by omega,
      Nat.primesBelow_succ]
    split
    · rw [sum_insert (Nat.notMem_primesBelow k)]
      linarith only [h]
    · exact h.trans (sub_le_self _ (by positivity))

theorem drop_one (ha : prefixOK b n y A) (hn : 1 < n) (hy : 1 ≤ y)
    (h : 1 ∉ A) : loss b n y A ≤ price 1 y - 1 := by
  have h0 : ∀ e ∈ initial b n y \ A, 1 ≤ e :=
    fun e he => ((initial_ok b n y).1.1 e (mem_sdiff.mp he).1).1
  simpa using lost_point ha (r := 1) (by decide)
    (mem_sdiff.mpr ⟨first_initial b hn hy,h⟩) h0

theorem drop_two (ha : prefixOK false n y A) (hn : 2 < n) (hy : 2 ≤ y)
    (hone : 1 ∈ A) (htwo : 2 ∉ A) : loss false n y A ≤ price 2 y - 1/2 := by
  have h0 : ∀ e ∈ initial false n y \ A, 2 ≤ e := by
    intro e he
    have hp := ((initial_ok false n y).1.1 e (mem_sdiff.mp he).1).1
    have hne : e ≠ 1 := fun heq => (mem_sdiff.mp he).2 (heq.symm ▸ hone)
    omega
  simpa using lost_point ha (r := 2) (by decide)
    (mem_sdiff.mpr ⟨second_initial hn hy,htwo⟩) h0

theorem seeded_bound (ha : prefixOK true n y A) (hn : 1 < n) (hy : 1 ≤ y)
    (hp : 3 ≤ price 1 y) : loss true n y A ≤ price 1 y - 1 := by
  by_cases h : 1 ∈ A
  · have hl : locked true n y A := by
      by_cases he : 2 ∣ n
      · exact .inl ⟨rfl,he⟩
      exact .inr ⟨1,mem_inter.mpr ⟨first_initial true hn hy,h⟩,by omega⟩
    linarith only [locked_cost ha hl,hp]
  exact drop_one ha hn hy h

theorem unseeded_odd (ha : prefixOK false n y A) (hn : 1 < n) (hy : 1 ≤ y)
    (hp : 3 ≤ price 1 y) (ho : ¬ 2 ∣ n) :
    loss false n y A ≤ price 1 y - 1 := by
  by_cases h : 1 ∈ A
  · have hl : locked false n y A :=
      .inr ⟨1,mem_inter.mpr ⟨first_initial false hn hy,h⟩,by omega⟩
    linarith only [locked_cost ha hl,hp]
  exact drop_one ha hn hy h

theorem unseeded_bound (ha : prefixOK false n y A) (hn : 2 < n) (hy : 2 < y)
    (hp : 3 ≤ price 1 y) : loss false n y A ≤ price 2 y - 1/2 := by
  have hd := price_difference hy
  by_cases ho : 2 ∣ n
  · by_cases h : 1 ∈ A
    · by_cases h2 : 2 ∈ A
      · have hl : locked false n y A :=
          .inr ⟨2,mem_inter.mpr ⟨second_initial hn hy.le,h2⟩,by omega⟩
        linarith only [locked_cost ha hl,hp,hd]
      exact drop_two ha hn hy.le h h2
    linarith only [drop_one ha (by omega) (by omega) h, hd]
  linarith only [unseeded_odd ha (by omega) (by omega) hp ho, hd]

end Erdos460.Exchange
