import GreedyExchange

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset
open scoped Classical

noncomputable section
namespace Erdos460.Exchange

variable {b : Bool} {n y i e p q : ℕ} {A P : Finset ℕ}

variable {N : ℕ}

def erased (b : Bool) (n y : ℕ) :=
  ((selected b n).erase 1).filter fun e =>
    ∃ p ∈ y.primesBelow, ¬(n-(p+1)).Coprime (n-e)

def kept (b : Bool) (n y : ℕ) := (selected b n).erase 1 \ erased b n y

def fee (n p q : ℕ) : ℝ := if q ∣ n-(p+1) then 1 / (q : ℝ) else 0

/-- This charge is independent of the greedy convention. -/
def bill (n y N : ℕ) : ℝ :=
  ∑ p ∈ y.primesBelow, ∑ q ∈ (Ioc y N).filter Nat.Prime, fee n p q

theorem survivor {e : ℕ} (he : e ∈ kept b n y) : e ∈ selected b n :=
  mem_of_mem_erase (mem_sdiff.mp he).1

theorem mixed {e : ℕ} (he : e ∈ kept b n y) (hp : p ∈ y.primesBelow) :
    (n-(p+1)).Coprime (n-e) := by
  obtain ⟨hin,hout⟩ := mem_sdiff.mp he
  exact of_not_not fun hn => hout (mem_filter.mpr ⟨hin,p,hp,hn⟩)

theorem disjoint_kept (b : Bool) (h : aligned n y) :
    Disjoint (replacements y.primesBelow) (kept b n y) := by
  rw [disjoint_left]
  intro d hd he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
  exact no_old h hp (survivor he)

theorem feasible_exchange (b : Bool) (h : aligned n y) :
    feasible b n (replacements y.primesBelow ∪ kept b n y) := by
  have hn := h.1
  have ht := selected_feasible b n
  refine ⟨?_,?_,?_⟩
  · intro d hd
    rcases mem_union.mp hd with hd|hd
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
      have := (Nat.mem_primesBelow.mp hp).1
      omega
    exact ht.1 _ (survivor hd)
  · intro d hd hb
    rcases mem_union.mp hd with hd|hd
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
      exact seed_ok h (Nat.mem_primesBelow.mp hp).1
    exact ht.2.1 _ (survivor hd) hb
  intro d hd e he hne
  rcases mem_union.mp hd with hd|hd
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    rcases mem_union.mp he with he|he
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp he
      exact compatible h hp hq (fun eq => hne (congrArg Nat.succ eq))
    exact mixed he hp
  rcases mem_union.mp he with he|he
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact (mixed hd hp).symm
  exact ht.2.2 _ (survivor hd) _ (survivor he) hne

theorem late_witness (h : aligned n y) (hN : n ≤ N+1) (he : e ∈ erased b n y) :
    ∃ z ∈ y.primesBelow ×ˢ ((Ioc y N).filter Nat.Prime),
      z.2 ∣ n-e ∧ z.2 ∣ n-(z.1+1) ∧ z.2 ≤ e := by
  obtain ⟨he,p,hp,hc⟩ := mem_filter.mp he
  obtain ⟨hne,he⟩ := mem_erase.mp he
  obtain ⟨q,hq,hqp,hqe⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  obtain ⟨he0,hen⟩ := (mem_filter.mp he).2
  have hn := h.1
  have hp' := (Nat.mem_primesBelow.mp hp).1
  have hqy : y < q := by
    by_contra! hy
    have h1 := first_selected b (show 1 < n by omega)
    exact hne (unique hq he h1 hqe (h.2 _ hq hy))
  have hpe : p+1 < e := by
    rcases lt_trichotomy (p+1) e with hl|hl|hl
    · exact hl
    · exact (no_old h hp (hl.symm ▸ he)).elim
    have := distance_bound (by omega) hl hqe hqp
    omega
  have hqN := Nat.le_of_dvd (show 0 < n-e by omega) hqe
  exact ⟨(p,q),mem_product.mpr ⟨hp,mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨hqy,by change q ≤ N; omega⟩,hq⟩⟩,hqe,hqp,
      (distance_bound hen hpe hqp hqe).trans (Nat.sub_le _ _)⟩

theorem erased_le (b : Bool) (h : aligned n y) (hN : n ≤ N+1) :
    mass (erased b n y) ≤ bill n y N := by
  let P := y.primesBelow ×ˢ ((Ioc y N).filter Nat.Prime)
  have hex := fun (e : ℕ) (he : e ∈ erased b n y) => late_witness h hN he
  choose! z hz hz' using hex
  have hinj : Set.InjOn z (erased b n y) := by
    intro d hd e he heq
    have hq := (mem_filter.mp (mem_product.mp (hz d hd)).2).2
    exact unique hq (mem_of_mem_erase (mem_filter.mp hd).1)
      (mem_of_mem_erase (mem_filter.mp he).1) (hz' d hd).1 (heq.symm ▸ (hz' e he).1)
  have hsub : (erased b n y).image z ⊆ P := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
    exact hz d hd
  calc
    _ ≤ ∑ u ∈ P, fee n u.1 u.2 := by
      refine Finset.sum_le_sum_of_injOn z hinj hsub ?_ ?_
      · intro d hd
        have hp := (mem_filter.mp (mem_product.mp (hz d hd)).2).2
        obtain ⟨_,hdiv,hle⟩ := hz' d hd
        rw [fee,ite_eq_left hdiv]
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hle)
      intro u _ _
      unfold fee
      split <;> positivity
    _ = _ := by unfold P; rw [sum_product]; rfl

theorem exchange_lower (b : Bool) (h : aligned n y) (hN : n ≤ N+1) :
    mass (replacements y.primesBelow) - 1 - bill n y N ≤ optimum b n - totalSum b n := by
  have h1 := first_selected b (show 1 < n by have := h.1; omega)
  have he : totalSum b n = mass (kept b n y) + mass (erased b n y) + 1 := by
    have hsub : erased b n y ⊆ (selected b n).erase 1 := filter_subset _ _
    rw [totalSum,← sum_erase_add _ _ h1,kept,mass,mass,sum_sdiff hsub]
    norm_num
  have hu := feasible_le (feasible_exchange b h)
  rw [mass,sum_union (disjoint_kept b h)] at hu
  have hc := erased_le b h hN
  rw [he]
  unfold mass at *
  linarith only [hu,hc]

end Erdos460.Exchange
