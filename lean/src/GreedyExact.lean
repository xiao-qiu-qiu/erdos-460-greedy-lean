import GreedyEven

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset
open scoped Classical

noncomputable section
namespace Erdos460.Exchange

variable {b : Bool} {n y : ℕ} {A : Finset ℕ}

theorem full_first (ha : prefixOK b n y A) (hn : 1 < n) (hy : 1 ≤ y)
    (hb : b = true ∨ ¬2 ∣ n) :
    loss b n y A ≤ 0 ∨ loss b n y A < price 1 y - 1 ∨ 1 ∈ initial b n y \ A := by
  have h1 := first_initial b hn hy
  by_cases h : 1 ∈ A
  · have hl : locked b n y A := by
      by_cases he : 2 ∣ n
      · exact .inl ⟨hb.resolve_right (not_not.mpr he),he⟩
      exact .inr ⟨1, mem_inter.mpr ⟨h1,h⟩, by omega⟩
    exact (locked_sharp ha hl).imp_right Or.inl
  exact .inr (.inr (mem_sdiff.mpr ⟨h1,h⟩))

theorem full_second (ha : prefixOK false n y A) (hn : 2 < n) (hy : 2 < y) :
    loss false n y A ≤ 0 ∨ loss false n y A < price 2 y - 1/2 ∨
      (1 ∈ A ∧ 2 ∈ initial false n y \ A) := by
  have ht : price 1 y - 1 < price 2 y - 1/2 := by linarith only [price_difference hy]
  by_cases h1 : 1 ∈ A
  · have h2 := second_initial hn hy.le
    by_cases h : 2 ∈ A
    · have hl : locked false n y A := by
        by_cases he : 2 ∣ n
        · exact .inr ⟨2,mem_inter.mpr ⟨h2,h⟩,by omega⟩
        exact .inr ⟨1,mem_inter.mpr ⟨first_initial false (by omega) (by omega),h1⟩,by omega⟩
      exact (locked_sharp ha hl).imp_right (fun h => .inl (h.trans ht))
    exact .inr (.inr ⟨h1,mem_sdiff.mpr ⟨h2,h⟩⟩)
  exact .inr (.inl ((drop_one ha (by omega) (by omega) h1).trans_lt ht))

theorem sharp_first (ha : prefixOK b n y A) (hn : 1 < n) (hy : 1 ≤ y)
    (hb : b = true ∨ ¬2 ∣ n) :
    loss b n y A ≤ max 0 (price 1 y - 1) ∧
    (0 < loss b n y A → price 1 y - 1 ≤ loss b n y A →
       ∀ p ∈ y.primesBelow, p ∣ n-1) := by
  rcases full_first ha hn hy hb with hz|hlt|hh
  · exact ⟨hz.trans (le_max_left _ _),fun hp => (hp.not_ge hz).elim⟩
  · exact ⟨hlt.le.trans (le_max_right _ _),fun _ hp => (hlt.not_ge hp).elim⟩
  refine ⟨(drop_one ha hn hy (mem_sdiff.mp hh).2).trans (le_max_right _ _),?_⟩
  intro _ hmax p hp
  by_contra hmiss
  have he : ∀ e ∈ initial b n y \ A, 1 ≤ e :=
    fun e h => ((initial_ok b n y).1.1 e (mem_sdiff.mp h).1).1
  have hx := missing_prime ha (r := 1) (by decide) hh he (p := p) (by simpa using hp) hmiss
  rw [Nat.cast_one,div_one] at hx
  have hc : 0 < charge p 1 := by unfold charge; positivity
  linarith only [hx,hmax,hc]

theorem sharp_second (ha : prefixOK false n y A) (hn : 2 < n) (hy : 2 < y) :
    loss false n y A ≤ max 0 (price 2 y - 1/2) ∧
    (0 < loss false n y A → price 2 y - 1/2 ≤ loss false n y A →
       ∀ p ∈ (y+1-2).primesBelow, p ∣ n-2) := by
  rcases full_second ha hn hy with hz|hlt|⟨h1,hh⟩
  · exact ⟨hz.trans (le_max_left _ _),fun hp => (hp.not_ge hz).elim⟩
  · exact ⟨hlt.le.trans (le_max_right _ _),fun _ hp => (hlt.not_ge hp).elim⟩
  refine ⟨(drop_two ha hn hy.le h1 (mem_sdiff.mp hh).2).trans (le_max_right _ _),?_⟩
  intro _ hmax p hp
  by_contra hmiss
  have he : ∀ e ∈ initial false n y \ A, 2 ≤ e := by
    intro e h
    have := ((initial_ok false n y).1.1 e (mem_sdiff.mp h).1).1
    have hne : e ≠ 1 := fun h0 => (mem_sdiff.mp h).2 (h0.symm ▸ h1)
    omega
  have hx := missing_prime ha (r := 2) (by decide) hh he hp hmiss
  norm_num at hx
  have hc : 0 < charge p 2 := by unfold charge; positivity
  linarith only [hx,hmax,hc]

/-- If y is prime, we can shorten the aligned prefix by one. Otherwise
the endpoint adds no prime. Both the greedy choice and price survive. -/
theorem short_candidate (hy : 4 ≤ y) (hn : y < n)
    (hs : ∀ p ∈ y.primesBelow, p ∣ n-1) :
    ∃ t, 2 ≤ t ∧ t ≤ y ∧ aligned n t ∧ y.primesBelow = t.primesBelow ∧
      ∀ b, initial b n y = initial b n t := by
  have hl : y+1 < n := by
    by_contra! h
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show y-1 ≠ 1 by omega)
    have hle := Nat.le_of_dvd (show 0 < y-1 by omega) hpd
    have hd := Nat.dvd_sub (hs p (Nat.mem_primesBelow.mpr ⟨by omega,hp⟩)) hpd
    exact hp.not_dvd_one (by rwa [show n-1-(y-1) = 1 by omega] at hd)
  by_cases h : y.Prime
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show y ≠ 0 by omega)
    have hk : ¬ k.Prime := by
      intro hp
      have hodd := hp.eq_two_or_odd
      have hodd' := h.eq_two_or_odd
      omega
    have ha : aligned n k := ⟨by omega,fun p hp hv =>
      hs p (Nat.mem_primesBelow.mpr ⟨by omega,hp⟩)⟩
    refine ⟨k,by omega,by omega,ha,by rw [Nat.primesBelow_succ,ite_eq_right hk],?_⟩
    intro b
    ext d
    rw [initial,initial,mem_filter,mem_filter]
    refine ⟨fun hd => ⟨hd.1,?_⟩,fun hd => ⟨hd.1,by omega⟩⟩
    by_contra! ht
    have hd' : d = k+1 := by omega
    subst d
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    have h1 := ha.2 p hp (Nat.le_of_dvd (by omega) hpd)
    have h2 := Nat.dvd_sub h1 hpd
    rw [show n-1-k = n-(k+1) by omega] at h2
    have := unique hp hd.1 (first_selected b (by omega)) h2 h1
    omega
  refine ⟨y,by omega,le_rfl,⟨hl,?_⟩,rfl,fun _ => rfl⟩
  intro p hp hpy
  have hne : p ≠ y := fun heq => h (heq ▸ hp)
  exact hs p (Nat.mem_primesBelow.mpr ⟨by omega,hp⟩)

theorem first_iff (hy : 14 ≤ y) (hn : y < n) (hb : b = true ∨ ¬2 ∣ n) :
    (∃ A, prefixOK b n y A ∧ loss b n y A = price 1 y - 1) ↔
    ∀ p ∈ y.primesBelow, p ∣ n-1 := by
  constructor
  · rintro ⟨A,ha,he⟩
    have hp := lt_of_not_ge (mt thresholds.1.mp hy.not_gt)
    exact (sharp_first ha (by omega) (by omega) hb).2 (by linarith only [he,hp]) he.ge
  intro hs
  obtain ⟨t,ht,hsub,hal,hpr,hi⟩ := short_candidate (by omega) hn hs
  have hc := candidate_ok b hal ht
  refine ⟨candidate t,⟨hc.1,fun d hd => (hc.2 d hd).trans hsub⟩,?_⟩
  have hl : loss b n y (candidate t) = loss b n t (candidate t) := by
    rw [loss, loss, hi b]
  rw [hl,attains_one b hal ht,price,price,Nat.add_sub_cancel,Nat.add_sub_cancel,hpr]

theorem second_iff (hy : 7 ≤ y) (hn : y < n) :
    (∃ A, prefixOK false n y A ∧ loss false n y A = price 2 y - 1/2) ↔
    ∀ p ∈ (y+1-2).primesBelow, p ∣ n-2 := by
  constructor
  · rintro ⟨A,ha,he⟩
    have hp := lt_of_not_ge (mt thresholds.2.mp hy.not_gt)
    exact (sharp_second ha (by omega) (by omega)).2 (by linarith only [he,hp]) he.ge
  intro hs
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show y ≠ 0 by omega)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [show k.succ+1-2 = k by omega,show m.succ-2 = m-1 by omega] at hs
  obtain ⟨t,ht,hsub,hal,hpr,hi⟩ := short_candidate (by omega) (by omega) hs
  have hc := prefix_shift (show 0 < m by omega) (candidate_ok true hal ht)
  refine ⟨shiftOne (candidate t),⟨hc.1,fun d hd => (hc.2 d hd).trans (Nat.succ_le_succ hsub)⟩,?_⟩
  have hl : initial false (m+1) (k+1) = initial false (m+1) (t+1) := by
    rw [initial_shift (by omega : 0 < m),initial_shift (by omega : 0 < m), hi true]
  have hL : loss false (m+1) (k+1) (shiftOne (candidate t)) =
      loss false (m+1) (t+1) (shiftOne (candidate t)) := by rw [loss,loss,hl]
  rw [hL,attains_two hal ht,price,price,show t+1+1-2 = t by omega,
    show k.succ+1-2 = k by omega,hpr]

end Erdos460.Exchange
