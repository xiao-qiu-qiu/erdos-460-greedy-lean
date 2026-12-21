import GreedyOwner
import GreedyPeaks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset
open scoped Classical

noncomputable section
namespace Erdos460.Exchange

variable {b : Bool} {n y i e p q : ℕ} {A P : Finset ℕ}

def feasible (b : Bool) (n : ℕ) (A : Finset ℕ) : Prop :=
  (∀ d ∈ A, 0 < d ∧ d < n) ∧
  (∀ d ∈ A, b = true → (n-d).Coprime n) ∧
  (∀ d ∈ A, ∀ e ∈ A, d ≠ e → (n-d).Coprime (n-e))

def mass (A : Finset ℕ) : ℝ := ∑ d ∈ A, 1 / (d : ℝ)

def allowed (b : Bool) (n : ℕ) :=
  (range n).powerset.filter (feasible b n)

theorem empty_allowed (b : Bool) (n : ℕ) : (allowed b n).Nonempty := by
  exact ⟨∅,by simp [allowed,feasible]⟩

def optimum (b : Bool) (n : ℕ) : ℝ :=
  (allowed b n).sup' (empty_allowed b n) mass

theorem feasible_le (ha : feasible b n A) : mass A ≤ optimum b n := by
  have hsub : A ⊆ range n := fun d hd => mem_range.mpr (ha.1 d hd).2
  exact le_sup' mass (mem_filter.mpr ⟨mem_powerset.mpr hsub,ha⟩)

theorem unique (hq : q.Prime) (hp : p ∈ selected b n) (he : e ∈ selected b n)
    (hqp : q ∣ n-p) (hqe : q ∣ n-e) : p = e := by
  obtain ⟨hp0,hpn⟩ := (mem_filter.mp hp).2
  obtain ⟨he0,hen⟩ := (mem_filter.mp he).2
  cases b
  · cases n with
    | zero => omega
    | succ m =>
      have hp' : SquareClock.Picked m (m+1-p) := by
        rw [SquareClock.shift_scan (by omega) (by omega),Nat.sub_sub_self hpn.le]
        exact hp
      have he' : SquareClock.Picked m (m+1-e) := by
        rw [SquareClock.shift_scan (by omega) (by omega),Nat.sub_sub_self hen.le]
        exact he
      have := SquareClock.unique_owner hq hp' he' hqp hqe
      omega
  exact Forest.owner_unique hq hp he hqp hqe

theorem selected_feasible (b : Bool) (n : ℕ) : feasible b n (selected b n) := by
  refine ⟨fun _ he => (mem_filter.mp he).2,?_,?_⟩
  · rintro d hd rfl
    obtain ⟨h0,hlt⟩ := (mem_filter.mp hd).2
    simpa using (scan_iff h0 hlt).mp hd 0 (zero_in _ _)
  intro d hd e he hne
  exact Nat.coprime_of_dvd (fun q hq h1 h2 => hne (unique hq hd he h1 h2))

/-- A cylinder fixes n to 1 modulo every prime through y. -/
def aligned (n y : ℕ) : Prop :=
  y+1 < n ∧ ∀ q : ℕ, q.Prime → q ≤ y → q ∣ n-1

def replacements (P : Finset ℕ) := P.image Nat.succ

theorem line (h : aligned n y) (hp : p < y) (hq : q.Prime) (hy : q ≤ y) :
    q ∣ n-(p+1) ↔ q ∣ p := by
  have hn := h.1
  have hd := h.2 q hq hy
  constructor
  · intro he
    have := Nat.dvd_sub hd he
    rwa [show n-1-(n-(p+1)) = p by omega] at this
  intro hd'
  rw [show n-(p+1) = n-1-p by omega]
  exact Nat.dvd_sub hd hd'

theorem label_dvd (h : aligned n y) (hp : p ∈ y.primesBelow) : p ∣ n-(p+1) := by
  obtain ⟨hp,hprime⟩ := Nat.mem_primesBelow.mp hp
  exact (line h hp hprime hp.le).mpr dvd_rfl

theorem no_old (h : aligned n y) (hp : p ∈ y.primesBelow) :
    p+1 ∉ selected b n := by
  intro he
  obtain ⟨hy,hprime⟩ := Nat.mem_primesBelow.mp hp
  have h1 := first_selected b (show 1 < n from by have := h.1; omega)
  have := unique hprime he h1 (label_dvd h hp) (h.2 p hprime hy.le)
  have := hprime.two_le
  omega

theorem seed_ok (h : aligned n y) (hp : p < y) : (n-(p+1)).Coprime n := by
  have hn := h.1
  apply Nat.coprime_of_dvd
  intro q hq h1 h2
  have hd : q ∣ p+1 := by
    rw [← Nat.sub_sub_self (show p+1 ≤ n by omega)]
    exact Nat.dvd_sub h2 h1
  have hy := Nat.le_of_dvd (Nat.succ_pos p) hd
  have ht := h.2 q hq (by omega)
  apply hq.not_dvd_one
  have := Nat.dvd_sub h2 ht
  rwa [show n-(n-1) = 1 by omega] at this

theorem small_common (h : aligned n y) (hp : p ∈ y.primesBelow)
    (hprime : q.Prime) (hqp : q ∣ n-(p+1)) (hy : q ≤ y) : q = p := by
  obtain ⟨hp,pp⟩ := Nat.mem_primesBelow.mp hp
  exact (Nat.prime_dvd_prime_iff_eq hprime pp).mp ((line h hp hprime hy).mp hqp)

theorem distance_bound {d : ℕ} (he : e < n)
    (hde : d < e) (hq : q ∣ n-d) (hr : q ∣ n-e) : q ≤ e-d := by
  apply Nat.le_of_dvd (by omega)
  rw [show e-d = n-d-(n-e) by omega]
  exact Nat.dvd_sub hq hr

theorem compatible (h : aligned n y) (hp : p ∈ y.primesBelow)
    (he : e ∈ y.primesBelow) (hne : p ≠ e) : (n-(p+1)).Coprime (n-(e+1)) := by
  have hn := h.1
  have hp' := (Nat.mem_primesBelow.mp hp).1
  have he' := (Nat.mem_primesBelow.mp he).1
  apply Nat.coprime_of_dvd
  intro q hq h1 h2
  have hy : q ≤ y := by
    rcases lt_or_gt_of_ne hne with hl|hl
    · have := distance_bound (by omega) (by omega) h1 h2
      omega
    have := distance_bound (by omega) (by omega) h2 h1
    omega
  exact hne ((small_common h hp hq h1 hy).symm.trans (small_common h he hq h2 hy))

end Erdos460.Exchange
