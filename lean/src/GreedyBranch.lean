import GreedyScan

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset
open scoped Classical

namespace Erdos460.Forest

/-- Primes missing from the prime support of the seed. -/
def missing (n U : ℕ) : Finset ℕ :=
  (range (U+1)).filter fun p => p.Prime ∧ ¬ p ∣ n

def children (n U p : ℕ) : Finset ℕ :=
  (missing n U).filter fun q =>
    p ∣ n-q ∧ ∃ e ∈ selected true n, e < q ∧ p ∣ n-e

theorem missing_iff {p n U : ℕ} :
    p ∈ missing n U ↔ p ≤ U ∧ p.Prime ∧ ¬ p ∣ n := by
  simp [missing]

theorem selected_avoids {e n p : ℕ} (he : e ∈ selected true n)
    (hp : p.Prime) (hn : p ∣ n) : ¬ p ∣ e := by
  have h := (mem_filter.mp he).2
  have hc := (scan_iff h.1 h.2).mp he 0 (zero_in _ _)
  intro hpe
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.dvd_sub hn hpe) hn
    (by simpa using hc)

private theorem selected_prefix {n d t : ℕ} (hd : d ∈ selected true n) (ht : d ≤ t) :
    d ∈ greedyPrefix true n t := by
  have h := (mem_filter.mp hd).2
  have hd' : d ∈ greedyPrefix true n d := by
    have htest := (scan_iff h.1 h.2).mp hd
    cases d with
    | zero => exact zero_in _ _
    | succ d =>
      simp only [Nat.succ_sub_one] at htest
      rw [greedyPrefix]
      split
      · exact mem_insert_self _ _
      · rename_i hfalse
        exact (hfalse (Or.inr htest)).elim
  exact prefix_mono true n ht hd'

theorem owner_unique {e f n p : ℕ} (hp : p.Prime)
    (he : e ∈ selected true n) (hf : f ∈ selected true n)
    (hpe : p ∣ n-e) (hpf : p ∣ n-f) : e = f := by
  have ordered : ∀ {a b}, a ∈ selected true n → b ∈ selected true n →
      p ∣ n-a → p ∣ n-b → a < b → False := by
    intro a b ha hb hpa hpb hab
    have h := (mem_filter.mp hb).2
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpb hpa
      ((scan_iff h.1 h.2).mp hb a (selected_prefix ha (by omega)))
  exact le_antisymm (le_of_not_gt (ordered hf he hpf hpe))
    (le_of_not_gt (ordered he hf hpe hpf))

/-- A rejected missing prime has a strictly smaller missing prime as parent.
The distance witnessing rejection can be composite. -/
theorem missing_parent {n U q : ℕ} (hn : U < n) (hq : q ∈ missing n U)
    (hskip : q ∉ selected true n) :
    ∃ p ∈ missing n U, p < q ∧ q ∈ children n U p := by
  obtain ⟨hqu, hprime, hnq⟩ := missing_iff.mp hq
  have hqn := hqu.trans_lt hn
  rw [scan_iff hprime.pos hqn] at hskip
  push Not at hskip
  obtain ⟨e, he, hbad⟩ := hskip
  obtain ⟨p, hp, hpq, hpe⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have heq := mem_prefix_le he
  have hdiff := Nat.dvd_sub hpe hpq
  have hpositive : 0 < e := by
    by_contra! h
    have he0 : e = 0 := by omega
    rw [he0, Nat.sub_zero] at hdiff hpe
    rw [show n - (n-q) = q by omega] at hdiff
    have := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hdiff
    exact hnq (this ▸ hpe)
  have hsel : e ∈ selected true n := mem_filter.mpr
    ⟨prefix_mono true n (by omega : q-1 ≤ n-1) he, hpositive, by omega⟩
  have hpn : ¬p ∣ n := by
    intro h
    exact selected_avoids hsel hp h
      (by simpa [Nat.sub_sub_self (by omega : e ≤ n)] using Nat.dvd_sub h hpe)
  have hpq' := Nat.le_of_dvd (show 0 < n-e-(n-q) by omega) hdiff
  exact ⟨p, missing_iff.mpr ⟨by omega, hp, hpn⟩, by omega,
    mem_filter.mpr ⟨hq, hpq, e, hsel, by omega, hpe⟩⟩

/-- The least missing prime is always charged to the actual positive scan. -/
theorem least_selected {n U : ℕ} (hn : U < n) (h : (missing n U).Nonempty) :
    (missing n U).min' h ∈ selected true n := by
  by_contra hskip
  obtain ⟨p, hp, hlt, _⟩ := missing_parent hn (min'_mem _ h) hskip
  exact (min'_le _ _ hp).not_gt hlt

end Erdos460.Forest
