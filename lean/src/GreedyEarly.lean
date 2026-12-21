import GreedyScan
import GreedyRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset
open scoped Classical

namespace Erdos460

private theorem aligned_dvd {A n q d : ℕ} (hn : A.factorial ∣ n + 1)
    (hq : 0 < q) (hqa : q ≤ A) (hd : d < n) :
    q ∣ n - d ↔ q ∣ d + 1 := by
  have hqn : q ∣ n + 1 := (Nat.dvd_factorial hq hqa).trans hn
  constructor
  · intro h
    rw [show d + 1 = n + 1 - (n - d) by omega]
    exact Nat.dvd_sub hqn h
  · intro h
    rw [show n - d = n + 1 - (d + 1) by omega]
    exact Nat.dvd_sub hqn h

-- A prime successor makes the distance rough, so it enters at its own step.
private theorem prime_step (b : Bool) {A n d : ℕ} (hn : A.factorial ∣ n + 1)
    (hp : (d + 1).Prime) (ha : d + 1 ≤ A) (hlt : d < n) :
    d ∈ greedyPrefix b n d := by
  have hd : 0 < d := by
    have := hp.two_le
    omega
  have hr : Rough n d := by
    rintro ⟨q, hq, hle, hdvd⟩
    have hqp := (aligned_dvd hn hq.pos (by omega) hlt).mp hdvd
    have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    omega
  have hsel : d ∈ selected b n := rough_selected hd hlt hr
  have htest := (scan_iff hd hlt).mp hsel
  cases d with
  | zero => omega
  | succ k =>
    rw [show k.succ - 1 = k by omega] at htest
    simp only [greedyPrefix]
    split
    · exact mem_insert_self _ _
    · rename_i hreject
      exact (hreject (Or.inr htest)).elim

theorem early_zero (b : Bool) {A n : ℕ} (hn : A.factorial ∣ n + 1) :
    (∑ p ∈ Finset.range (A + 1), gain b n p) = 0 := by
  apply sum_eq_zero
  intro p hp
  have hpa : p ≤ A := Nat.lt_succ_iff.mp (mem_range.mp hp)
  unfold gain
  apply sum_eq_zero
  intro d hd
  exfalso
  obtain ⟨hlt, hprime, hpd, _, hmin⟩ := row_spec hd
  have htwo := hprime.two_le
  have heq : p - 1 + 1 = p := by omega
  have he : p - 1 < n := by omega
  have hpre : p - 1 ∈ greedyPrefix b n (p - 1) := by
    refine prime_step b hn ?_ (heq.le.trans hpa) he
    rwa [heq]
  have hsel : d ∈ selected b n := by
    unfold row at hd
    exact (mem_filter.mp (mem_filter.mp hd).1).1
  have hc := (scan_iff (by omega) hlt).mp hsel (p - 1)
    (prefix_mono b n (by omega : p - 1 ≤ d - 1) hpre)
  have hleft : p ∣ n - d := by
    rw [← hmin]
    exact Nat.minFac_dvd _
  have hright : p ∣ n - (p - 1) :=
    (aligned_dvd hn hprime.pos hpa he).mpr (dvd_of_eq heq.symm)
  exact Nat.not_coprime_of_dvd_of_dvd hprime.one_lt hleft hright hc

theorem aligned_permitted {b : Bool} {A T n p d : ℕ} (ht : 1 ≤ T) (htA : T ≤ A)
    (hn : A.factorial ∣ n + 1) (hap : A < p) (hd : d ∈ row b n p) :
    Nat.Coprime T (d + 1) := by
  obtain ⟨hlt, _, _, _, hmin⟩ := row_spec hd
  apply Nat.coprime_of_dvd
  intro q hq hqt hqd
  have hqa := (Nat.le_of_dvd ht hqt).trans htA
  have hdiv := (aligned_dvd hn hq.pos hqa hlt).mpr hqd
  have hle := Nat.minFac_le_of_dvd hq.two_le hdiv
  omega

end Erdos460
