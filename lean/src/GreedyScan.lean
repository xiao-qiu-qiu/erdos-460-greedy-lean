import GreedyDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset

namespace Erdos460

private theorem mem_step {b : Bool} {n t d : ℕ} :
    d ∈ greedyPrefix b n (t + 1) ↔
      d ∈ greedyPrefix b n t ∨
        (d = t + 1 ∧ (t + 1 = 1 ∨
          ∀ e ∈ greedyPrefix b n t, Nat.Coprime (n - (t + 1)) (n - e))) := by
  simp only [greedyPrefix]
  split
  · rw [mem_insert]
    tauto
  · tauto

theorem mem_prefix_le {b : Bool} {n t d : ℕ} (h : d ∈ greedyPrefix b n t) : d ≤ t := by
  induction t with
  | zero =>
    cases b <;> simp [greedyPrefix] at h
    exact h.le
  | succ t ih =>
    rcases mem_step.mp h with hold | ⟨rfl, _⟩
    · exact (ih hold).trans (Nat.le_succ t)
    · exact le_rfl

theorem prefix_mono (b : Bool) (n : ℕ) {s t : ℕ} (h : s ≤ t) :
    greedyPrefix b n s ⊆ greedyPrefix b n t := by
  induction t, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ _ _ ih =>
    intro d hd
    exact mem_step.mpr (Or.inl (ih hd))

theorem zero_in (n t : ℕ) : 0 ∈ greedyPrefix true n t := by
  have hzero : 0 ∈ greedyPrefix true n 0 := by simp [greedyPrefix]
  exact prefix_mono true n (Nat.zero_le t) hzero

-- Only the step at d can add d. All later steps preserve its membership.
private theorem mem_after_scan {b : Bool} {n d t : ℕ} (hd : 0 < d) (ht : d ≤ t) :
    d ∈ greedyPrefix b n t ↔
      d = 1 ∨ ∀ e ∈ greedyPrefix b n (d - 1), Nat.Coprime (n - d) (n - e) := by
  induction t, ht using Nat.le_induction with
  | base =>
    cases d with
    | zero => omega
    | succ k =>
      have hnot : k + 1 ∉ greedyPrefix b n k := by
        intro h
        have := mem_prefix_le h
        omega
      rw [mem_step]
      simp [hnot]
  | succ t ht ih =>
    have hne : d ≠ t + 1 := by omega
    rw [mem_step]
    simp only [hne, false_and, or_false]
    exact ih

private theorem rough_test {b : Bool} {n d : ℕ} (hd : 0 < d) (hlt : d < n)
    (hr : Rough n d) :
    ∀ e ∈ greedyPrefix b n (d - 1), Nat.Coprime (n - d) (n - e) := by
  intro e he
  have he' := mem_prefix_le he
  apply Nat.coprime_of_dvd
  intro p hp hpd hpe
  have hdiff : p ∣ d - e := by
    rw [show d - e = n - e - (n - d) by omega]
    exact Nat.dvd_sub hpe hpd
  have hle := Nat.le_of_dvd (show 0 < d - e by omega) hdiff
  exact hr ⟨p, hp, hle.trans (Nat.sub_le d e), hpd⟩

theorem scan_iff {b : Bool} {n d : ℕ} (hd : 0 < d) (hlt : d < n) :
    d ∈ selected b n ↔
      ∀ e ∈ greedyPrefix b n (d - 1), Nat.Coprime (n - d) (n - e) := by
  have ht : d ≤ n - 1 := by omega
  rw [selected, mem_filter, mem_after_scan hd ht]
  constructor
  · rintro ⟨hone | htest, _⟩
    · apply rough_test hd hlt
      rintro ⟨p, hp, hle, _⟩
      have := hp.two_le
      omega
    · exact htest
  · intro htest
    exact ⟨Or.inr htest, hd, hlt⟩

theorem rough_selected {b : Bool} {n d : ℕ} (hd : 0 < d) (hlt : d < n)
    (hr : Rough n d) : d ∈ selected b n :=
  (scan_iff hd hlt).mpr (rough_test hd hlt hr)

theorem scan_split (b : Bool) (n : ℕ) :
    totalSum b n = properSum b n + roughSum b n := by
  classical
  unfold totalSum properSum roughSum
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : Proper n d <;> simp [Rough,h]

end Erdos460
