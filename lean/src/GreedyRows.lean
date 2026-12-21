import GreedyWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset
open scoped Classical

namespace Erdos460

private theorem prefix_coprime (b : Bool) (n t : ℕ) :
    ∀ d ∈ greedyPrefix b n t, 0 < d →
      ∀ e ∈ greedyPrefix b n t, 0 < e → d ≠ e → Nat.Coprime (n - d) (n - e) := by
  have hzero : ∀ x ∈ greedyPrefix b n 0, 0 < x → False := by
    cases b <;> simp [greedyPrefix]
  induction t with
  | zero =>
    intro d hd hdpos
    exact (hzero d hd hdpos).elim
  | succ t ih =>
    simp only [greedyPrefix]
    split
    · rename_i hstep
      have hnew : ∀ x ∈ greedyPrefix b n t, 0 < x →
          Nat.Coprime (n - (t + 1)) (n - x) := by
        intro x hx hxpos
        rcases hstep with hone | htest
        · -- The unconditional first step has no positive predecessor.
          have ht : t = 0 := Nat.succ.inj hone
          subst t
          exact (hzero x hx hxpos).elim
        · exact htest x hx
      intro d hd hdpos e he hepos hne
      rcases mem_insert.mp hd with rfl | hd
      · exact hnew e ((mem_insert.mp he).resolve_left hne.symm) hepos
      rcases mem_insert.mp he with rfl | he
      · exact (hnew d hd hdpos).symm
      · exact ih d hd hdpos e he hepos hne
    · exact ih

private theorem row_data {b : Bool} {n p d : ℕ} (hd : d ∈ row b n p) :
    d ∈ greedyPrefix b n (n - 1) ∧ 0 < d ∧ d < n ∧ p.Prime ∧ p ≤ d ∧
      n - d ≠ 1 ∧ (n - d).minFac = p := by
  simp only [row, selected, mem_filter] at hd
  obtain ⟨⟨⟨hpre, hpos, hlt⟩, q, hq, hle, hdvd⟩, hmin⟩ := hd
  have hne : n - d ≠ 1 := by
    intro h
    rw [h] at hdvd
    exact hq.not_dvd_one hdvd
  subst p
  exact ⟨hpre, hpos, hlt, Nat.minFac_prime hne,
    (Nat.minFac_le_of_dvd hq.two_le hdvd).trans hle, hne, rfl⟩

theorem row_unique {b : Bool} {n p : ℕ} : (row b n p).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro d hd e he
  obtain ⟨hdpre, hdpos, _, hp, _, _, hdm⟩ := row_data hd
  obtain ⟨hepre, hepos, _, _, _, _, hem⟩ := row_data he
  by_contra hne
  have hc := prefix_coprime b n (n - 1) d hdpre hdpos e hepre hepos hne
  have hpd : p ∣ n - d := by rw [← hdm]; exact Nat.minFac_dvd _
  have hpe : p ∣ n - e := by rw [← hem]; exact Nat.minFac_dvd _
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpd hpe hc

theorem row_spec {b : Bool} {n p d : ℕ} (hd : d ∈ row b n p) :
    d < n ∧ p.Prime ∧ p ≤ d ∧ n - d ≠ 1 ∧ (n - d).minFac = p :=
  (row_data hd).2.2

theorem properSum_eq (b : Bool) {n N : ℕ} (hn : n ≤ N) :
    properSum b n = ∑ p ∈ Finset.range (N + 1), gain b n p := by
  unfold properSum gain row
  refine (Finset.sum_fiberwise_of_maps_to
    (g := fun d : ℕ => (n - d).minFac) ?_ (fun d => 1 / (d : ℝ))).symm
  intro d hd
  have hdr : d ∈ row b n (n - d).minFac := by
    unfold row
    exact mem_filter.mpr ⟨hd, rfl⟩
  obtain ⟨hlt, _, hle, _⟩ := row_spec hdr
  exact mem_range.mpr (Nat.lt_succ_of_le (hle.trans (hlt.le.trans hn)))

end Erdos460
