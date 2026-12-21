import GreedyScan

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset Filter

namespace Erdos460

theorem first_selected (b : Bool) {n : ℕ} (hn : 1 < n) : 1 ∈ selected b n := by
  apply rough_selected (by decide) hn
  rintro ⟨p, hp, hp1, _⟩
  have := hp.two_le
  omega

/-- Shifting a zero-seeded scan by one makes its seed the first
positive distance in the scan that omits zero. -/
theorem prefix_neighbor {n t : ℕ} (ht : t < n) :
    greedyPrefix false (n+1) (t+1) = (greedyPrefix true n t).image Nat.succ := by
  induction t with
  | zero => simp [greedyPrefix]
  | succ t ih =>
    have htest : t + 1 = 1 →
        ∀ b ∈ greedyPrefix true n t, Nat.Coprime (n - (t+1)) (n-b) := by
      intro h
      have hsel : t + 1 ∈ selected true n := by
        rw [h]
        exact first_selected true (by omega)
      exact (scan_iff (Nat.succ_pos t) ht).mp hsel
    conv_lhs => rw [greedyPrefix]
    conv_rhs => rw [greedyPrefix]
    simp only [ih (by omega), forall_mem_image, Nat.succ_sub_succ_eq_sub,
      show t + 1 + 1 ≠ 1 by omega, false_or, or_iff_right_of_imp htest]
    split
    · rw [image_insert]
    · rfl

theorem selected_neighbor {n : ℕ} (hn : 0 < n) :
    selected false (n+1) = insert 1 ((selected true n).image Nat.succ) := by
  have hp : greedyPrefix false (n+1) (n+1-1) =
      (greedyPrefix true n (n-1)).image Nat.succ := by
    rw [show n+1-1 = n-1+1 by omega]
    exact prefix_neighbor (by omega)
  ext d
  unfold selected
  rw [mem_filter, hp, mem_image, mem_insert, mem_image]
  constructor
  · rintro ⟨⟨e,he,rfl⟩, -, hlt⟩
    by_cases hz : e = 0
    · exact Or.inl (by omega)
    · exact Or.inr ⟨e, mem_filter.mpr ⟨he, by omega⟩, rfl⟩
  · rintro (rfl | ⟨e,he,rfl⟩)
    · exact ⟨⟨0,zero_in _ _,rfl⟩,by omega⟩
    · obtain ⟨hm, _, hlt⟩ := mem_filter.mp he
      exact ⟨⟨e, hm, rfl⟩, by omega⟩

noncomputable def neighborLoss (d : ℕ) : ℝ := 1 / (d:ℝ) - 1 / (d+1:ℝ)

theorem total_neighbor {n : ℕ} (hn : 0 < n) :
    totalSum false (n+1) - totalSum true n =
      1 - ∑ d ∈ selected true n, neighborLoss d := by
  have hnot : 1 ∉ (selected true n).image Nat.succ := by
    intro he
    obtain ⟨d,hd,hd1⟩ := mem_image.mp he
    have hpos := (mem_filter.mp hd).2.1
    omega
  unfold totalSum neighborLoss
  rw [selected_neighbor hn, sum_insert hnot, sum_image (Nat.succ_injective.injOn),
    sum_sub_distrib]
  simp only [Nat.cast_succ]
  ring

private theorem neighbor_nonneg {d : ℕ} (hd : 0 < d) : 0 ≤ neighborLoss d := by
  have hd' : 0 < (d:ℝ) := by positivity
  exact sub_nonneg.mpr (one_div_le_one_div_of_le hd' (by linarith))

private theorem interval_loss (n : ℕ) :
    ∑ d ∈ Ico 1 (n+1), neighborLoss d = 1 - 1/(n+1:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ico_succ_top (by omega), ih, neighborLoss, Nat.cast_succ]
    ring

theorem neighbor_bounds {n : ℕ} (hn : 1 < n) :
    0 ≤ totalSum false (n+1) - totalSum true n ∧
      totalSum false (n+1) - totalSum true n ≤ 1/2 := by
  rw [total_neighbor (by omega)]
  have sub : selected true n ⊆ Ico 1 (n+1) := by
    intro d hd
    obtain ⟨_, _, _⟩ := mem_filter.mp hd
    exact mem_Ico.mpr (by omega)
  have hu := sum_le_sum_of_subset_of_nonneg (f := neighborLoss) sub
    (fun d hd _ => neighbor_nonneg (mem_Ico.mp hd).1)
  rw [interval_loss] at hu
  have hl := single_le_sum (f := neighborLoss)
    (fun d hd => neighbor_nonneg (mem_filter.mp hd).2.1) (first_selected true hn)
  rw [show neighborLoss 1 = 1/2 by norm_num [neighborLoss]] at hl
  constructor
  · linarith only [hu, show 0 ≤ 1/(n+1:ℝ) by positivity]
  · linarith only [hl]

theorem total_divergence_iff :
    Tendsto (totalSum true) atTop atTop ↔ Tendsto (totalSum false) atTop atTop := by
  constructor
  · intro h
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.1 (tendsto_atTop.1 h b)
    refine eventually_atTop.2 ⟨N+3, ?_⟩
    intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact (hN m (by omega)).trans (sub_nonneg.mp (neighbor_bounds (n := m) (by omega)).1)
  · intro h
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.1 (tendsto_atTop.1 h (b+1/2))
    refine eventually_atTop.2 ⟨N+2, ?_⟩
    intro n hn
    linarith only [hN (n+1) (by omega), (neighbor_bounds (n := n) (by omega)).2]

end Erdos460
