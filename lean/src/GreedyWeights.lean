import GreedyDefs

open Finset
open scoped Classical

noncomputable section

namespace Erdos460

def wt (s : ℝ) (m : ℕ) : ℝ := 1 / (m : ℝ)^s

def restMass (s : ℝ) (p : ℕ) : ℝ :=
  ∑' m : ℕ, if m = 1 ∨ p ≤ m.minFac then wt s m else 0

def portion (s : ℝ) (p m : ℕ) : ℝ :=
  if m ≠ 1 ∧ m.minFac = p then wt s m else 0

def layer (s : ℝ) (p : ℕ) : ℝ := ∑' m : ℕ, portion s p m

def row (b : Bool) (n p : ℕ) : Finset ℕ :=
  ((selected b n).filter (Proper n)).filter (fun d => (n-d).minFac = p)

def gain (b : Bool) (n p : ℕ) : ℝ := ∑ d ∈ row b n p, 1 / (d : ℝ)

theorem wt_nonneg (s : ℝ) (m : ℕ) : 0 ≤ wt s m := by
  unfold wt
  positivity

theorem wt_summable {s : ℝ} (hs : 1 < s) : Summable (wt s) :=
  Real.summable_one_div_nat_rpow.mpr hs

theorem portion_nonneg (s : ℝ) (p m : ℕ) : 0 ≤ portion s p m := by
  unfold portion
  split
  · exact wt_nonneg s m
  · exact le_rfl

theorem portion_summable {s : ℝ} (hs : 1 < s) (p : ℕ) : Summable (portion s p) := by
  refine (wt_summable hs).of_nonneg_of_le (portion_nonneg s p) ?_
  intro m
  unfold portion
  split
  · exact le_rfl
  · exact wt_nonneg s m

end Erdos460

end
