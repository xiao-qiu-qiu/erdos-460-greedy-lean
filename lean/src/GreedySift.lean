import GreedyWeights

open Finset
open scoped Classical

noncomputable section

namespace Erdos460

/-- Ignore the prime factors already fixed by the initial residue class. -/
def pass (A p m : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → A < q → q < p → ¬ q ∣ m

def hit (A p m : ℕ) : Prop :=
  pass A p m ∧ p.Prime ∧ A < p ∧ p ∣ m

def freeMass (s : ℝ) (A p : ℕ) : ℝ :=
  ∑' m : ℕ, if pass A p m then wt s m else 0

def charge (s : ℝ) (A p m : ℕ) : ℝ :=
  if hit A p m then wt s m else 0

def chargeMass (s : ℝ) (A p : ℕ) : ℝ := ∑' m : ℕ, charge s A p m

def aligned (Q N : ℕ) : Finset ℕ := (range (N+1)).filter (fun n => Q ∣ n+1)

def permitted (T p N : ℕ) : Finset ℕ :=
  (Icc p N).filter (fun d => Nat.Coprime T (d+1))

def period (A B : ℕ) : ℕ :=
  ∏ q ∈ (Ioc A B).filter Nat.Prime, q

theorem charge_nonneg (s : ℝ) (A p m : ℕ) : 0 ≤ charge s A p m := by
  unfold charge
  split
  · exact wt_nonneg _ _
  · exact le_rfl

theorem charge_summable {s : ℝ} (hs : 1 < s) (A p : ℕ) : Summable (charge s A p) := by
  refine (wt_summable hs).of_nonneg_of_le (charge_nonneg s A p) ?_
  intro m
  unfold charge
  split
  · exact le_rfl
  · exact wt_nonneg _ _

theorem chargeMass_nonneg (s : ℝ) (A p : ℕ) : 0 ≤ chargeMass s A p :=
  tsum_nonneg (charge_nonneg s A p)

end Erdos460

end
