import GreedyPublicTroughs
import GreedyGain
import GreedyExact

/-!
# Erdős 460: finite scans, oscillation and the price of greed

The local notation expands to a primitive recursion. Both public statements
below contain only Lean and Mathlib constants. In particular, neither the
greedy rule nor the comparison families are opaque parameters.
-/

open Finset Filter
open scoped Classical

namespace Erdos460

local macro "rawScan" : term =>
  `(fun (b : Bool) (n : ℕ) =>
    Nat.rec (motive := fun _ => Finset ℕ) (if b then {0} else ∅)
      (fun t S => if t + 1 = 1 ∨ ∀ e ∈ S, Nat.Coprime (n - (t+1)) (n - e)
        then insert (t+1) S else S))

private theorem scan_eq : rawScan = greedyPrefix := by
  funext b n t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [greedyPrefix]
    exact congrArg (fun S : Finset ℕ =>
      if t + 1 = 1 ∨ ∀ e ∈ S, Nat.Coprime (n - (t+1)) (n - e)
      then insert (t+1) S else S) ih

private theorem rough_formula (b : Bool) (n : ℕ) :
    roughSum b n = ∑ d ∈ (Ico 1 n).filter (Rough n), 1 / (d : ℝ) := by
  have h : (selected b n).filter (Rough n) = (Ico 1 n).filter (Rough n) := by
    ext d
    rw [mem_filter, mem_filter, mem_Ico]
    exact ⟨fun hd => ⟨(mem_filter.mp hd.1).2, hd.2⟩,
      fun hd => ⟨rough_selected hd.1.1 hd.1.2 hd.2, hd.2⟩⟩
  exact congrArg (fun S : Finset ℕ => ∑ d ∈ S, 1 / (d : ℝ)) h

private theorem total_test (b : Bool) :
    Tendsto (totalSum b) atTop atTop ↔
      ∀ R B : ℝ, ∀ᶠ n in atTop, roughSum b n ≤ R → B ≤ properSum b n := by
  constructor
  · intro h R B
    filter_upwards [tendsto_atTop.1 h (B+R)] with n hn hr
    linarith only [hn, hr, scan_split b n]
  · intro h
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [h B B] with n hn
    have hp : 0 ≤ properSum b n := sum_nonneg fun _ _ => by positivity
    have hr : 0 ≤ roughSum b n := sum_nonneg fun _ _ => by positivity
    by_cases hle : roughSum b n ≤ B
    · linarith only [hn hle, hr, scan_split b n]
    · linarith only [hle, hp, scan_split b n]

/-- The two extremes occur at common endpoints for the two conventions.
The last equivalence describes the extra condition needed at low rough sums. -/
theorem oscillation :
    let scan := rawScan
    let S := fun b n => (scan b n (n-1)).filter (fun d => 0 < d ∧ d < n)
    let P := fun (n d : ℕ) => ∃ p : ℕ, p.Prime ∧ p ≤ d ∧ p ∣ n-d
    let T := fun b n => ∑ d ∈ S b n, 1 / (d : ℝ)
    let G := fun b n => ∑ d ∈ (S b n).filter (P n), 1 / (d : ℝ)
    let L := fun b n => ∑ d ∈ (S b n).filter (fun d => ¬ P n d), 1 / (d : ℝ)
    (∀ b n, T b n = G b n + L b n ∧
      L b n = ∑ d ∈ (Ico 1 n).filter (fun d => ¬ P n d), 1 / (d : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ C : ℝ, ∀ K : ℕ,
      ∃ n ≥ K, ∀ b : Bool, G b n < ε ∧ C < L b n) ∧
    (∀ C : ℝ, ∀ K : ℕ, ∃ n ≥ K, ∀ b : Bool, C < G b n) ∧
    (∀ b, ¬ Tendsto (G b) atTop atTop) ∧
    (∀ n : ℕ, 0 < n → S false (n+1) = insert 1 ((S true n).image Nat.succ)) ∧
    (∀ n : ℕ, 1 < n → 0 ≤ T false (n+1) - T true n ∧
      T false (n+1) - T true n ≤ 1/2) ∧
    (Tendsto (T true) atTop atTop ↔ Tendsto (T false) atTop atTop) ∧
    (∀ b, Tendsto (L b) atTop atTop → Tendsto (T b) atTop atTop) ∧
    (∀ b, Tendsto (T b) atTop atTop ↔
      ∀ R B : ℝ, ∀ᶠ n in atTop, L b n ≤ R → B ≤ G b n) := by
  intro scan S P T G L
  have hS : S = selected := by
    have hscan : scan = greedyPrefix := scan_eq
    unfold S selected
    rw [hscan]
  have hT : T = totalSum := by
    unfold T totalSum
    rw [hS]
  have hG : G = properSum := by
    funext b n
    unfold G properSum
    apply congrArg (fun A : Finset ℕ => ∑ d ∈ A, 1 / (d : ℝ))
    ext d
    simp only [mem_filter, hS, P, Proper]
  have hL : L = roughSum := by
    funext b n
    unfold L roughSum
    apply congrArg (fun A : Finset ℕ => ∑ d ∈ A, 1 / (d : ℝ))
    ext d
    simp only [mem_filter, hS, P, Rough, Proper]
  rw [hT, hG, hL, hS]
  refine ⟨fun b n => ⟨scan_split b n, ?_⟩,
    fun _ he => separated_troughs he, proper_peaks, proper_not_tendsto,
    fun _ hn => selected_neighbor hn, fun _ hn => neighbor_bounds hn,
    total_divergence_iff, ?_, total_test⟩
  · rw [rough_formula]
    apply congrArg (fun A : Finset ℕ => ∑ d ∈ A, 1 / (d : ℝ))
    ext d
    simp only [mem_filter, P, Rough, Proper]
  intro b h
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [tendsto_atTop.1 h B] with n hn
  have hp : 0 ≤ properSum b n := sum_nonneg fun _ _ => by positivity
  exact le_trans hn ((le_add_of_nonneg_left hp).trans_eq (scan_split b n).symm)

open Exchange

/-- Sharp prefix bounds, all positive equality cases, and simultaneous
losses for the entire scan. The competitor need not contain distance one. -/
theorem greedy_loss :
    let scan := rawScan
    let S := fun b n => (scan b n (n-1)).filter (fun d => 0 < d ∧ d < n)
    let w := fun A : Finset ℕ => ∑ d ∈ A, 1 / (d : ℝ)
    let ok := fun (b : Bool) (n : ℕ) (A : Finset ℕ) =>
      (∀ d ∈ A, 0 < d ∧ d < n) ∧
      (∀ d ∈ A, b = true → (n-d).Coprime n) ∧
      (∀ d ∈ A, ∀ e ∈ A, d ≠ e → (n-d).Coprime (n-e))
    let pref := fun b n (y : ℕ) A => ok b n A ∧ ∀ d ∈ A, d ≤ y
    let gap := fun b n (y : ℕ) A => w A - w ((S b n).filter (· ≤ y))
    let H := fun (r y : ℕ) => ∑ p ∈ (y+1-r).primesBelow, 1 / ((p+r : ℕ) : ℝ)
    (∀ b n, ok b n (S b n)) ∧
    (∀ y : ℕ, (H 1 y ≤ 1 ↔ y < 14) ∧ (H 2 y ≤ 1/2 ↔ y < 7)) ∧
    (∀ n y : ℕ, 3 ≤ y → y < n →
      (∀ A, pref true n y A → gap true n y A ≤ max 0 (H 1 y - 1)) ∧
      (∀ A, pref false n y A → gap false n y A ≤ max 0 (H 2 y - 1/2)) ∧
      (14 ≤ y → ((∃ A, pref true n y A ∧ gap true n y A = H 1 y - 1) ↔
        ∀ p ∈ y.primesBelow, p ∣ n-1)) ∧
      (7 ≤ y → ((∃ A, pref false n y A ∧ gap false n y A = H 2 y - 1/2) ↔
        ∀ p ∈ (y+1-2).primesBelow, p ∣ n-2))) ∧
    (∀ y : ℕ, 3 ≤ y →
      ∃ n, y+1 < n ∧ n ≤ (primorial y)^3+1 ∧ primorial y ∣ n-1 ∧
        ∀ b, ∃ A, ok b n A ∧ H 1 y - 1 - 3 * y.primesBelow.card / (y : ℝ) ≤
          w A - w (S b n)) ∧
    (∀ C : ℝ, ∀ K : ℕ, ∃ n ≥ K, ∀ b, ∃ A, ok b n A ∧ w (S b n) + C < w A) := by
  rw [scan_eq]
  refine ⟨selected_feasible, fun _ => thresholds, ?_, ?_, ?_⟩
  · intro n y hy hn
    exact ⟨fun _ ha => (sharp_first ha (by omega) (by omega) (Or.inl rfl)).1,
      fun _ ha => (sharp_second ha (by omega) hy).1,
      fun h => first_iff h hn (Or.inl rfl), fun h => second_iff h hn⟩
  · intro y hy
    obtain ⟨n, hn, hu, hd, h⟩ := simultaneous hy
    refine ⟨n, hn, hu, hd, fun b => ?_⟩
    obtain ⟨A, ha, he⟩ := exists_mem_eq_sup' (empty_allowed b n) mass
    have hb := h b
    unfold optimum at hb
    rw [he, mass, replacements, sum_image Nat.succ_injective.injOn] at hb
    exact ⟨A, (mem_filter.mp ha).2, hb⟩
  · intro C K
    obtain ⟨n, hn, h⟩ := Exchange.unbounded C K
    refine ⟨n, hn, fun b => ?_⟩
    obtain ⟨A, ha, he⟩ := (lt_sup'_iff (empty_allowed b n)).mp (h b)
    exact ⟨A, (mem_filter.mp ha).2, he⟩

end Erdos460
