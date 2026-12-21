import GreedySharp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset
open scoped Classical

noncomputable section
namespace Erdos460.Exchange

variable {b : Bool} {n y d e p q r : ℕ} {A B : Finset ℕ}

def charge (p r : ℕ) : ℝ := 1 / ((p+r : ℕ) : ℝ)

/-- A wrong residue forces the charge for that prime to move at least
one place to the right. The penalty is present even for an unused prime. -/
theorem misplaced (ha : prefixOK b n y A) (hr : 1 ≤ r)
    (hh : r ∈ initial b n y \ A) (hmin : ∀ e ∈ initial b n y \ A, r ≤ e)
    (hp : p ∈ (y+1-r).primesBelow) (hmiss : ¬ p ∣ n-r) :
    loss b n y A ≤ price r y - 1/(r : ℝ) - (charge p r - charge p (r+1)) := by
  let f := fun q : ℕ => if q = p then charge q (r+1) else charge q r
  have hcost : mass (A \ initial b n y) ≤ ∑ q ∈ (y+1-r).primesBelow, f q := by
    apply labels_le ha f
    · intro q
      dsimp [f, charge]
      split <;> positivity
    intro d hd e q h
    have hde := (mem_sdiff.mp hd).1
    have hdy := ha.2 d hde
    have hed := h.2.1
    have hq := (label_distance ha hde h).2
    have he := hmin e h.1
    refine ⟨Nat.mem_primesBelow.mpr ⟨by omega,h.2.2.1⟩,?_⟩
    dsimp only [f,charge]
    split
    · rename_i hqp
      have hne : e ≠ r := by
        rintro rfl
        exact hmiss (hqp ▸ h.2.2.2.2)
      exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (by omega))
    exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (by omega))
  have heq : ∑ q ∈ (y+1-r).primesBelow, f q =
      price r y - charge p r + charge p (r+1) := by
    rw [← sum_erase_add _ _ hp, show price r y =
      ∑ q ∈ (y+1-r).primesBelow, charge q r from rfl,
      ← sum_erase_add _ (fun q => charge q r) hp, add_sub_cancel_right]
    have hf : f p = charge p (r+1) := ite_eq_left rfl
    rw [hf]
    congr 1
    exact sum_congr rfl fun q hq => ite_eq_right (mem_erase.mp hq).1
  rw [loss,mass_difference]
  linarith only [mass_point hh, hcost, heq]

theorem charge_drop (hp : p.Prime) (r : ℕ) : charge p (r+1) < charge p r := by
  unfold charge
  have := hp.pos
  exact one_div_lt_one_div_of_lt (by positivity) (Nat.cast_lt.mpr (by omega))

theorem unique_first_phase (ha : prefixOK b n y A) (hn : 1 < n) (hy : 1 ≤ y)
    (hp : 3 < price 1 y) (hb : b = true ∨ ¬2 ∣ n)
    (hmax : price 1 y - 1 ≤ loss b n y A) :
    ∀ p ∈ y.primesBelow, p ∣ n-1 := by
  have h1 := first_initial b hn hy
  have hnot : 1 ∉ A := by
    intro hh
    have hl : locked b n y A := by
      by_cases he : 2 ∣ n
      · exact .inl ⟨hb.resolve_right (not_not.mpr he),he⟩
      exact .inr ⟨1, mem_inter.mpr ⟨h1,hh⟩, by omega⟩
    linarith only [locked_cost ha hl,hp,hmax]
  intro p hq
  by_contra hmiss
  have he : ∀ e ∈ initial b n y \ A, 1 ≤ e :=
    fun e h => ((initial_ok b n y).1.1 e (mem_sdiff.mp h).1).1
  have hx := misplaced ha (r := 1) (by decide) (mem_sdiff.mpr ⟨h1,hnot⟩) he
    (p := p) (by simpa using hq) hmiss
  norm_num at hx
  linarith only [hx,hmax,charge_drop (Nat.prime_of_mem_primesBelow hq) 1]

theorem unique_second_phase (ha : prefixOK false n y A) (hn : 2 < n) (hy : 2 < y)
    (hp : 3 ≤ price 1 y) (hmax : price 2 y - 1/2 ≤ loss false n y A) :
    ∀ p ∈ (y+1-2).primesBelow, p ∣ n-2 := by
  have hd := price_difference hy
  have h1 : 1 ∈ A := by
    by_contra h
    linarith only [drop_one ha (by omega) (by omega) h, hd, hmax]
  have he : 2 ∣ n := by
    by_contra h
    linarith only [unseeded_odd ha (by omega) (by omega) hp h, hd, hmax]
  have h2 := second_initial hn hy.le
  have hnot : 2 ∉ A := by
    intro hh
    have hl : locked false n y A := .inr ⟨2,mem_inter.mpr ⟨h2,hh⟩,by omega⟩
    linarith only [locked_cost ha hl,hp,hd,hmax]
  intro p hq
  by_contra hmiss
  have hmin : ∀ e ∈ initial false n y \ A, 2 ≤ e := by
    intro e h
    have := ((initial_ok false n y).1.1 e (mem_sdiff.mp h).1).1
    have hne : e ≠ 1 := fun heq => (mem_sdiff.mp h).2 (heq.symm ▸ h1)
    omega
  have hx := misplaced ha (r := 2) (by decide) (mem_sdiff.mpr ⟨h2,hnot⟩) hmin hq hmiss
  norm_num at hx
  linarith only [hx,hmax,charge_drop (Nat.prime_of_mem_primesBelow hq) 2]

end Erdos460.Exchange
