import GreedySwap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset
open scoped Classical

noncomputable section
namespace Erdos460.Exchange

variable {b : Bool} {n y i e p q : ℕ} {A P : Finset ℕ}

variable {K M N : ℕ}

def trial (M i : ℕ) := M * (i+1) + 1

theorem trial_aligned (hy : 2 < y) (i : ℕ) : aligned (trial (primorial y) i) y := by
  have h : y < primorial y * (i+1) :=
    (lt_primorial_self hy).trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine ⟨Nat.succ_lt_succ h,?_⟩
  intro q hq hle
  rw [trial,Nat.add_sub_cancel]
  exact dvd_mul_of_dvd_left (hq.dvd_primorial_iff.mpr hle) _

theorem hits_per_prime (K : ℕ) (hp : p ≤ M) (hq : q.Prime) (hcop : q.Coprime M) :
    ((range K).filter (fun i => q ∣ trial M i-(p+1))).card ≤ K/q+1 := by
  let A := (range K).filter fun i => q ∣ trial M i-(p+1)
  have hsep (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (hij : i < j) : q ≤ j-i := by
    have h := Nat.dvd_sub (mem_filter.mp hj).2 (mem_filter.mp hi).2
    have hm := hp.trans (Nat.le_mul_of_pos_right M (Nat.succ_pos i))
    have hn := Nat.mul_le_mul_left M (Nat.succ_le_succ hij.le)
    have he : trial M j-(p+1) - (trial M i-(p+1)) = M*(j-i) := by
      unfold trial
      rw [Nat.mul_sub]
      simp only [Nat.mul_add,Nat.mul_one] at *
      omega
    rw [he] at h
    exact Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left h)
  rw [← card_range (K/q+1)]
  apply card_le_card_of_injOn (fun i => i/q)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))
  intro i hi j hj he
  change i/q = j/q at he
  have ei := Nat.div_add_mod i q
  have ej := Nat.div_add_mod j q
  rw [he] at ei
  have hiq := Nat.mod_lt i hq.pos
  have hjq := Nat.mod_lt j hq.pos
  rcases lt_trichotomy i j with h|h|h
  · have := hsep i j hi hj h
    omega
  · exact h
  have := hsep j i hj hi h
  omega

def before (q : ℕ) : ℝ := 1 / ((q-1 : ℕ) : ℝ)

def majorant (K q : ℕ) : ℝ :=
  2*K*(before q - before (q+1)) + 1 / (K : ℝ)

theorem one_step {x z : ℝ} (hx : 1 < x) (hz : 0 < z) :
    (z / x + 1) * (1 / x) ≤ 2*z*(1 / (x-1) - 1 / x) + 1/z := by
  have hx0 : 0 < x := by linarith
  calc
    _ ≤ 2*z / x^2 + 1/z := by
      field_simp
      nlinarith [sq_nonneg (z-x)]
    _ ≤ _ := by
      have ht : 0 < x-1 := by linarith
      gcongr
      field_simp
      linarith

theorem majorizes (hk : 0 < K) (hp : p ≤ M) (hq : q.Prime) (hcop : q.Coprime M) :
    (∑ i ∈ range K, fee (trial M i) p q) ≤ majorant K q := by
  have hk' : 0 < (K : ℝ) := by exact_mod_cast hk
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hd : ((K/q : ℕ) : ℝ) ≤ K / (q : ℝ) := by
    rw [le_div_iff₀ (by positivity : 0 < (q : ℝ))]
    exact_mod_cast Nat.div_mul_le_self K q
  unfold fee
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hc := (Nat.cast_le (α := ℝ)).mpr (hits_per_prime K hp hq hcop)
  rw [Nat.cast_add,Nat.cast_one] at hc
  apply le_trans (mul_le_mul_of_nonneg_right
    (hc.trans (add_le_add hd le_rfl)) (by positivity : 0 ≤ 1 / (q : ℝ)))
  rw [majorant,before,before,Nat.add_sub_cancel,Nat.cast_sub hq.pos,Nat.cast_one]
  exact one_step hq' hk'

theorem basic_sum (hn : y ≤ N) (K : ℕ) :
    (∑ q ∈ Ioc y N, majorant K q) ≤ 2*K*(1 / (y : ℝ)) + N * (1 / (K : ℝ)) := by
  have he : Ioc y N = Ico (y+1) (N+1) := by ext; simp only [mem_Ioc,mem_Ico]; omega
  have ht : (∑ q ∈ Ioc y N, (before q - before (q+1))) ≤ 1 / (y : ℝ) := by
    have h := sum_range_add_sum_Ico (fun q => before q - before (q+1)) (Nat.succ_le_succ hn)
    rw [sum_range_sub',sum_range_sub',← he] at h
    have hy' : before (y+1) = 1 / (y : ℝ) := by rw [before,Nat.add_sub_cancel]
    have hn' : 0 ≤ before (N+1) := by unfold before; positivity
    linarith only [h,hy',hn']
  unfold majorant
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Ioc]
  exact add_le_add (mul_le_mul_of_nonneg_left ht (by positivity))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity))

theorem average_prime (hy : 2 < y) (hn : y ≤ N) (hk : 0 < K) (hp : p < y) :
    (∑ i ∈ range K, ∑ q ∈ (Ioc y N).filter Nat.Prime,
      fee (trial (primorial y) i) p q) ≤ 2*K*(1 / (y : ℝ)) + N * (1 / (K : ℝ)) := by
  rw [sum_comm]
  apply le_trans _ (basic_sum hn K)
  rw [← sum_filter_add_sum_filter_not (Ioc y N) Nat.Prime (majorant K)]
  refine le_add_of_le_of_nonneg (sum_le_sum fun q h => ?_) (sum_nonneg fun q h => ?_)
  · obtain ⟨hyq,hq⟩ := mem_filter.mp h
    have hc := hq.coprime_iff_not_dvd.mpr
      (mt hq.dvd_primorial_iff.mp (mem_Ioc.mp hyq).1.not_ge)
    exact majorizes hk (hp.trans (lt_primorial_self hy)).le hq hc
  have hq := (mem_Ioc.mp (mem_filter.mp h).1).1
  have h1 : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  rw [majorant,before,before,Nat.add_sub_cancel,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
  exact le_trans (by positivity) (one_step h1 (Nat.cast_pos.mpr hk))

end Erdos460.Exchange
