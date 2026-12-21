import GreedyScan

open Finset
open scoped Classical

namespace Erdos460

/-- In both conventions, if n is even then a positive even distance above two
is blocked by an earlier even distance. -/
private theorem even_blocked (b : Bool) {n d : ℕ} (hn : 2 ∣ n) (hd : 2 ∣ d)
    (hlarge : 2 < d) (hlt : d < n) : d ∉ selected b n := by
  intro h
  have htest := (scan_iff (by omega) hlt).mp h
  have hnd := Nat.dvd_sub hn hd
  cases b with
  | true =>
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hnd hn
      (by simpa using htest 0 (zero_in _ _))
  | false =>
    have htwo : 2 ∈ greedyPrefix false n 2 := by
      have hc : Nat.Coprime (n-2) (n-1) := by
        apply Nat.coprime_of_dvd
        intro p hp hleft hright
        have hdiff := Nat.dvd_sub hright hleft
        rw [show n - 1 - (n - 2) = 1 by omega] at hdiff
        exact hp.not_dvd_one hdiff
      simp [greedyPrefix]
      split
      · exact mem_insert_self _ _
      · rename_i hbad
        exact (hbad hc).elim
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hnd (Nat.dvd_sub hn dvd_rfl)
      (htest 2 (prefix_mono false n (by omega : 2 ≤ d-1) htwo))

/-- Realize the required finite residues without using any distribution theorem. -/
private theorem even_phase (K D : ℕ) :
    ∃ n ≥ K, 2 ∣ n ∧ (∀ q ≤ D, Nat.Prime q → q ≠ 2 → q ∣ n+1) := by
  induction D with
  | zero =>
    refine ⟨2*K,by omega,dvd_mul_right _ _,?_⟩
    intro q hq hp
    have := hp.two_le
    omega
  | succ D ih =>
    obtain ⟨n,hK,hn,h⟩ := ih
    by_cases hnew : Nat.Prime (D+1) ∧ D+1 ≠ 2
    · have hodd := hnew.1.odd_of_ne_two hnew.2
      have heven : 2 ∣ D := by obtain ⟨k,hk⟩ := hodd; omega
      refine ⟨n+(n+1)*D,le_trans hK (Nat.le_add_right _ _),
        dvd_add hn (dvd_mul_of_dvd_right heven _),?_⟩
      intro q hq hp hne
      rw [show n + (n+1)*D + 1 = (n+1)*(D+1) by ring]
      rcases hq.eq_or_lt with rfl | hlt
      · exact dvd_mul_left _ _
      · exact dvd_mul_of_dvd_left (h q (by omega) hp hne) _
    · refine ⟨n,hK,hn,?_⟩
      intro q hq hp hne
      have hneq : q ≠ D+1 := by rintro rfl; exact hnew ⟨hp,hne⟩
      exact h q (by omega) hp hne

theorem even_hit (b : Bool) {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 2 ∣ n)
    (hlt : 2*p ≤ n) (hphase : ∀ q ≤ 2*p, Nat.Prime q → q ≠ 2 → q ∣ n+1) :
    2*p-1 ∈ selected b n ∧ Proper n (2*p-1) := by
  have hpd : p ∣ n - (2*p-1) := by
    rw [show n - (2*p-1) = n+1 - 2*p by omega]
    exact Nat.dvd_sub (hphase p (by omega) hp (by omega)) (dvd_mul_left _ _)
  refine ⟨(scan_iff (by omega) (by omega : 2*p-1 < n)).mpr ?_, p,hp,by omega,hpd⟩
  intro e he
  have hle := mem_prefix_le he
  apply Nat.coprime_of_dvd
  intro q hq hqd hqe
  have hdiff := Nat.dvd_sub hqe hqd
  rw [show n-e-(n-(2*p-1)) = 2*p-1-e by omega] at hdiff
  have hsmall := Nat.le_of_dvd (by omega : 0 < 2*p-1-e) hdiff
  have hne : q ≠ 2 := by rintro rfl; omega
  have hnext := hphase q (by omega) hq hne
  have hmul := Nat.dvd_sub hnext hqd
  rw [show n+1-(n-(2*p-1)) = 2*p by omega] at hmul
  have heq : q = p :=
    (Nat.prime_dvd_prime_iff_eq hq hp).mp
      ((hq.dvd_mul.mp hmul).resolve_left (fun h =>
        hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)))
  subst q
  have hdvd := Nat.dvd_sub hnext hqe
  rw [show n+1-(n-e) = e+1 by omega] at hdvd
  have helow := Nat.le_of_dvd (Nat.succ_pos e) hdvd
  have heq : e + 1 = p := by
    by_contra! hne'
    have hd := Nat.dvd_sub hdvd (dvd_refl p)
    have := Nat.le_of_dvd (by omega : 0 < e+1-p) hd
    omega
  have heven : 2 ∣ e := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    omega
  apply even_blocked b hn heven (by omega) (by omega)
  exact mem_filter.mpr ⟨prefix_mono b n (by omega : 2*p-1-1 ≤ n-1) he,by omega,by omega⟩

theorem large_primes (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 5 ≤ p) ∧ C < ∑ p ∈ S, 1 / (p : ℝ) := by
  by_contra! h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (c := C + ∑ p ∈ range 5, 1 / (p : ℝ))
    (fun n => Set.indicator_nonneg (fun _ _ => by positivity) n) ?_
  intro s
  let t := s.filter Nat.Prime
  have hsum : (∑ n ∈ s, Set.indicator {p : ℕ | p.Prime} (fun p => 1 / (p : ℝ)) n) =
      ∑ p ∈ t, 1 / (p : ℝ) := by
    simp only [Set.indicator,Set.mem_ofPred_eq,t,sum_filter]
  rw [hsum, ← sum_filter_add_sum_filter_not t (fun p => 5 ≤ p)]
  apply add_le_add
  · exact h _ (fun p hp => ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)
  · exact sum_le_sum_of_subset_of_nonneg
      (fun p hp => mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2)) (fun _ _ _ => by positivity)

/-- Both conventions have simultaneously arbitrarily large non-rough sums. -/
theorem proper_peaks (C : ℝ) (K : ℕ) : ∃ n ≥ K, ∀ b : Bool, C < properSum b n := by
  obtain ⟨S,hs,hlarge⟩ := large_primes (2*C)
  let D := S.sup (fun p => 2*p)
  obtain ⟨n,hn,he,hphase⟩ := even_phase (max K D) D
  refine ⟨n,(le_max_left _ _).trans hn,?_⟩
  intro b
  let f := fun p : ℕ => 2*p-1
  have hin : S.image f ⊆ (selected b n).filter (Proper n) := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    have hpD : 2*p ≤ D := le_sup (f := fun p => 2*p) hp
    exact mem_filter.mpr (even_hit b (hs p hp).1 (hs p hp).2 he
      (hpD.trans ((le_max_right _ _).trans hn)) (fun q hq => hphase q (hq.trans hpD)))
  have hinj : Set.InjOn f (↑S : Set ℕ) := by
    intro p hp q hq h
    unfold f at h
    omega
  calc
    C < (∑ p ∈ S, 1 / (p : ℝ)) / 2 := by linarith only [hlarge]
    _ ≤ ∑ d ∈ S.image f, 1 / (d : ℝ) := by
      rw [sum_image hinj, sum_div]
      apply sum_le_sum
      intro p hp
      have hp5 := (hs p hp).2
      rw [div_div, mul_comm (p : ℝ)]
      apply one_div_le_one_div_of_le (Nat.cast_pos.mpr (by unfold f; omega))
      exact_mod_cast (show f p ≤ 2*p by unfold f; omega)
    _ ≤ properSum b n :=
      sum_le_sum_of_subset_of_nonneg hin (fun _ _ _ => by positivity)

end Erdos460
