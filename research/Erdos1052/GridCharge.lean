import OptimalSelberg

/-! The squarefree Selberg sum pays for one ordered factorization per
choice of the small primes assigned to the second coordinate. -/
namespace Erdos1052Selberg
open Finset

private theorem factorizations_card_le {d L : ℕ} (hd : Squarefree d)
    (T : Finset (ℕ × ℕ)) (hv : ∀ z ∈ T, z.2 ≤ L) :
    (T.filter (fun z => z.1*z.2=d)).card ≤ 2^(d.primeFactors.filter (·≤L)).card := by
  let f (z : ℕ × ℕ) := z.2.primeFactors
  have vdvd (z : ℕ × ℕ) (hz : z ∈ T.filter (fun z => z.1*z.2=d)) : z.2 ∣ d := by
    rw [← (mem_filter.mp hz).2]
    exact dvd_mul_left .. 
  rw [← card_powerset]
  apply card_le_card_of_injOn f
  · intro z hz
    apply mem_powerset.mpr
    intro q hq
    have sq := hd.squarefree_of_dvd (vdvd z hz)
    have prime := Nat.prime_of_mem_primeFactors hq
    have dv := Nat.dvd_of_mem_primeFactors hq
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,dv.trans (vdvd z hz),hd.ne_zero⟩,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero sq.ne_zero) dv).trans (hv z (mem_filter.mp hz).1)⟩
  · intro z hz w hw eq
    have ez := Nat.prod_primeFactors_of_squarefree (hd.squarefree_of_dvd (vdvd z hz))
    have ew := Nat.prod_primeFactors_of_squarefree (hd.squarefree_of_dvd (vdvd w hw))
    change z.2.primeFactors = w.2.primeFactors at eq
    have v : z.2 = w.2 := by rw [eq,ew] at ez; exact ez.symm
    have zz := (mem_filter.mp hz).2
    have ww := (mem_filter.mp hw).2
    have u : z.1 = w.1 := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (hd.squarefree_of_dvd (vdvd w hw)).ne_zero)
      simpa only [v] using zz.trans ww.symm
    exact Prod.ext u v

private theorem nu_le_selbergTerm {s : BoundingSieve} {d : ℕ} (hd : d ∣ s.prodPrimes) :
    s.nu d ≤ s.selbergTerms d := by
  rw [BoundingSieve.selbergTerms_apply]
  apply le_mul_of_one_le_right (s.nu_pos_of_dvd_prodPrimes hd).le
  apply Finset.one_le_prod
  intro q hq
  have hp := Nat.prime_of_mem_primeFactors hq
  have h := (Nat.dvd_of_mem_primeFactors hq).trans hd
  have pos := s.nu_pos_of_prime q hp h
  have lt := s.nu_lt_one_of_prime q hp h
  rw [← one_div, le_div_iff₀ (by linarith)]
  linarith

private theorem small_choices_le {s : BoundingSieve} {d L : ℕ} (hd : d ∣ s.prodPrimes)
    (hν : ∀ q, q.Prime → q ∣ s.prodPrimes → (if q ≤ L then 2 else 1 : ℝ) ≤ q * s.nu q) :
    (2:ℝ)^(d.primeFactors.filter (· ≤ L)).card ≤ d * s.nu d := by
  have E : ∏ q ∈ d.primeFactors, (if q ≤ L then 2 else 1 : ℝ) =
      2^(d.primeFactors.filter (·≤L)).card := by rw [prod_ite]; simp
  rw [← E]
  calc
    _ ≤ ∏ q ∈ d.primeFactors, ((q:ℝ) * s.nu q) := prod_le_prod
      (fun q _ => by split <;> norm_num)
      (fun q hq => hν q (Nat.prime_of_mem_primeFactors hq) ((Nat.dvd_of_mem_primeFactors hq).trans hd))
    _ = _ := by
      rw [prod_mul_distrib, BoundingSieve.prod_primeFactors_nu hd,← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree (s.squarefree_of_dvd_prodPrimes hd)]

theorem grid_le_denominator {s : BoundingSieve} {y L : ℕ} (T : Finset (ℕ × ℕ))
    (hv : ∀ z ∈ T, z.2 ≤ L)
    (hd : ∀ z ∈ T, z.1*z.2 ∣ s.prodPrimes ∧ z.1*z.2 ≤ y)
    (hν : ∀ q, q.Prime → q ∣ s.prodPrimes → (if q ≤ L then 2 else 1 : ℝ) ≤ q * s.nu q) :
    (∑ z ∈ T, (z.1:ℝ)⁻¹*(z.2:ℝ)⁻¹) ≤ denominator s y := by
  let U := s.prodPrimes.divisors.filter (· ≤ y)
  have maps (z) (hz : z ∈ T) : z.1*z.2 ∈ U := mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨(hd z hz).1,s.prodPrimes_ne_zero⟩,(hd z hz).2⟩
  change _ ≤ ∑ d ∈ U, s.selbergTerms d
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_le_sum
  intro d hU
  have dv := Nat.dvd_of_mem_divisors (mem_filter.mp hU).1
  have sq := s.squarefree_of_dvd_prodPrimes dv
  have pd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero sq.ne_zero
  have C := factorizations_card_le sq T hv
  calc
    _ = ∑ _z ∈ T.filter (fun z => z.1*z.2=d), (1:ℝ)/d := by
      refine sum_congr rfl (fun z hz => ?_)
      rw [← (mem_filter.mp hz).2, Nat.cast_mul, one_div, mul_inv]
    _ = ((T.filter (fun z => z.1*z.2=d)).card : ℝ) / d := by simp [div_eq_mul_inv]
    _ ≤ s.nu d := by
      apply (div_le_iff₀ pd).mpr
      rw [mul_comm]
      exact (by exact_mod_cast C : ((T.filter (fun z => z.1*z.2=d)).card : ℝ) ≤
        (2:ℝ)^(d.primeFactors.filter (· ≤ L)).card).trans (small_choices_le dv hν)
    _ ≤ _ := nu_le_selbergTerm dv

#print axioms grid_le_denominator
end Erdos1052Selberg
