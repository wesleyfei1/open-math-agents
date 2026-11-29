import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic

/-! Optimal, finitely supported Selberg weights for a squarefree sifting
modulus. Mathlib supplies the diagonal form of the quadratic sieve. -/
namespace Erdos1052Selberg
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

private def mob (d : ℕ) : ℝ := (μ d : ℤ)
private theorem sum_mob (n : ℕ) :
    (∑ d ∈ n.divisors, mob d) = if n=1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at h
  unfold mob
  split_ifs at h ⊢ <;> exact_mod_cast h

/-- The upper Möbius transform on the divisors of P. -/
private def inversion (P : ℕ) (f : ℕ → ℝ) (d : ℕ) :=
  ∑ m ∈ P.divisors, if d ∣ m then mob (m/d)*f m else 0

private theorem coefficient {P m : ℕ} (hP : P ≠ 0) (hm : m ∣ P) (l : ℕ) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then mob (m/d) else 0) =
      if l=m then 1 else 0 := by
  have h0 := ne_zero_of_dvd_ne_zero hP hm
  by_cases hl : l ∣ m
  · have cut : (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then mob (m/d) else 0) =
        ∑ d ∈ m.divisors, if l ∣ d then mob (m/d) else 0 := by
      rw [← Nat.divisors_filter_dvd_of_dvd hP hm, sum_filter]
      exact sum_congr rfl (fun d _ => by split_ifs <;> simp_all)
    rw [cut, ← Nat.sum_div_divisors m (fun d => if l ∣ d then mob (m/d) else 0)]
    have re : (∑ d ∈ m.divisors, if l ∣ m/d then mob (m/(m/d)) else 0) =
        ∑ d ∈ (m/l).divisors, mob d := by
      rw [← Nat.divisors_filter_dvd_of_dvd h0 (Nat.div_dvd_of_dvd hl),sum_filter]
      refine sum_congr rfl (fun d hd => ?_)
      have dd := Nat.dvd_of_mem_divisors hd
      have eq : l ∣ m/d ↔ d ∣ m/l := by
        rw [Nat.dvd_div_iff_mul_dvd dd,Nat.dvd_div_iff_mul_dvd hl,Nat.mul_comm]
      simp only [Nat.div_div_self dd h0,eq]
    rw [re,sum_mob]
    have pos := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero h0 hl)
    have e : m/l=1 ↔ l=m := by rw [Nat.div_eq_iff_eq_mul_left pos hl,one_mul,eq_comm]
    simp only [e]
  · have ne : l ≠ m := fun e => hl (e ▸ dvd_refl _)
    rw [if_neg ne]
    exact sum_eq_zero (fun d _ => if_neg (fun h => hl (h.1.trans h.2)))

private theorem inversion_sum {P l : ℕ} (hP : P ≠ 0) (hl : l ∣ P) (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then inversion P f d else 0) = f l := by
  have expand : (∑ d ∈ P.divisors, if l ∣ d then inversion P f d else 0) =
      ∑ d ∈ P.divisors, ∑ m ∈ P.divisors, (if l ∣ d ∧ d ∣ m then mob (m/d) else 0)*f m := by
    apply sum_congr rfl
    intro d _
    by_cases hd : l ∣ d
    · simp only [hd, if_true, true_and,inversion]
      exact sum_congr rfl (fun m _ => by split_ifs <;> simp)
    · simp [hd]
  rw [expand, sum_comm]
  calc
    _ = ∑ m ∈ P.divisors, (if l=m then 1 else 0)*f m := by
      refine sum_congr rfl (fun m hm => ?_)
      rw [← sum_mul,coefficient hP (Nat.dvd_of_mem_divisors hm) l]
    _ = _ := by
      simp [ite_mul,Finset.sum_ite_eq, Nat.mem_divisors.mpr ⟨hl,hP⟩]

def denominator (s : BoundingSieve) (y : ℕ) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ y), s.selbergTerms l

private def mass (s : BoundingSieve) (y l : ℕ) : ℝ :=
  if l ≤ y then s.selbergTerms l else 0

private theorem mass_nonneg {s : BoundingSieve} (y : ℕ) {l : ℕ} (hl : l ∣ s.prodPrimes) :
    0 ≤ mass s y l := by unfold mass; split <;> simp [le_of_lt (s.selbergTerms_pos hl)]

private theorem total (s : BoundingSieve) (y : ℕ) :
    (∑ l ∈ s.prodPrimes.divisors, mass s y l) = denominator s y := by
  simp [denominator,mass,sum_filter]

theorem denominator_pos (s : BoundingSieve) {y : ℕ} (hy : 1 ≤ y) : 0 < denominator s y := by
  rw [← total]
  have h1 := Nat.mem_divisors.mpr ⟨one_dvd _,s.prodPrimes_ne_zero⟩
  have pos : 0 < mass s y 1 := by
    rw [mass,if_pos hy]
    exact s.selbergTerms_pos (one_dvd _)
  exact pos.trans_le (single_le_sum (s := s.prodPrimes.divisors)
    (f := mass s y) (fun _ h => mass_nonneg _ (Nat.dvd_of_mem_divisors h)) h1)

private def target (s : BoundingSieve) (y l : ℕ) :=
  mob l * mass s y l / denominator s y

def weights (s : BoundingSieve) (y d : ℕ) : ℝ :=
  inversion s.prodPrimes (target s y) d / s.nu d

private theorem mob_sq {s : BoundingSieve} {l : ℕ} (hl : l ∣ s.prodPrimes) :
    (mob l)^2 = 1 := by
  unfold mob
  exact_mod_cast moebius_sq_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hl)

theorem weights_one (s : BoundingSieve) {y : ℕ} (hy : 1 ≤ y) : weights s y 1 = 1 := by
  have pos := denominator_pos s hy
  rw [weights,s.nu_mult.map_one,div_one,inversion]
  calc
    _ = ∑ m ∈ s.prodPrimes.divisors, mass s y m / denominator s y := by
      apply sum_congr rfl
      intro m hm
      simp only [one_dvd,if_true,Nat.div_one,target]
      have z := mob_sq (s := s) (Nat.dvd_of_mem_divisors hm)
      linear_combination (mass s y m / denominator s y) * z
    _ = 1 := by rw [← sum_div,total,div_self pos.ne']

theorem weights_zero {s : BoundingSieve} {d y : ℕ} (hd : y < d) : weights s y d = 0 := by
  unfold weights inversion
  suffices h : (∑ m ∈ s.prodPrimes.divisors,
      if d ∣ m then mob (m/d)*target s y m else 0) = 0 by rw [h,zero_div]
  apply sum_eq_zero
  intro m hm
  by_cases h : d ∣ m
  · have n : ¬ m ≤ y := not_le.mpr (hd.trans_le (Nat.le_of_dvd (Nat.pos_of_mem_divisors hm) h))
    simp [h,target,mass,n]
  · simp [h]

private theorem abs_mob_le (d : ℕ) : |mob d| ≤ 1 := by
  unfold mob
  exact_mod_cast (abs_moebius_le_one (n := d))

theorem abs_weights_le {s : BoundingSieve} {d y : ℕ} (hy : 1 ≤ y) (hd : d ∣ s.prodPrimes) :
    |weights s y d| ≤ 1/s.nu d := by
  have G := denominator_pos s hy
  rw [weights,abs_div,abs_of_pos (s.nu_pos_of_dvd_prodPrimes hd)]
  apply div_le_div_of_nonneg_right _ (s.nu_pos_of_dvd_prodPrimes hd).le
  unfold inversion
  calc
    _ ≤ ∑ m ∈ s.prodPrimes.divisors, |if d ∣ m then mob (m/d)*target s y m else 0| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ s.prodPrimes.divisors, mass s y m / denominator s y := by
      apply sum_le_sum
      intro m hm
      have nn := mass_nonneg y (Nat.dvd_of_mem_divisors hm)
      by_cases h : d ∣ m
      · rw [if_pos h,abs_mul,target,abs_div,abs_mul,abs_of_nonneg nn,abs_of_pos G]
        calc
          _ ≤ 1 * ((1 * mass s y m) / denominator s y) :=
            mul_le_mul (abs_mob_le _) (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (abs_mob_le _) nn) G.le) (by positivity) zero_le_one
          _ = _ := by ring
      · simp [h,div_nonneg nn G.le]
    _ = 1 := by rw [← sum_div,total,div_self G.ne']

theorem mainSum_weights (s : BoundingSieve) {y : ℕ} (hy : 1 ≤ y) :
    s.mainSum (BoundingSieve.lambdaSquared (weights s y)) = 1 / denominator s y := by
  have G := denominator_pos s hy
  have diagonal (l : ℕ) (hl : l ∈ s.prodPrimes.divisors) :
      (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d*weights s y d else 0) = target s y l := by
    rw [← inversion_sum s.prodPrimes_ne_zero (Nat.dvd_of_mem_divisors hl) (target s y)]
    refine sum_congr rfl (fun d hd => ?_)
    rw [weights]
    by_cases h : l ∣ d
    · simp only [if_pos h]
      rw [← mul_div_assoc]
      exact mul_div_cancel_left₀ _ (s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hd)).ne'
    · simp only [if_neg h]
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  calc
    _ = ∑ l ∈ s.prodPrimes.divisors, mass s y l / (denominator s y)^2 := by
      apply sum_congr rfl
      intro l hl
      have z := mob_sq (s := s) (Nat.dvd_of_mem_divisors hl)
      have hp := s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)
      rw [diagonal l hl,target]
      by_cases h : l ≤ y
      · rw [mass,if_pos h]
        field_simp
        nlinarith only [z]
      · simp [mass,h]
    _ = _ := by rw [← sum_div,total]; field_simp

#print axioms weights_one
#print axioms abs_weights_le
#print axioms mainSum_weights
end
end Erdos1052Selberg
