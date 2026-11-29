import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic

namespace Erdos1052Rough

open Finset
open BoundingSieve

/-- Bound the error by summing the absolute terms over pairs of divisors.
Each pair occurs only at its least common multiple. -/
theorem errSum_lambdaSquared_le_pairs (s : BoundingSieve) (w : ℕ → ℝ) :
    s.errSum (lambdaSquared w) ≤
      ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |w a| * |w b| * |s.rem (a.lcm b)| := by
  let D := s.prodPrimes.divisors
  let f (a b d : ℕ) : ℝ := |w a| * |w b| * |s.rem d|
  have hswap {d : ℕ} (hd : d ∈ D) :
      (∑ a ∈ d.divisors, ∑ b ∈ d.divisors, if d = a.lcm b then f a b d else 0) =
        ∑ a ∈ D, ∑ b ∈ D, if d = a.lcm b then f a b d else 0 := by
    obtain ⟨hdP, hP0⟩ := Nat.mem_divisors.mp hd
    have hiff (a b : ℕ) : (a ∣ d ∧ b ∣ d ∧ d = a.lcm b) = (d = a.lcm b) := by
      simp +contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]
    simp_rw [← Nat.divisors_filter_dvd_of_dvd hP0 hdP, sum_filter, ite_sum_zero,
      ← ite_and, hiff, D]
  calc
    s.errSum (lambdaSquared w) ≤
        ∑ d ∈ D, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
          if d = a.lcm b then f a b d else 0 := by
      apply sum_le_sum
      intro d _
      unfold lambdaSquared
      calc
        _ ≤ (∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
            |if d = a.lcm b then w a * w b else 0|) * |s.rem d| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          apply (abs_sum_le_sum_abs _ _).trans
          exact sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
        _ = _ := by
          simp only [sum_mul]
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          by_cases h : d = a.lcm b <;> simp [h, f, abs_mul]
    _ = ∑ d ∈ D, ∑ a ∈ D, ∑ b ∈ D, if d = a.lcm b then f a b d else 0 :=
      sum_congr rfl fun _ hd => hswap hd
    _ = ∑ a ∈ D, ∑ b ∈ D, f a b (a.lcm b) := by
      rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b hb => ?_
      apply sum_ite_eq_of_mem'
      exact Nat.mem_divisors.mpr
        ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb),
          s.prodPrimes_ne_zero⟩

/-- At a real cutoff \(y\), at most \(y^2\) pairs contribute. The remainder
at each least common multiple is at most \(y^2\). -/
theorem errSum_lambdaSquared_le (s : BoundingSieve) (w : ℕ → ℝ) {y W : ℝ}
    (hy : 0 ≤ y) (hW : 0 ≤ W)
    (hcut : ∀ d, d ∣ s.prodPrimes → y < (d : ℝ) → w d = 0)
    (hw : ∀ d, d ∣ s.prodPrimes → (d : ℝ) ≤ y → |w d| ≤ W)
    (hrem : ∀ d, d ∣ s.prodPrimes → |s.rem d| ≤ (d : ℝ)) :
    s.errSum (lambdaSquared w) ≤ y ^ 4 * W ^ 2 := by
  let D := s.prodPrimes.divisors
  let S := D.filter (fun d : ℕ => (d : ℝ) ≤ y)
  have hcardNat : S.card ≤ ⌊y⌋₊ := by
    calc
      S.card ≤ (Ioc 0 ⌊y⌋₊ : Finset ℕ).card := by
        apply card_le_card
        intro d hd
        have hd' := mem_filter.mp hd
        exact mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd'.1, Nat.le_floor hd'.2⟩
      _ = ⌊y⌋₊ := by simp
  have hcard : (S.card : ℝ) ≤ y :=
    (by exact_mod_cast hcardNat : (S.card : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le hy)
  have hbound (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S) :
      |w a| * |w b| * |s.rem (a.lcm b)| ≤ W ^ 2 * y ^ 2 := by
    obtain ⟨haD, hay⟩ := mem_filter.mp ha
    obtain ⟨hbD, hby⟩ := mem_filter.mp hb
    have haP := Nat.dvd_of_mem_divisors haD
    have hbP := Nat.dvd_of_mem_divisors hbD
    have hNat : a.lcm b ≤ a * b :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors haD) (Nat.pos_of_mem_divisors hbD))
        (Nat.lcm_dvd_mul a b)
    have hab : (a.lcm b : ℝ) ≤ y ^ 2 := by
      rw [pow_two]
      exact (by exact_mod_cast hNat : (a.lcm b : ℝ) ≤ (a : ℝ) * (b : ℝ)).trans
        (mul_le_mul hay hby (Nat.cast_nonneg b) hy)
    have hr := (hrem _ (Nat.lcm_dvd haP hbP)).trans hab
    rw [pow_two W]
    exact mul_le_mul (mul_le_mul (hw _ haP hay) (hw _ hbP hby) (abs_nonneg _) hW) hr
      (abs_nonneg _) (mul_nonneg hW hW)
  calc
    _ ≤ ∑ a ∈ D, ∑ b ∈ D, |w a| * |w b| * |s.rem (a.lcm b)| :=
      errSum_lambdaSquared_le_pairs s w
    _ = ∑ a ∈ S, ∑ b ∈ S, |w a| * |w b| * |s.rem (a.lcm b)| := by
      rw [← sum_filter_of_ne (p := fun d : ℕ => (d : ℝ) ≤ y)]
      · refine sum_congr rfl fun a _ => ?_
        symm
        apply sum_filter_of_ne
        intro b hb hwb
        by_contra! hby
        exact hwb (by simp [hcut b (Nat.dvd_of_mem_divisors hb) hby])
      · intro a ha hwa
        by_contra! hay
        exact hwa (by simp [hcut a (Nat.dvd_of_mem_divisors ha) hay])
    _ ≤ ∑ _a ∈ S, ∑ _b ∈ S, W ^ 2 * y ^ 2 :=
      sum_le_sum fun a ha => sum_le_sum fun b hb => hbound a b ha hb
    _ = (S.card : ℝ) ^ 2 * (W ^ 2 * y ^ 2) := by
      simp only [sum_const, nsmul_eq_mul]
      ring
    _ ≤ y ^ 4 * W ^ 2 := by
      calc
        _ ≤ y ^ 2 * (W ^ 2 * y ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (by positivity)
        _ = _ := by ring

#print axioms errSum_lambdaSquared_le

end Erdos1052Rough
