import SelbergDenominator
import GridCharge
import RoughDyadic

/-! The weighted grid fits the actual dyadic residue sieve when both
components fit the divisor cutoff and the second fits the two-class cutoff. -/

namespace Erdos1052Selberg

open Finset Erdos1052Rough

theorem roughPairs_le_actual_denominator (M X L y U V : ℕ) (S : Finset ℕ)
    (hEven : 2 ∣ M) (hU : U^2 ≤ y) (hV : V ≤ U) (hL : V ≤ L) :
    (∑ z ∈ roughPairs M U V S, (z.1:ℝ)⁻¹ * (z.2:ℝ)⁻¹) ≤
      denominator (dyadicBoundingSieve M S L X y hEven) y := by
  apply grid_le_denominator (L := L)
  · rintro ⟨u,v⟩ hz
    exact ((mem_roughProgression.mp (mem_roughPairs.mp hz).2.1).2.1).trans hL
  · rintro ⟨u,v⟩ hz
    obtain ⟨hu,hv,hcop⟩ := mem_roughPairs.mp hz
    have hu' := mem_roughProgression.mp hu
    have hv' := mem_roughProgression.mp hv
    have hy : u * v ≤ y := (Nat.mul_le_mul hu'.2.1 (hv'.2.1.trans hV)).trans (by
      simpa only [pow_two] using hU)
    have hsq : Squarefree (u * v) := (Nat.squarefree_mul hcop).mpr ⟨hu'.2.2.2.1,hv'.2.2.2.1⟩
    change u * v ∣ dyadicModulus M S y ∧ u * v ≤ y
    refine ⟨?_,hy⟩
    calc
      u*v = ∏ q ∈ (u*v).primeFactors, q := (Nat.prod_primeFactors_of_squarefree hsq).symm
      _ ∣ dyadicModulus M S y := by
        unfold dyadicModulus
        apply prod_dvd_prod_of_subset
        intro q hq
        obtain ⟨hqP,hqd,_⟩ := Nat.mem_primeFactors.mp hq
        have eligible {a T : ℕ} (ha : a ∈ roughProgression M T S) (hd : q ∣ a) :
            ¬q ∣ M ∧ q ∉ S := ⟨
          hqP.coprime_iff_not_dvd.mp ((coprime_of_mem_roughProgression ha).of_dvd_left hd),
          fun hqS => (mem_roughProgression.mp ha).2.2.2.2 q hqS hd⟩
        have ⟨hqM,hqS⟩ := (hqP.dvd_mul.mp hqd).elim (eligible hu) (eligible hv)
        exact mem_eligiblePrimes.mpr ⟨
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hqd).trans hy,hqP,hqM,hqS⟩
  · intro q hqp _
    have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast hqp.ne_zero
    rw [nu_prime_dyadicBoundingSieve _ _ _ _ _ _ hqp, ← mul_div_assoc,
      mul_div_cancel_left₀ _ hq0]

theorem eventually_actual_denominator_ge (M : ℕ) (hM : 0 < M)
    (hWheel : ∀ p : ℕ, p.Prime → p ≤ 100 → p ∣ M) (hEven : 2 ∣ M) :
    ∃ N : ℕ, ∀ U ≥ N, ∀ V ≥ N, ∀ (S : Finset ℕ) (X L y : ℕ),
      (∀ p ∈ S, 0 < p) → (∑ p ∈ S, (p:ℝ)⁻¹) ≤ 1/100 →
      U^2 ≤ y → V ≤ U → V ≤ L →
      Real.log U * Real.log V / (4 * (M:ℝ)^2) ≤
        denominator (dyadicBoundingSieve M S L X y hEven) y := by
  obtain ⟨N,hN⟩ := eventually_roughPairs_mass M hM hWheel
  refine ⟨N, ?_⟩
  intro U hU V hV S X L y hS hs hUy hVU hVL
  exact (hN U hU V hV S hS hs).trans
    (roughPairs_le_actual_denominator M X L y U V S hEven hUy hVU hVL)

#print axioms eventually_actual_denominator_ge

end Erdos1052Selberg
