import ActualGrid
import DyadicLeafSieve
import ShellScale
import DyadicMass

/-! The reciprocal mass of shifted primes in a shell and in an annulus.
The exceptional prime set can change with the annulus. -/
namespace Erdos1052Selberg
open Finset Erdos1052Rough

theorem eventually_shifted_shell (M : ℕ) (hM : 0 < M)
    (hWheel : ∀ q : ℕ, q.Prime → q ≤ 100 → q ∣ M) :
    ∃ N : ℕ, ∀ l ≥ N, ∀ j ≥ l, ∀ R T : Finset ℕ,
      (∀ q ∈ R, 0 < q) → (∑ q ∈ R, (q:ℝ)⁻¹) ≤ 1/100 →
      (∀ p ∈ T, p.Prime ∧ 2^j ≤ p ∧ p < 2^(j+1) ∧
        ∀ q, q.Prime → q ≤ 2^l → q ∣ p+1 → q ∣ M ∨ q ∈ R) →
      (∑ p ∈ T,(1:ℝ)/p) ≤ shellConstant M / ((j:ℝ)*(min l j:ℕ)) + (3/4:ℝ)^j := by
  have hEven := hWheel 2 Nat.prime_two (by decide)
  obtain ⟨N,hN⟩ := eventually_actual_denominator_ge M hM hWheel hEven
  refine ⟨64+32*(N+1),?_⟩
  intro l hl j hlj R T hR mass spec
  let U := shellWidth j
  let V := secondWidth l j
  let y := U^2
  have vlow : N ≤ V := secondWidth_large (by omega) hlj
  have vu : V ≤ U := secondWidth_le_first .. 
  have den := hN U (vlow.trans vu) V vlow R (2^j) (2^l) y hR mass le_rfl vu (secondWidth_le_cut ..)
  have hx : 2 ≤ 2^j := by
    have j1 : 1 ≤ j := by omega
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<2) j1
  have hy : 1 ≤ y := by
    apply Nat.one_le_iff_ne_zero.mpr
    dsimp [y,U,shellWidth]
    positivity
  have count := card_dyadic_leaf_le_at_cutoff M R (2^l) (2^j) y hEven hy
    (cutoff_lt_dyadic_start hx (shellWidth_sq_cut j)) T (fun p hp => by
      obtain ⟨pr,lo,hi,sh⟩ := spec p hp
      exact ⟨pr,lo,by simpa only [pow_succ,Nat.mul_comm] using hi,sh⟩)
  apply shell_mass_from_card hM (by omega) hlj (fun p hp => (spec p hp).2.1) den
  simpa only [dyadicDenominator,y,U,Nat.cast_pow,Nat.cast_ofNat] using count

theorem eventually_shifted_annulus (M : ℕ) (hM : 0 < M)
    (hWheel : ∀ q : ℕ, q.Prime → q ≤ 100 → q ∣ M) :
    ∃ N : ℕ, ∀ l ≥ N, ∀ (J : ℕ) (R T : Finset ℕ),
      (∀ q ∈ R, 0 < q) → (∑ q ∈ R, (q:ℝ)⁻¹) ≤ 1/100 →
      (∀ p ∈ T, p.Prime ∧ 2^l ≤ p ∧ p ≤ 2^J ∧
        ∀ q, q.Prime → q ≤ 2^l → q ∣ p+1 → q ∣ M ∨ q ∈ R) →
      (∑ p ∈ T,(1:ℝ)/p) ≤ shellConstant M * (1+Real.log J) / l + 16/(l:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_shifted_shell M hM hWheel
  refine ⟨N+1,?_⟩
  intro l hl J R T hR mass spec
  have hC : 0 ≤ shellConstant M := by unfold shellConstant; positivity
  have S := Erdos1052Dyadic.sum_shell_mass_absorb T id (fun p => (1:ℝ)/p)
    (show 0<l by omega) hC (by norm_num : 0≤(1:ℝ)) (by norm_num : 0≤(3/4:ℝ))
    (by norm_num : (3/4:ℝ)<1) (fun p hp => ⟨(spec p hp).2.1,(spec p hp).2.2.1⟩)
  have shell (j) (hj : j ∈ Icc l J) := hN l (by omega) j (mem_Icc.mp hj).1 R
    (Erdos1052Dyadic.shell T id j) hR mass (fun p hp => by
      obtain ⟨ht,hlo,hhi⟩ := mem_filter.mp hp
      exact ⟨(spec p ht).1,hlo,hhi,(spec p ht).2.2.2⟩)
  apply (S (fun j hj => by simpa only [one_mul] using shell j hj)).trans
  rw [add_div]
  norm_num

#print axioms eventually_shifted_shell
#print axioms eventually_shifted_annulus
end Erdos1052Selberg
