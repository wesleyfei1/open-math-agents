import ActualMixedLoss
import PurePrefixBridge

/-! The formal interface between unitary perfection and the finite tree. -/
namespace Erdos1052ForestTransfer
open Finset Erdos1052Pure

theorem unitary_lowerHead {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 42 ≤ n.factorization 2) (ht : repeatMass n ≤ 1/10^13)
    (D : ℕ → ℕ) : LowerHead D (Erdos1052Four.ordinary n) := by
  intro B _ F hN hF
  let H := Erdos1052Prefix.headOrdinary n B
  let M := 4*repeatMass n/(1-repeatMass n)
  have hM := actual_mixed_loss hn B (show repeatMass n < 1 by linarith)
  have hO := unitary_outside_inverse_lower hn D F hN hF M hM
  have hS : H ⊆ Erdos1052LeafWeights.ordinary n := by
    rw [ordinary_eq_four_model]
    exact filter_subset _ _
  have eq : outerInverse (Erdos1052LeafWeights.ordinary n \ H) =
      ∏ p ∈ Erdos1052Prefix.outside n B, Erdos1052Prefix.inverseFactor p := by
    rw [outside_eq_sdiff]; rfl
  rw [← eq] at hO
  have result := deficit_transfer hn hS hO
  change 1 - prefixAbundance H/2 < outsideCap D B F + 1/10^12
  dsimp only [M] at result
  linarith only [result,small_loss ha ht]

theorem repeat_mass_gt_of_tree {D : ℕ → ℕ} (tree : Checked D 2 [] 1)
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 42 ≤ n.factorization 2) :
    (1:ℚ)/10^13 < repeatMass n := by
  by_contra! ht
  exact checked_root_impossible tree (unitary_oddPrimes n)
    (unitary_prefixShape hn (repeated_large_of_tiny hn ht))
    (unitary_upperHead hn) (unitary_lowerHead hn ha ht D)

#print axioms repeat_mass_gt_of_tree
end Erdos1052ForestTransfer
