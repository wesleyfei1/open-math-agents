import PureTransfer
import PureNumerics
import MassConsequences

/-! A positive lower bound for the sum of reciprocals of repeated odd
prime bases in any unitary perfect number of large binary exponent. -/
namespace Erdos1052ForestTransfer
open Finset Erdos1052LeafWeights

/-- The binary exponent and the two finite cutoff parameters are absolute. -/
theorem repeat_mass_gt {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 42 ≤ n.factorization 2) :
    (1:ℚ)/10^13 < repeatMass n :=
  repeat_mass_gt_of_tree Erdos1052Pure.checked_certificate hn ha

theorem finite_small_repeat_mass :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ repeatMass n ≤ 1/10^13}.Finite :=
  finite_small_repeat_mass_of_bound (fun _ => repeat_mass_gt)

theorem exists_small_repeated {n K : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 42 ≤ n.factorization 2) (hk : (repeated n).card ≤ K) :
    ∃ r ∈ repeated n, r < 10^13*K :=
  exists_small_repeated_of_bound (fun _ => repeat_mass_gt) hn ha hk

#print axioms repeat_mass_gt
#print axioms finite_small_repeat_mass
#print axioms exists_small_repeated
end Erdos1052ForestTransfer
