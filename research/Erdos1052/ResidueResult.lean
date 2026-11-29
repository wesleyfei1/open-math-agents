import ResidueExclusion
import ResidueNumerics

/-! Kernel-checked exclusion for the binary exponent equal to two modulo four. -/

namespace Erdos1052Residue

open Erdos1052Four

theorem ordinary_ne_head_of_large_two_mod_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 22 ≤ n.factorization 2) (ha4 : n.factorization 2 % 4 = 2) :
    ordinary n ≠ head :=
  ordinary_ne_head_of_large_two_mod_four_of_computation hn ha ha4 head_computation

#print axioms ordinary_ne_head_of_large_two_mod_four

end Erdos1052Residue
