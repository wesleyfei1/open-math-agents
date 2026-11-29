import FourSmall
import ResidueResult

/-! The combined restriction on unitary perfect numbers with at most four
odd prime factors of exponent one. -/
namespace Erdos1052Four

theorem four_case_of_at_most_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (hcard : (ordinary n).card ≤ 4) :
    ordinary n = head ∧ 4 ∣ n.factorization 2 ∧
      n.factorization 11 = 2 ∧ 2 ≤ n.factorization 61 :=
  four_case_constraints Erdos1052Residue.ordinary_ne_head_of_large_two_mod_four hn ha hcard

theorem five_le_ordinary_of_not_four_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (h4 : ¬4 ∣ n.factorization 2) :
    5 ≤ (ordinary n).card := by
  by_contra! h
  exact h4 (four_case_of_at_most_four hn ha (by omega)).2.1

#print axioms four_case_of_at_most_four
#print axioms five_le_ordinary_of_not_four_dvd

end Erdos1052Four
