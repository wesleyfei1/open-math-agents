import SubpowerMass
import UniformRepeat

/-! Unconditional concentration of repeated-prime reciprocal mass. -/
namespace Erdos1052ForestTransfer
open Finset Erdos1052LeafWeights

theorem repeated_mass_in_every_power (d : ℕ) (hd : 1 ≤ d) :
    ∃ A : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → A ≤ n.factorization 2 →
      (1:ℚ)/10^15 < ∑ r ∈ (repeated n).filter (fun r => r^d ≤ n.factorization 2+1),(1:ℚ)/r :=
  subpower_mass_of_tree Erdos1052Pure.checked_certificate d hd

theorem finite_small_mass_in_power (d : ℕ) (hd : 1 ≤ d) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
      (∑ r ∈ (repeated n).filter (fun r => r^d ≤ n.factorization 2+1),(1:ℚ)/r) ≤ 1/10^15}.Finite := by
  obtain ⟨A,hA⟩ := repeated_mass_in_every_power d hd
  refine ((Set.finite_Iic (A+2)).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k).subset ?_
  intro n h
  obtain ⟨hn,ht⟩ := h
  have ha : n.factorization 2 < A := by
    by_contra! hh
    exact (not_lt_of_ge ht) (hA n hn hh)
  have hc := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
  rw [← Nat.factorization_def n Nat.prime_two] at hc
  exact Set.mem_biUnion (x := n.primeFactors.card) (by exact show n.primeFactors.card ≤ A+2 by omega)
    ⟨hn,rfl⟩

#print axioms repeated_mass_in_every_power
#print axioms finite_small_mass_in_power
end Erdos1052ForestTransfer
