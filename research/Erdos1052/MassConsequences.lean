import ForestTransfer

/-! Finiteness and bounded-base consequences of a uniform reciprocal bound. -/
namespace Erdos1052ForestTransfer
open Finset Erdos1052LeafWeights

/-- Only finitely many unitary perfect numbers have such small repeated mass. -/
theorem finite_small_repeat_mass_of_bound (large : ∀ n, Erdos1052.IsUnitaryPerfect n → 42 ≤ n.factorization 2 → (1:ℚ)/10^13 < repeatMass n) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ repeatMass n ≤ 1/10^13}.Finite := by
  refine ((Set.finite_Iic 43).biUnion fun k _ => OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k).subset ?_
  intro n h
  obtain ⟨hn,ht⟩ := h
  have ha : n.factorization 2 < 42 := by
    by_contra! hh
    exact (not_lt_of_ge ht) (large n hn hh)
  have hc := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
  rw [← Nat.factorization_def n Nat.prime_two] at hc
  exact Set.mem_biUnion (x := n.primeFactors.card) (by exact show n.primeFactors.card ≤ 43 by omega)
    ⟨hn,rfl⟩

/-- Boundedly many repeated odd bases force one in a fixed finite interval. -/
theorem exists_small_repeated_of_bound (large : ∀ n, Erdos1052.IsUnitaryPerfect n → 42 ≤ n.factorization 2 → (1:ℚ)/10^13 < repeatMass n) {n K : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 42 ≤ n.factorization 2) (hk : (repeated n).card ≤ K) :
    ∃ r ∈ repeated n, r < 10^13*K := by
  have ht := large n hn ha
  by_contra! h
  have kp : 0 < K := by
    by_contra! hk'
    have he : repeated n = ∅ := card_eq_zero.mp (by omega)
    norm_num [repeatMass,he] at ht
  have kd : (0:ℚ) < K := by exact_mod_cast kp
  have pt (r : ℕ) (hr : r ∈ repeated n) : (1:ℚ)/r ≤ 1/(10^13*(K:ℚ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast h r hr
  have hs := sum_le_sum (s := repeated n) pt
  rw [sum_const, nsmul_eq_mul] at hs
  change 1 / 10^13 < ∑ r ∈ repeated n, (1:ℚ)/r at ht
  have cardK : ((repeated n).card:ℚ) ≤ K := by exact_mod_cast hk
  have ub : ((repeated n).card:ℚ) * (1/(10^13*(K:ℚ))) ≤ K * (1/(10^13*(K:ℚ))) :=
    mul_le_mul_of_nonneg_right cardK (by positivity)
  have eq : (K:ℚ) * (1/(10^13*(K:ℚ))) = 1/10^13 := by field_simp
  linarith only [ht, hs, ub, eq]

#print axioms finite_small_repeat_mass_of_bound
#print axioms exists_small_repeated_of_bound
end Erdos1052ForestTransfer
