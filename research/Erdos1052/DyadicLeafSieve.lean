import RoughDyadic
import OptimalSelberg

/-! Selberg upper bound for the primes in a dyadic interval whose shifted
prime factors through the roughness cutoff all belong to a prescribed set. -/
namespace Erdos1052Rough

open Finset

noncomputable def dyadicDenominator (M : ℕ) (S : Finset ℕ) (L X y : ℕ) (hM : 2 ∣ M) : ℝ :=
  Erdos1052Selberg.denominator (dyadicBoundingSieve M S L X y hM) y

theorem dyadicDenominator_pos (M : ℕ) (S : Finset ℕ) (L X y : ℕ) (hM : 2 ∣ M)
    (hy : 1 ≤ y) :
    0 < dyadicDenominator M S L X y hM :=
  Erdos1052Selberg.denominator_pos _ hy

/-- The local contribution to the Selberg denominator is 2/(q-2)
through L and 1/(q-1) above L. -/
theorem dyadicSelbergTerms_prime (M : ℕ) (S : Finset ℕ) (L X y : ℕ) (hM : 2 ∣ M)
    {q : ℕ} (hq : q ∈ eligiblePrimes M S y) :
    (dyadicBoundingSieve M S L X y hM).selbergTerms q =
      if q ≤ L then 2 / ((q : ℝ) - 2) else 1 / ((q : ℝ) - 1) := by
  obtain ⟨_, hprime, hqM, _⟩ := mem_eligiblePrimes.mp hq
  have hq2 : 2 < q := lt_of_le_of_ne hprime.two_le (fun heq => hqM (heq ▸ hM))
  have hr : (2 : ℝ) < q := by exact_mod_cast hq2
  rw [BoundingSieve.selbergTerms_apply, hprime.primeFactors, prod_singleton,
    nu_prime_dyadicBoundingSieve M S L X y hM hprime]
  split_ifs <;> field_simp

theorem dyadicSelbergTerms_of_dvd (M : ℕ) (S : Finset ℕ) (L X y : ℕ) (hM : 2 ∣ M)
    {d : ℕ} (hd : d ∣ dyadicModulus M S y) :
    (dyadicBoundingSieve M S L X y hM).selbergTerms d =
      ∏ q ∈ d.primeFactors, if q ≤ L then 2 / ((q : ℝ) - 2) else 1 / ((q : ℝ) - 1) := by
  let s := dyadicBoundingSieve M S L X y hM
  have hP := dyadicModulus_squarefree M S y
  calc
    _ = ∏ q ∈ d.primeFactors, s.selbergTerms q := by
      rw [← s.selbergTerms_isMultiplicative.map_prod_of_subset_primeFactors _ _ subset_rfl,
        Nat.prod_primeFactors_of_squarefree (hP.squarefree_of_dvd hd)]
    _ = _ := by
      refine prod_congr rfl fun q hq => dyadicSelbergTerms_prime M S L X y hM ?_
      rw [← primeFactors_dyadicModulus]
      exact Nat.primeFactors_mono hd hP.ne_zero hq

theorem card_dyadic_leaf_le_at_cutoff (M : ℕ) (S : Finset ℕ) (L X y : ℕ) (hM : 2 ∣ M)
    (hy : 1 ≤ y) (hyX : y < X) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ X ≤ p ∧ p < 2 * X ∧
      ∀ q, q.Prime → q ≤ L → q ∣ p + 1 → q ∣ M ∨ q ∈ S) :
    (T.card : ℝ) ≤ (X : ℝ) / dyadicDenominator M S L X y hM + (y : ℝ) ^ 6 := by
  let s := dyadicBoundingSieve M S L X y hM
  let w := Erdos1052Selberg.weights s y
  have h1 : w 1 = 1 := Erdos1052Selberg.weights_one s hy
  have hcut (d : ℕ) (_ : d ∣ s.prodPrimes) (hd : (y : ℝ) < (d : ℝ)) : w d = 0 :=
    Erdos1052Selberg.weights_zero (by exact_mod_cast hd)
  have hw (d : ℕ) (hd : d ∣ s.prodPrimes) (_ : (d : ℝ) ≤ (y : ℝ)) :
      |w d| ≤ 1 / s.nu d := Erdos1052Selberg.abs_weights_le hy hd
  have hmain := (Erdos1052Selberg.mainSum_weights s hy).le
  have hcard (q : ℕ) (hq : q.Prime) (_ : q ∣ s.prodPrimes) : (dyadicBad L q).card ≤ 2 := by
    rw [card_dyadicBad L hq]
    split <;> decide
  calc
    (T.card : ℝ) ≤ ((residueSurvivors (dyadicBad L) X X (dyadicModulus M S y)).card : ℝ) := by
      exact_mod_cast card_le_card (subset_dyadic_residueSurvivors S T hyX hT)
    _ ≤ _ :=
      card_residueSurvivors_le (dyadicBad L) X X _ (dyadicModulus_squarefree M S y)
        _ _ hcard w (Nat.cast_nonneg y) h1 hcut hw hmain

/-- A natural cutoff with y^12 ≤ X gives an error bounded by sqrt X. -/
theorem card_dyadic_leaf_le (M : ℕ) (S : Finset ℕ) (L X y : ℕ) (hM : 2 ∣ M)
    (hX : 2 ≤ X) (hy : 1 ≤ y) (hyX : y ^ 12 ≤ X) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ X ≤ p ∧ p < 2 * X ∧
      ∀ q, q.Prime → q ≤ L → q ∣ p + 1 → q ∣ M ∨ q ∈ S) :
    (T.card : ℝ) ≤ (X : ℝ) / dyadicDenominator M S L X y hM + Real.sqrt (X : ℝ) :=
  (card_dyadic_leaf_le_at_cutoff M S L X y hM hy (cutoff_lt_dyadic_start hX hyX) T hT).trans
    (add_le_add le_rfl (cutoff_pow_six_le hyX))

theorem card_dyadic_leaf_le_at_power (M : ℕ) (S : Finset ℕ) (L X : ℕ) (hM : 2 ∣ M)
    (hX : 2 ≤ X) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ X ≤ p ∧ p < 2 * X ∧
      ∀ q, q.Prime → q ≤ L → q ∣ p + 1 → q ∣ M ∨ q ∈ S) :
    (T.card : ℝ) ≤
      (X : ℝ) / dyadicDenominator M S L X (powerCutoff X) hM + Real.sqrt (X : ℝ) :=
  card_dyadic_leaf_le M S L X (powerCutoff X) hM hX (one_le_powerCutoff (by omega))
    (powerCutoff_pow_le X) T hT

#print axioms dyadicSelbergTerms_prime
#print axioms card_dyadic_leaf_le
#print axioms card_dyadic_leaf_le_at_power

end Erdos1052Rough
