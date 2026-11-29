import RoughSieve
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Erdos1052Rough

open Finset

/-- The sieve tests all primes through the cutoff except the supplied
prime factors of the fixed product or of the small repeated part. -/
def eligiblePrimes (M : ℕ) (S : Finset ℕ) (y : ℕ) : Finset ℕ :=
  (range (y + 1)).filter (fun q => q.Prime ∧ ¬q ∣ M ∧ q ∉ S)

@[simp]
theorem mem_eligiblePrimes {M q y : ℕ} {S : Finset ℕ} :
    q ∈ eligiblePrimes M S y ↔ q ≤ y ∧ q.Prime ∧ ¬q ∣ M ∧ q ∉ S := by
  simp [eligiblePrimes]

def dyadicModulus (M : ℕ) (S : Finset ℕ) (y : ℕ) : ℕ :=
  ∏ q ∈ eligiblePrimes M S y, q

theorem dyadicModulus_squarefree (M : ℕ) (S : Finset ℕ) (y : ℕ) :
    Squarefree (dyadicModulus M S y) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro q hq r hr hne
    change IsRelPrime q r
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (mem_eligiblePrimes.mp hq).2.1
      (mem_eligiblePrimes.mp hr).2.1).mpr hne
  · intro q hq
    exact (mem_eligiblePrimes.mp hq).2.1.squarefree

@[simp]
theorem primeFactors_dyadicModulus (M : ℕ) (S : Finset ℕ) (y : ℕ) :
    (dyadicModulus M S y).primeFactors = eligiblePrimes M S y :=
  Nat.primeFactors_prod fun _q hq => (mem_eligiblePrimes.mp hq).2.1

/-- At every eligible prime exclude zero. Through L also exclude -1. -/
def dyadicBad (L q : ℕ) : Finset (ZMod q) :=
  if q ≤ L then {0, -1} else {0}

@[simp]
theorem mem_dyadicBad {L q : ℕ} {z : ZMod q} :
    z ∈ dyadicBad L q ↔ z = 0 ∨ (q ≤ L ∧ z = -1) := by
  by_cases hq : q ≤ L <;> simp [dyadicBad, hq]

theorem card_dyadicBad {q : ℕ} (L : ℕ) (hq : q.Prime) :
    (dyadicBad L q).card = if q ≤ L then 2 else 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h01 : (0 : ZMod q) ≠ -1 := by simp
  by_cases h : q ≤ L <;> simp [dyadicBad, h, Finset.card_pair h01]

private theorem card_dyadicBad_pos {M : ℕ} (S : Finset ℕ) (L y : ℕ)
    (q : ℕ) (hq : q.Prime) (_ : q ∣ dyadicModulus M S y) : 0 < (dyadicBad L q).card := by
  rw [card_dyadicBad L hq]
  split <;> decide

private theorem card_dyadicBad_lt {M : ℕ} (hM : 2 ∣ M) (S : Finset ℕ) (L y : ℕ)
    (q : ℕ) (hq : q.Prime) (hqd : q ∣ dyadicModulus M S y) : (dyadicBad L q).card < q := by
  have hm : q ∈ eligiblePrimes M S y := by
    rw [← primeFactors_dyadicModulus]
    exact Nat.mem_primeFactors.mpr ⟨hq, hqd, (dyadicModulus_squarefree M S y).ne_zero⟩
  have hne : q ≠ 2 := fun heq => (mem_eligiblePrimes.mp hm).2.2.1 (heq ▸ hM)
  have hlarge := hq.two_le
  rw [card_dyadicBad L hq]
  split <;> omega

/-- Residue-counting model of the dyadic sample [X, 2X). -/
noncomputable def dyadicBoundingSieve (M : ℕ) (S : Finset ℕ) (L X y : ℕ) (hM : 2 ∣ M) :
    BoundingSieve :=
  residueBoundingSieve (dyadicBad L) X X (dyadicModulus M S y)
    (dyadicModulus_squarefree M S y) (card_dyadicBad_pos S L y) (card_dyadicBad_lt hM S L y)

theorem nu_prime_dyadicBoundingSieve (M : ℕ) (S : Finset ℕ) (L X y : ℕ) (hM : 2 ∣ M)
    {q : ℕ} (hq : q.Prime) :
    (dyadicBoundingSieve M S L X y hM).nu q = (if q ≤ L then 2 else 1) / (q : ℝ) := by
  change residueDensity (dyadicBad L) q = _
  rw [residueDensity_prime _ hq, card_dyadicBad L hq]
  split <;> simp

theorem subset_dyadic_residueSurvivors {M L X y : ℕ} (S T : Finset ℕ) (hy : y < X)
    (hT : ∀ p ∈ T, p.Prime ∧ X ≤ p ∧ p < 2 * X ∧
      ∀ q, q.Prime → q ≤ L → q ∣ p + 1 → q ∣ M ∨ q ∈ S) :
    T ⊆ residueSurvivors (dyadicBad L) X X (dyadicModulus M S y) := by
  intro p hp
  obtain ⟨hpp, hpX, hp2X, hshift⟩ := hT p hp
  refine mem_residueSurvivors.mpr ⟨⟨hpX, by omega⟩, ?_⟩
  intro q hq
  rw [primeFactors_dyadicModulus] at hq
  obtain ⟨hqy, hqp, hqM, hqS⟩ := mem_eligiblePrimes.mp hq
  rw [mem_dyadicBad]
  rintro (hz | ⟨hqL, hz⟩)
  · have hd := (ZMod.natCast_eq_zero_iff p q).mp hz
    have hqp' := (Nat.prime_dvd_prime_iff_eq hqp hpp).mp hd
    omega
  · have hd : q ∣ p + 1 := (ZMod.natCast_eq_zero_iff (p + 1) q).mp (by simp [hz])
    exact (hshift q hqp hqL hd).elim hqM hqS

/-- The natural cutoff can be specified without taking a real floor. -/
theorem cutoff_lt_dyadic_start {X y : ℕ} (hX : 2 ≤ X) (hy : y ^ 12 ≤ X) : y < X := by
  by_cases h : y < 2
  · omega
  have h2 : 2 ≤ y := by omega
  have hp : y ^ 2 ≤ y ^ 12 := Nat.pow_le_pow_right (by omega) (by decide)
  have hm := Nat.mul_le_mul_left y h2
  rw [pow_two] at hp
  omega

theorem cutoff_pow_six_le {X y : ℕ} (hy : y ^ 12 ≤ X) :
    (y : ℝ) ^ 6 ≤ Real.sqrt (X : ℝ) := by
  have hx : (y : ℝ) ^ 12 ≤ (X : ℝ) := by exact_mod_cast hy
  apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg X)).mpr
  simpa only [← pow_mul] using hx

noncomputable def powerCutoff (X : ℕ) : ℕ := ⌊(X : ℝ) ^ (1 / 12 : ℝ)⌋₊

theorem one_le_powerCutoff {X : ℕ} (hX : 1 ≤ X) : 1 ≤ powerCutoff X := by
  have hx : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  exact Nat.le_floor (by simpa using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 12))

theorem powerCutoff_pow_le (X : ℕ) : powerCutoff X ^ 12 ≤ X := by
  have hLe : (powerCutoff X : ℝ) ≤ (X : ℝ) ^ (1 / 12 : ℝ) := Nat.floor_le (by positivity)
  have hPow : ((X : ℝ) ^ (1 / 12 : ℝ)) ^ (12 : ℕ) = X := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
    norm_num
  have h := (pow_le_pow_left₀ (Nat.cast_nonneg _) hLe 12).trans_eq hPow
  exact_mod_cast h

end Erdos1052Rough
