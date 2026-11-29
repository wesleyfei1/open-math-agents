import RoughCRT
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic

namespace Erdos1052Rough

open Finset

/-- The product of the sieve primes for which an input hits a forbidden class. -/
noncomputable def hitProduct (bad : (q : ℕ) → Finset (ZMod q)) (P m : ℕ) : ℕ :=
  ∏ q ∈ P.primeFactors.filter (fun q => (m : ZMod q) ∈ bad q), q

theorem hitProduct_dvd (bad : (q : ℕ) → Finset (ZMod q)) {P : ℕ} (hP : Squarefree P)
    (m : ℕ) : hitProduct bad P m ∣ P := by
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hP]
  exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

private theorem primeFactors_hitProduct (bad : (q : ℕ) → Finset (ZMod q)) (P m : ℕ) :
    (hitProduct bad P m).primeFactors = P.primeFactors.filter (fun q => (m : ZMod q) ∈ bad q) :=
  Nat.primeFactors_prod fun _ hq => Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1

theorem dvd_hitProduct_iff (bad : (q : ℕ) → Finset (ZMod q)) {P d : ℕ} (hP : Squarefree P)
    (hd : d ∣ P) (m : ℕ) :
    d ∣ hitProduct bad P m ↔ ∀ q ∈ d.primeFactors, (m : ZMod q) ∈ bad q := by
  have hds := hP.squarefree_of_dvd hd
  have hhit : hitProduct bad P m ≠ 0 := ne_zero_of_dvd_ne_zero hP.ne_zero (hitProduct_dvd bad hP m)
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hds,
    Nat.prod_primeFactors_dvd_iff hhit, primeFactors_hitProduct]
  exact ⟨fun h q hq => (mem_filter.mp (h hq)).2,
    fun h q hq => mem_filter.mpr ⟨Nat.primeFactors_mono hd hP.ne_zero hq, h q hq⟩⟩

/-- The finite sample after excluding every local bad class. -/
noncomputable def residueSurvivors (bad : (q : ℕ) → Finset (ZMod q)) (L X P : ℕ) : Finset ℕ := by
  classical
  exact (Ico L (L + X)).filter (fun m => ∀ q ∈ P.primeFactors, (m : ZMod q) ∉ bad q)

@[simp]
theorem mem_residueSurvivors {bad : (q : ℕ) → Finset (ZMod q)} {L X P m : ℕ} :
    m ∈ residueSurvivors bad L X P ↔
      (L ≤ m ∧ m < L + X) ∧ ∀ q ∈ P.primeFactors, (m : ZMod q) ∉ bad q := by
  classical
  simp only [residueSurvivors, mem_filter, mem_Ico]

/-- Density on squarefree moduli, extended multiplicatively. -/
noncomputable def residueDensity (bad : (q : ℕ) → Finset (ZMod q)) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun q => (bad q).card / (q : ℝ))

theorem residueDensity_prime (bad : (q : ℕ) → Finset (ZMod q)) {q : ℕ} (hq : q.Prime) :
    residueDensity bad q = (bad q).card / (q : ℝ) := by
  rw [residueDensity, ArithmeticFunction.prodPrimeFactors_apply hq.ne_zero,
    hq.primeFactors, prod_singleton]

theorem residueDensity_squarefree (bad : (q : ℕ) → Finset (ZMod q)) {d : ℕ} (hd : Squarefree d) :
    residueDensity bad d = (∏ q ∈ d.primeFactors, (bad q).card : ℕ) / (d : ℝ) := by
  rw [residueDensity, ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero,
    prod_div_distrib, Nat.cast_prod, ← Nat.cast_prod (f := fun q : ℕ => q),
    Nat.prod_primeFactors_of_squarefree hd]

/-- The multiset of hit products is recorded by its support and by the size
of each fibre. This preserves counts when different inputs hit the same primes. -/
noncomputable def residueBoundingSieve (bad : (q : ℕ) → Finset (ZMod q)) (L X P : ℕ)
    (hP : Squarefree P) (hPos : ∀ q, q.Prime → q ∣ P → 0 < (bad q).card)
    (hProper : ∀ q, q.Prime → q ∣ P → (bad q).card < q) : BoundingSieve where
  support := (Ico L (L + X)).image (hitProduct bad P)
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fun r => ((Ico L (L + X)).filter (fun m => hitProduct bad P m = r)).card
  weights_nonneg := fun _ => Nat.cast_nonneg _
  totalMass := X
  nu := residueDensity bad
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro q hq hqd
    rw [residueDensity_prime bad hq]
    exact div_pos (by exact_mod_cast hPos q hq hqd) (by exact_mod_cast hq.pos)
  nu_lt_one_of_prime := by
    intro q hq hqd
    rw [residueDensity_prime bad hq, div_lt_one (by exact_mod_cast hq.pos)]
    exact_mod_cast hProper q hq hqd

section Model

variable (bad : (q : ℕ) → Finset (ZMod q)) (L X P : ℕ) (hP : Squarefree P)
variable (hPos : ∀ q, q.Prime → q ∣ P → 0 < (bad q).card)
variable (hProper : ∀ q, q.Prime → q ∣ P → (bad q).card < q)
local notation "s" => residueBoundingSieve bad L X P hP hPos hProper

private theorem sum_weights_comp (f : ℕ → ℝ) :
    (∑ r ∈ (s).support, (s).weights r * f r) =
      ∑ m ∈ Ico L (L + X), f (hitProduct bad P m) := by
  simpa only [residueBoundingSieve, sum_const, nsmul_eq_mul] using
    (sum_fiberwise_of_maps_to' (fun _ hm => mem_image_of_mem (hitProduct bad P) hm) f :
      (∑ r ∈ (Ico L (L + X)).image (hitProduct bad P),
        ∑ m ∈ Ico L (L + X) with hitProduct bad P m = r, f r) = _)

theorem residueBoundingSieve_multSum (d : ℕ) :
    (s).multSum d =
      (((Ico L (L + X)).filter (fun m => d ∣ hitProduct bad P m)).card : ℝ) := by
  have h := sum_weights_comp bad L X P hP hPos hProper (fun r => if d ∣ r then 1 else 0)
  simpa only [BoundingSieve.multSum, mul_ite, mul_one, mul_zero, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one] using h

theorem card_eq_siftedSum :
    ((residueSurvivors bad L X P).card : ℝ) = (s).siftedSum := by
  classical
  have h := sum_weights_comp bad L X P hP hPos hProper (fun r => if P.Coprime r then 1 else 0)
  have hcop (m : ℕ) : P.Coprime (hitProduct bad P m) ↔
      ∀ q ∈ P.primeFactors, (m : ZMod q) ∉ bad q := by
    have hdiv := hitProduct_dvd bad hP m
    have hne := ne_zero_of_dvd_ne_zero hP.ne_zero hdiv
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_right hdiv]
    have heq : hitProduct bad P m = 1 ↔ (hitProduct bad P m).primeFactors = ∅ := by
      rw [Nat.primeFactors_eq_empty, or_iff_right hne]
    rw [heq, primeFactors_hitProduct]
    exact filter_eq_empty_iff
  rw [BoundingSieve.siftedSum]
  change _ = ∑ r ∈ (s).support, if P.Coprime r then (s).weights r else 0
  simpa only [mul_ite, mul_one, mul_zero, hcop, residueSurvivors, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one] using h.symm

include hP hPos in
theorem inv_le_residueDensity_of_dvd {d : ℕ} (hd : d ∣ P) :
    1 / (d : ℝ) ≤ residueDensity bad d := by
  have hds := hP.squarefree_of_dvd hd
  rw [residueDensity_squarefree bad hds]
  have hprod : 1 ≤ ∏ q ∈ d.primeFactors, (bad q).card := by
    apply one_le_prod
    intro q hq
    exact hPos q (Nat.prime_of_mem_primeFactors hq) ((Nat.dvd_of_mem_primeFactors hq).trans hd)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hprod) (Nat.cast_nonneg d)

end Model

#print axioms residueBoundingSieve_multSum
#print axioms card_eq_siftedSum
#print axioms inv_le_residueDensity_of_dvd

end Erdos1052Rough
