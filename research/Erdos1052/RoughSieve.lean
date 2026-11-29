import RoughModel
import RoughInterval
import RoughError

namespace Erdos1052Rough

open Finset
open BoundingSieve

/-- The bad-class count for any squarefree modulus, even one outside a sieve. -/
theorem interval_bad_discrepancy (bad : (q : ℕ) → Finset (ZMod q)) (L X d : ℕ)
    (hd : Squarefree d) :
    |(((Ico L (L + X)).filter
          (fun m : ℕ => ∀ q ∈ d.primeFactors, (m : ZMod q) ∈ bad q)).card : ℝ) -
      residueDensity bad d * (X : ℝ)| ≤ (∏ q ∈ d.primeFactors, (bad q).card : ℕ) := by
  let : NeZero d := ⟨hd.ne_zero⟩
  have h := interval_count_discrepancy L X d (badClasses bad d)
  rw [card_badClasses bad d hd] at h
  have hfilter :
      (Ico L (L + X)).filter (fun m : ℕ => (m : ZMod d) ∈ badClasses bad d) =
      (Ico L (L + X)).filter (fun m : ℕ => ∀ q ∈ d.primeFactors, (m : ZMod q) ∈ bad q) := by
    ext m
    simp only [mem_filter, natCast_mem_badClasses]
  rw [hfilter] at h
  simpa only [residueDensity_squarefree bad hd] using h

section ResidueSieve

variable (bad : (q : ℕ) → Finset (ZMod q)) (L X P : ℕ) (hP : Squarefree P)
variable (hPos : ∀ q, q.Prime → q ∣ P → 0 < (bad q).card)
variable (hProper : ∀ q, q.Prime → q ∣ P → (bad q).card < q)
local notation "s" => residueBoundingSieve bad L X P hP hPos hProper

/-- Exact interval discrepancy for every divisor of the sieve modulus. -/
theorem residueBoundingSieve_abs_rem_le {d : ℕ} (hd : d ∣ P) :
    |(s).rem d| ≤ (∏ q ∈ d.primeFactors, (bad q).card : ℕ) := by
  have hfilter :
      (Ico L (L + X)).filter (fun m => d ∣ hitProduct bad P m) =
      (Ico L (L + X)).filter (fun m : ℕ => ∀ q ∈ d.primeFactors, (m : ZMod q) ∈ bad q) := by
    ext m
    simp only [mem_filter, dvd_hitProduct_iff bad hP hd]
  rw [BoundingSieve.rem, residueBoundingSieve_multSum, hfilter]
  exact interval_bad_discrepancy bad L X d (hP.squarefree_of_dvd hd)

/-- If each local forbidden set has size at most two, the remainder at
each divisor is bounded by the divisor itself. -/
theorem residueBoundingSieve_abs_rem_le_dvd
    (hsize : ∀ q, q.Prime → q ∣ P → (bad q).card ≤ 2) {d : ℕ} (hd : d ∣ P) :
    |(s).rem d| ≤ (d : ℝ) := by
  refine (residueBoundingSieve_abs_rem_le bad L X P hP hPos hProper hd).trans ?_
  have h : (∏ q ∈ d.primeFactors, (bad q).card) ≤ d := by
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree (hP.squarefree_of_dvd hd)]
    apply prod_le_prod' fun q hq => ?_
    have hp := Nat.prime_of_mem_primeFactors hq
    exact (hsize q hp ((Nat.dvd_of_mem_primeFactors hq).trans hd)).trans hp.two_le
  exact_mod_cast h

/-- Λ² gives the annular bound for weights controlled by the inverse
density. In particular the bound applies to the optimal Selberg weights. -/
theorem card_residueSurvivors_le
    (hsize : ∀ q, q.Prime → q ∣ P → (bad q).card ≤ 2)
    (w : ℕ → ℝ) {y G : ℝ} (hy : 0 ≤ y) (h1 : w 1 = 1)
    (hcut : ∀ d, d ∣ P → y < (d : ℝ) → w d = 0)
    (hw : ∀ d, d ∣ P → (d : ℝ) ≤ y → |w d| ≤ 1 / (s).nu d)
    (hmain : (s).mainSum (lambdaSquared w) ≤ 1 / G) :
    ((residueSurvivors bad L X P).card : ℝ) ≤ (X : ℝ) / G + y ^ 6 := by
  have hW (d : ℕ) (hd : d ∣ P) (hdy : (d : ℝ) ≤ y) : |w d| ≤ y := by
    refine (hw d hd hdy).trans ?_
    refine le_trans ?_ hdy
    have hd0 : (0 : ℝ) < d := by
      exact_mod_cast Nat.pos_of_ne_zero (hP.squarefree_of_dvd hd).ne_zero
    have hν : 1 / (d : ℝ) ≤ (s).nu d := inv_le_residueDensity_of_dvd bad P hP hPos hd
    have hi := one_div_le_one_div_of_le (by positivity : 0 < 1 / (d : ℝ)) hν
    simpa [one_div, inv_inv] using hi
  have herr := errSum_lambdaSquared_le (s) w hy hy hcut hW
    (fun _ hd => residueBoundingSieve_abs_rem_le_dvd bad L X P hP hPos hProper hsize hd)
  rw [card_eq_siftedSum bad L X P hP hPos hProper]
  calc
    _ ≤ (s).totalMass * (s).mainSum (lambdaSquared w) + (s).errSum (lambdaSquared w) :=
      (s).siftedSum_le_mainSum_errSum_of_upperMoebius _ (upperMoebius_lambdaSquared w h1)
    _ ≤ (X : ℝ) * (1 / G) + y ^ 4 * y ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg X)) herr
    _ = _ := by ring

end ResidueSieve

#print axioms residueBoundingSieve_abs_rem_le
#print axioms card_residueSurvivors_le

end Erdos1052Rough
