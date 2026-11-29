import PairHead
import ImprovedWeights

/-! Finite head comparisons for three repeated prime bases. -/

namespace Erdos1052TripleHead

open Finset Erdos1052LeafWeights Erdos1052PairHead

private def tripleCandidates (r s t : ℕ) : List ℕ :=
  (List.range 8).flatMap fun i =>
    (List.range 4).flatMap fun j =>
      (List.range 4).flatMap fun k =>
        (List.range 4).map fun l => 2 ^ (i + 1) * r ^ j * s ^ k * t ^ l - 1

private def tripleAdmissible (r s t p : ℕ) : Bool :=
  decide (1 < p ∧ p % 3 = 1 ∧ p ≠ r ∧ p ≠ s ∧ p ≠ t) &&
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31].all (fun d => decide (p = d ∨ p % d ≠ 0))

/-- The sieved candidates for terminal primes in the four-coordinate exponent box. -/
def tripleHead (r s t : ℕ) : Finset ℕ :=
  ((tripleCandidates r s t).filter (tripleAdmissible r s t)).toFinset

theorem mem_tripleHead_of_exponents {r s t p i j k l : ℕ}
    (hp : p.Prime) (hmod : p % 3 = 1) (hpr : p ≠ r) (hps : p ≠ s) (hpt : p ≠ t)
    (hi : i < 8) (hj : j < 4) (hk : k < 4) (hl : l < 4)
    (hshape : p + 1 = 2 ^ (i + 1) * r ^ j * s ^ k * t ^ l) : p ∈ tripleHead r s t := by
  apply List.mem_toFinset.mpr
  rw [List.mem_filter]
  refine ⟨?_, ?_⟩
  · simp only [tripleCandidates, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨i, hi, j, hj, k, hk, l, hl, by omega⟩
  · simp only [tripleAdmissible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨hp.one_lt, hmod, hpr, hps, hpt⟩, ?_⟩
    intro d hd
    have hd1 : d ≠ 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    by_contra! he
    exact he.1 (((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he.2)).resolve_left hd1).symm

theorem one_lt_of_mem_tripleHead {r s t p : ℕ} (hp : p ∈ tripleHead r s t) : 1 < p := by
  have hh := List.mem_toFinset.mp hp
  rw [List.mem_filter] at hh
  simp only [tripleAdmissible, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact hh.2.1.1

def tripleTailBound (r s t : ℕ) : ℚ :=
  (2 / (2 : ℚ)^8 + 2 / (r : ℚ)^4 + 2 / (s : ℚ)^4 + 2 / (t : ℚ)^4) *
    ((r : ℚ) / ((r : ℚ) - 1)) * ((s : ℚ) / ((s : ℚ) - 1)) * ((t : ℚ) / ((t : ℚ) - 1))

private def headNumerator (p : ℕ) : ℕ := if p = 7 then 51 else p - 1
private def headDenominator (p : ℕ) : ℕ := if p = 7 then 64 else p + 1

private theorem factor_eq_div_of_one_lt {p : ℕ} (hp : 1 < p) :
    improvedTerminalFactor p = (headNumerator p : ℚ) / headDenominator p := by
  by_cases h7 : p = 7
  · simp [improvedTerminalFactor, headNumerator, headDenominator, h7]
  · simp [improvedTerminalFactor, headNumerator, headDenominator, h7, terminalFactor,
      Nat.cast_sub hp.le]

/-- The computation multiplies natural numerators and denominators before
casting, so only the final comparison needs rational arithmetic. -/
private abbrev crossProductLT (D : Finset ℕ) (target correction : ℚ) : Prop :=
  target * ((∏ p ∈ D, headDenominator p : ℕ) : ℚ) <
    ((∏ p ∈ D, headNumerator p : ℕ) : ℚ) * correction

private theorem product_gt_of_crossProductLT {D : Finset ℕ} {target correction : ℚ}
    (hD : ∀ p ∈ D, 1 < p) (h : crossProductLT D target correction) :
    target < (∏ p ∈ D, improvedTerminalFactor p) * correction := by
  have hden (p : ℕ) : 0 < headDenominator p := by
    unfold headDenominator
    split <;> omega
  have hpos : (0 : ℚ) < ((∏ p ∈ D, headDenominator p : ℕ) : ℚ) :=
    by exact_mod_cast (prod_pos fun p _ => hden p)
  rw [prod_congr rfl (fun p hp => factor_eq_div_of_one_lt (hD p hp)),
    prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, div_mul_eq_mul_div]
  exact (lt_div_iff₀ hpos).mpr h

private def pairTarget (r s : ℕ) : ℚ :=
  (65 / 128 : ℚ) * (1 + 1 / (r : ℚ)^2) * (1 + 1 / (s : ℚ)^2)

private def tripleTarget (r s t : ℕ) : ℚ := pairTarget r s * (1 + 1 / (t : ℚ)^2)

private def pairCorrection (r s : ℕ) : ℚ :=
  let B : ℕ := max 43 (s + 1)
  (1 - pairTailBound r s) *
    (1 - 2 * ((r : ℚ) / (r - 1)) * ((s : ℚ) / (s - 1)) / ((B : ℚ) - 1)) *
    ((B : ℚ)^2 / (1 + (B : ℚ)^2))

private abbrev largePairCheck (r s : ℕ) : Prop :=
  crossProductLT (pairHead r s) (pairTarget r s) (pairCorrection r s)

private abbrev smallTripleCheck (r s t : ℕ) : Prop :=
  crossProductLT (tripleHead r s t) (tripleTarget r s t) (1 - tripleTailBound r s t)

private theorem base_check : ∀ r : Fin 30, 5 ≤ r.val → r.val.Prime →
    r.val = 5 ∨ r.val = 7 ∨ r.val = 11 ∨ r.val = 13 ∨ r.val = 17 ∨ r.val = 19 ∨
      r.val = 23 ∨ r.val = 29 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem large_five : ∀ s : Fin 512, 5 < s.val → s.val.Prime →
    (1 : ℚ)/10 < 1/5 + 1/(s.val : ℚ) + 1/((max 43 (s.val + 1) : ℕ) : ℚ) →
      largePairCheck 5 s.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem small_five : ∀ s : Fin 43, 5 < s.val → s.val.Prime →
    ∀ t : Fin 43, s.val < t.val → t.val.Prime →
      (1 : ℚ)/10 < 1/5 + 1/(s.val : ℚ) + 1/(t.val : ℚ) → smallTripleCheck 5 s.val t.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem large_seven : ∀ s : Fin 512, 7 < s.val → s.val.Prime →
    (1 : ℚ)/10 < 1/7 + 1/(s.val : ℚ) + 1/((max 43 (s.val + 1) : ℕ) : ℚ) →
      largePairCheck 7 s.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem small_seven : ∀ s : Fin 43, 7 < s.val → s.val.Prime →
    ∀ t : Fin 43, s.val < t.val → t.val.Prime →
      (1 : ℚ)/10 < 1/7 + 1/(s.val : ℚ) + 1/(t.val : ℚ) → smallTripleCheck 7 s.val t.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem large_eleven : ∀ s : Fin 512, 11 < s.val → s.val.Prime →
    (1 : ℚ)/10 < 1/11 + 1/(s.val : ℚ) + 1/((max 43 (s.val + 1) : ℕ) : ℚ) →
      largePairCheck 11 s.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem small_eleven : ∀ s : Fin 43, 11 < s.val → s.val.Prime →
    ∀ t : Fin 43, s.val < t.val → t.val.Prime →
      (1 : ℚ)/10 < 1/11 + 1/(s.val : ℚ) + 1/(t.val : ℚ) → smallTripleCheck 11 s.val t.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem large_thirteen : ∀ s : Fin 512, 13 < s.val → s.val.Prime →
    (1 : ℚ)/10 < 1/13 + 1/(s.val : ℚ) + 1/((max 43 (s.val + 1) : ℕ) : ℚ) →
      largePairCheck 13 s.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem small_thirteen : ∀ s : Fin 43, 13 < s.val → s.val.Prime →
    ∀ t : Fin 43, s.val < t.val → t.val.Prime →
      (1 : ℚ)/10 < 1/13 + 1/(s.val : ℚ) + 1/(t.val : ℚ) → smallTripleCheck 13 s.val t.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem large_seventeen : ∀ s : Fin 512, 17 < s.val → s.val.Prime →
    (1 : ℚ)/10 < 1/17 + 1/(s.val : ℚ) + 1/((max 43 (s.val + 1) : ℕ) : ℚ) →
      largePairCheck 17 s.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem small_seventeen : ∀ s : Fin 43, 17 < s.val → s.val.Prime →
    ∀ t : Fin 43, s.val < t.val → t.val.Prime →
      (1 : ℚ)/10 < 1/17 + 1/(s.val : ℚ) + 1/(t.val : ℚ) → smallTripleCheck 17 s.val t.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem large_nineteen : ∀ s : Fin 512, 19 < s.val → s.val.Prime →
    (1 : ℚ)/10 < 1/19 + 1/(s.val : ℚ) + 1/((max 43 (s.val + 1) : ℕ) : ℚ) →
      largePairCheck 19 s.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem small_nineteen : ∀ s : Fin 43, 19 < s.val → s.val.Prime →
    ∀ t : Fin 43, s.val < t.val → t.val.Prime →
      (1 : ℚ)/10 < 1/19 + 1/(s.val : ℚ) + 1/(t.val : ℚ) → smallTripleCheck 19 s.val t.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem large_twenty_three : ∀ s : Fin 512, 23 < s.val → s.val.Prime →
    (1 : ℚ)/10 < 1/23 + 1/(s.val : ℚ) + 1/((max 43 (s.val + 1) : ℕ) : ℚ) →
      largePairCheck 23 s.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem small_twenty_three : ∀ s : Fin 43, 23 < s.val → s.val.Prime →
    ∀ t : Fin 43, s.val < t.val → t.val.Prime →
      (1 : ℚ)/10 < 1/23 + 1/(s.val : ℚ) + 1/(t.val : ℚ) → smallTripleCheck 23 s.val t.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem large_twenty_nine : ∀ s : Fin 512, 29 < s.val → s.val.Prime →
    (1 : ℚ)/10 < 1/29 + 1/(s.val : ℚ) + 1/((max 43 (s.val + 1) : ℕ) : ℚ) →
      largePairCheck 29 s.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem small_twenty_nine : ∀ s : Fin 43, 29 < s.val → s.val.Prime →
    ∀ t : Fin 43, s.val < t.val → t.val.Prime →
      (1 : ℚ)/10 < 1/29 + 1/(s.val : ℚ) + 1/(t.val : ℚ) → smallTripleCheck 29 s.val t.val := by
  decide +kernel

/-- When the third base is at least 43, the finite computation uses only the
first two bases and the lower bound on the third. -/
theorem large_third_pairHead_product_gt {r s : ℕ} (hpr : r.Prime) (hps : s.Prime)
    (h5r : 5 ≤ r) (hrs : r < s) (hr30 : r < 30) (hs512 : s < 512)
    (hmass : (1 : ℚ)/10 < 1/(r : ℚ) + 1/(s : ℚ) + 1/((max 43 (s + 1) : ℕ) : ℚ)) :
    let B : ℕ := max 43 (s + 1)
    (65 / 128 : ℚ) * (1 + 1 / (r : ℚ)^2) * (1 + 1 / (s : ℚ)^2) <
      (∏ p ∈ pairHead r s, improvedTerminalFactor p) * (1 - pairTailBound r s) *
        (1 - 2 * ((r : ℚ) / (r - 1)) * ((s : ℚ) / (s - 1)) / ((B : ℚ) - 1)) *
        ((B : ℚ)^2 / (1 + (B : ℚ)^2)) := by
  have hnum : largePairCheck r s := by
    have hcase := base_check ⟨r, hr30⟩ h5r hpr
    change r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 at hcase
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact large_five ⟨s, hs512⟩ hrs hps hmass
    · exact large_seven ⟨s, hs512⟩ hrs hps hmass
    · exact large_eleven ⟨s, hs512⟩ hrs hps hmass
    · exact large_thirteen ⟨s, hs512⟩ hrs hps hmass
    · exact large_seventeen ⟨s, hs512⟩ hrs hps hmass
    · exact large_nineteen ⟨s, hs512⟩ hrs hps hmass
    · exact large_twenty_three ⟨s, hs512⟩ hrs hps hmass
    · exact large_twenty_nine ⟨s, hs512⟩ hrs hps hmass
  have hh := product_gt_of_crossProductLT (fun _ => one_lt_of_mem_pairHead) hnum
  simpa only [pairTarget, pairCorrection, mul_assoc] using hh

/-- For a third base below 43, directly compare the head product for the three
bases with the unitary abundance bound. -/
theorem tripleHead_product_gt {r s t : ℕ} (hpr : r.Prime) (hps : s.Prime) (hpt : t.Prime)
    (h5r : 5 ≤ r) (hrs : r < s) (hst : s < t) (ht43 : t < 43)
    (hmass : (1 : ℚ)/10 < 1/(r : ℚ) + 1/(s : ℚ) + 1/(t : ℚ)) :
    (65 / 128 : ℚ) * (1 + 1 / (r : ℚ)^2) * (1 + 1 / (s : ℚ)^2) * (1 + 1 / (t : ℚ)^2) <
      (∏ p ∈ tripleHead r s t, improvedTerminalFactor p) * (1 - tripleTailBound r s t) := by
  have hr30 : r < 30 := by
    by_contra! hn
    have hr : (30 : ℚ) ≤ r := by exact_mod_cast hn
    have hs : (30 : ℚ) ≤ s := by exact_mod_cast (show 30 ≤ s by omega)
    have ht : (30 : ℚ) ≤ t := by exact_mod_cast (show 30 ≤ t by omega)
    have hr' := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 30) hr
    have hs' := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 30) hs
    have ht' := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 30) ht
    linarith only [hmass, hr', hs', ht']
  have hs43 : s < 43 := hst.trans ht43
  have hnum : smallTripleCheck r s t := by
    have hcase := base_check ⟨r, hr30⟩ h5r hpr
    change r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 at hcase
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_five ⟨s, hs43⟩ hrs hps ⟨t, ht43⟩ hst hpt hmass
    · exact small_seven ⟨s, hs43⟩ hrs hps ⟨t, ht43⟩ hst hpt hmass
    · exact small_eleven ⟨s, hs43⟩ hrs hps ⟨t, ht43⟩ hst hpt hmass
    · exact small_thirteen ⟨s, hs43⟩ hrs hps ⟨t, ht43⟩ hst hpt hmass
    · exact small_seventeen ⟨s, hs43⟩ hrs hps ⟨t, ht43⟩ hst hpt hmass
    · exact small_nineteen ⟨s, hs43⟩ hrs hps ⟨t, ht43⟩ hst hpt hmass
    · exact small_twenty_three ⟨s, hs43⟩ hrs hps ⟨t, ht43⟩ hst hpt hmass
    · exact small_twenty_nine ⟨s, hs43⟩ hrs hps ⟨t, ht43⟩ hst hpt hmass
  exact product_gt_of_crossProductLT (fun _ => one_lt_of_mem_tripleHead) hnum

#print axioms mem_tripleHead_of_exponents
#print axioms large_third_pairHead_product_gt
#print axioms tripleHead_product_gt

end Erdos1052TripleHead
