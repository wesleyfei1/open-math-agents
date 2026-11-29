import LeafWeights

/-! Finite computation for the terminal head when there are two repeated bases. -/

namespace Erdos1052PairHead

open Finset Erdos1052LeafWeights

private def headCandidates (r s : ℕ) : List ℕ :=
  (List.range 8).flatMap fun i =>
    (List.range 4).flatMap fun j =>
      (List.range 4).map fun k => 2 ^ (i + 1) * r ^ j * s ^ k - 1

private def headAdmissible (r s p : ℕ) : Bool :=
  decide (1 < p ∧ p % 3 = 1 ∧ p ≠ r ∧ p ≠ s) &&
    [2, 3, 5, 7, 11].all (fun d => decide (p = d ∨ p % d ≠ 0))

private def pairHeadList (r s : ℕ) : List ℕ :=
  ((headCandidates r s).filter (headAdmissible r s)).dedup

/-- The finite list of possible terminal primes in the exponent box. -/
def pairHead (r s : ℕ) : Finset ℕ := (pairHeadList r s).toFinset

theorem mem_pairHead_of_exponents {r s p i j k : ℕ}
    (hp : p.Prime) (hmod : p % 3 = 1) (hpr : p ≠ r) (hps : p ≠ s)
    (hi : i < 8) (hj : j < 4) (hk : k < 4)
    (hshape : p + 1 = 2 ^ (i + 1) * r ^ j * s ^ k) : p ∈ pairHead r s := by
  apply List.mem_toFinset.mpr
  rw [pairHeadList, List.mem_dedup, List.mem_filter]
  refine ⟨?_, ?_⟩
  · simp only [headCandidates, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨i, hi, j, hj, k, hk, by omega⟩
  · simp only [headAdmissible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨hp.one_lt, hmod, hpr, hps⟩, ?_⟩
    intro d hd
    have hd1 : d ≠ 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    by_contra! he
    exact he.1 (((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he.2)).resolve_left hd1).symm

theorem one_lt_of_mem_pairHead {r s p : ℕ} (hp : p ∈ pairHead r s) : 1 < p := by
  have hh := List.mem_toFinset.mp hp
  rw [pairHeadList, List.mem_dedup, List.mem_filter] at hh
  simp only [headAdmissible, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact hh.2.1.1

def pairTailBound (r s : ℕ) : ℚ :=
  (2 / (2 : ℚ)^8 + 2 / (r : ℚ)^4 + 2 / (s : ℚ)^4) *
    ((r : ℚ) / ((r : ℚ) - 1)) * ((s : ℚ) / ((s : ℚ) - 1))

private theorem pairHead_prod (r s : ℕ) :
    (∏ p ∈ pairHead r s, terminalFactor p) =
      ((pairHeadList r s).map terminalFactor).prod :=
  List.prod_toFinset _ (List.nodup_dedup _)

private def headTarget (r s : ℕ) : ℚ :=
  (65 / 128 : ℚ) * (1 + 1 / (r : ℚ)^2) * (1 + 1 / (s : ℚ)^2)

private def headLower (r s : ℕ) : ℚ :=
  ((pairHeadList r s).map terminalFactor).prod * (1 - pairTailBound r s)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check_five : ∀ s : Fin 512, s.val.Prime → 5 < s.val →
    (1 : ℚ)/10 - 1/512 < 1 / 5 + 1 / (s.val : ℚ) → headTarget 5 s.val + 47/10000 < headLower 5 s.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check_seven : ∀ s : Fin 512, s.val.Prime → 7 < s.val →
    (1 : ℚ)/10 - 1/512 < 1 / 7 + 1 / (s.val : ℚ) →
      headTarget 7 s.val + 47/10000 < headLower 7 s.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check_eleven : ∀ s : Fin 512, s.val.Prime → 11 < s.val →
    (1 : ℚ)/10 - 1/512 < 1 / 11 + 1 / (s.val : ℚ) →
      headTarget 11 s.val + 47/10000 < headLower 11 s.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check_thirteen : ∀ s : Fin 512, s.val.Prime → 13 < s.val →
    (1 : ℚ)/10 - 1/512 < 1 / 13 + 1 / (s.val : ℚ) →
      headTarget 13 s.val + 47/10000 < headLower 13 s.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check_seventeen : ∀ s : Fin 512, s.val.Prime → 17 < s.val →
    (1 : ℚ)/10 - 1/512 < 1 / 17 + 1 / (s.val : ℚ) →
      headTarget 17 s.val + 47/10000 < headLower 17 s.val := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check_nineteen : ∀ s : Fin 512, s.val.Prime → 19 < s.val →
    (1 : ℚ)/10 - 1/512 < 1 / 19 + 1 / (s.val : ℚ) →
      headTarget 19 s.val + 47/10000 < headLower 19 s.val := by
  decide +kernel

private theorem base_check : ∀ r : Fin 20, r.val.Prime → 5 ≤ r.val →
    r.val = 5 ∨ r.val = 7 ∨ r.val = 11 ∨ r.val = 13 ∨ r.val = 17 ∨ r.val = 19 := by
  decide +kernel

/-- Uniform margin for the head comparison with a residual mass allowance. -/
theorem pairHead_product_slack {r s : ℕ} (hpr : r.Prime) (hps : s.Prime)
    (h5r : 5 ≤ r) (hrs : r < s) (hr20 : r < 20) (hs512 : s < 512)
    (hmass : (1 : ℚ)/10 - 1/512 < 1 / (r : ℚ) + 1 / (s : ℚ)) :
    (65 / 128 : ℚ) * (1 + 1 / (r : ℚ)^2) * (1 + 1 / (s : ℚ)^2) + 47/10000 <
      (∏ p ∈ pairHead r s, terminalFactor p) * (1 - pairTailBound r s) := by
  rw [pairHead_prod]
  change headTarget r s + 47/10000 < headLower r s
  have hcase := base_check ⟨r, hr20⟩ hpr h5r
  change r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 at hcase
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_five ⟨s, hs512⟩ hps hrs hmass
  · exact check_seven ⟨s, hs512⟩ hps hrs hmass
  · exact check_eleven ⟨s, hs512⟩ hps hrs hmass
  · exact check_thirteen ⟨s, hs512⟩ hps hrs hmass
  · exact check_seventeen ⟨s, hs512⟩ hps hrs hmass
  · exact check_nineteen ⟨s, hs512⟩ hps hrs hmass

/-- Certified comparison for every prime pair permitted by the reciprocal mass
bound and the bounds on the two smallest repeated bases. -/
theorem pairHead_product_gt {r s : ℕ} (hpr : r.Prime) (hps : s.Prime)
    (h5r : 5 ≤ r) (hrs : r < s) (hr20 : r < 20) (hs256 : s < 256)
    (hmass : (1 : ℚ)/10 < 1 / (r : ℚ) + 1 / (s : ℚ)) :
    (65 / 128 : ℚ) * (1 + 1 / (r : ℚ)^2) * (1 + 1 / (s : ℚ)^2) <
      (∏ p ∈ pairHead r s, terminalFactor p) * (1 - pairTailBound r s) := by
  have h := pairHead_product_slack hpr hps h5r hrs hr20 (by omega) (by linarith)
  exact (lt_add_of_pos_right _ (by norm_num : (0 : ℚ) < 47/10000)).trans h

#print axioms mem_pairHead_of_exponents
#print axioms pairHead_product_slack
#print axioms pairHead_product_gt

end Erdos1052PairHead
