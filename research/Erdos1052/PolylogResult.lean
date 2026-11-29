import ForcedMixed
import ShiftedShell
import UniformRepeat

/-! Application of a dyadic shell bound to the forced mixed terminal mass
of a unitary perfect number. -/
namespace Erdos1052Polylog

open Finset
open Erdos1052ForcedMixed (mixedCutoff)

/-- Natural base for the polylogarithmic cutoff. -/
def binarySize (n : ℕ) : ℕ := Nat.log 2 (n.factorization 2+3)+1

def logDepth (n : ℕ) : ℕ := Nat.log 2 (binarySize n)

def mixedTopIndex (n : ℕ) : ℕ := Nat.log 2 (mixedCutoff n)+1

theorem one_le_logDepth (n : ℕ) : 1 ≤ logDepth n := by
  unfold logDepth
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  have h : 1 ≤ Nat.log 2 (n.factorization 2+3) :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (by norm_num)
  unfold binarySize
  omega

theorem dyadic_lower_le_polylog (n D : ℕ) : 2^(D*logDepth n) ≤ binarySize n ^ D := by
  rw [Nat.mul_comm D (logDepth n), pow_mul]
  apply Nat.pow_le_pow_left
  exact Nat.pow_log_le_self 2 (by simp [binarySize])

theorem mixedCutoff_lt_top (n : ℕ) : mixedCutoff n < 2^(mixedTopIndex n) :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) _

private theorem mixedTopIndex_le (n : ℕ) : mixedTopIndex n ≤ 46 + binarySize n := by
  have hlocal : n.factorization 2+1 < 2^(binarySize n) := by
    unfold binarySize
    exact (show n.factorization 2+1 ≤ n.factorization 2+3 by omega).trans_lt
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  have hy : mixedCutoff n < 2^(46+binarySize n) := by
    rw [mixedCutoff, pow_add]
    calc
      _ ≤ (2:ℕ)^46 * (n.factorization 2+1) :=
        Nat.mul_le_mul_right _ (by decide)
      _ < _ := Nat.mul_lt_mul_of_pos_left hlocal (by positivity)
  have hpos : mixedCutoff n ≠ 0 := by unfold mixedCutoff; positivity
  have h := Nat.log_lt_of_lt_pow hpos hy
  unfold mixedTopIndex
  omega

/-- The upper shell index has logarithm bounded linearly by the second
binary logarithm. The fixed scale factor in the mixed cutoff is included. -/
theorem one_add_log_top_le (n : ℕ) :
    1 + Real.log (mixedTopIndex n:ℝ) ≤ 9 * (logDepth n:ℝ) := by
  have hb : 1 ≤ binarySize n := by simp [binarySize]
  have ht : mixedTopIndex n ≤ 47*binarySize n := by
    have h := mixedTopIndex_le n
    omega
  have hb' : binarySize n ≤ 2^(logDepth n+1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hp : mixedTopIndex n ≤ 2^(logDepth n+7) := by
    calc
      _ ≤ 47*binarySize n := ht
      _ ≤ (2:ℕ)^6 * 2^(logDepth n+1) := Nat.mul_le_mul (by decide) hb'
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hpos : (0:ℝ) < mixedTopIndex n := by
    exact_mod_cast (Nat.succ_pos (Nat.log 2 (mixedCutoff n)))
  have hlog := Real.log_le_log hpos (by exact_mod_cast hp :
    (mixedTopIndex n:ℝ) ≤ (2:ℝ)^(logDepth n+7))
  rw [Real.log_pow] at hlog
  have logtwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hm := mul_le_mul_of_nonneg_left logtwo (show 0 ≤ ((logDepth n+7:ℕ):ℝ) by positivity)
  have hu : (1:ℝ) ≤ logDepth n := by exact_mod_cast one_le_logDepth n
  push_cast at hlog hm
  linarith

/-- The total upper bound furnished by the dyadic sum is small uniformly
after increasing the multiplier of the second binary logarithm. -/
theorem choose_exponent (C G : ℝ) (hC : 0≤C) (hG : 0≤G) (j₀ : ℕ) :
    ∃ D : ℕ, 44 ≤ D ∧ j₀ ≤ D ∧ ∀ n,
      C*(1+Real.log (mixedTopIndex n:ℝ))/((D*logDepth n:ℕ):ℝ) +
        G/((D*logDepth n:ℕ):ℝ) ≤ 1/(8*10^13) := by
  obtain ⟨D,hD⟩ := exists_nat_gt
    (max (max (44:ℝ) j₀) ((8*10^13:ℝ)*(9*C+G)))
  have h44r : (44:ℝ) ≤ D := (le_max_left _ _).trans
    ((le_max_left _ _).trans hD.le)
  have hjr : (j₀:ℝ) ≤ D := (le_max_right _ _).trans
    ((le_max_left _ _).trans hD.le)
  have hnumD : 9*C+G ≤ (1/(8*10^13):ℝ)*D := by
    have hh : (8*10^13:ℝ)*(9*C+G) ≤ D := (le_max_right _ _).trans hD.le
    linarith
  have h44 : 44 ≤ D := by exact_mod_cast h44r
  have hj : j₀ ≤ D := by exact_mod_cast hjr
  refine ⟨D,h44,hj,?_⟩
  intro n
  have hu : (1:ℝ) ≤ logDepth n := by exact_mod_cast one_le_logDepth n
  have hL : (0:ℝ) < ((D*logDepth n:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact mul_pos (by linarith) (by linarith)
  rw [← add_div]
  apply (div_le_iff₀ hL).mpr
  have hC' := mul_le_mul_of_nonneg_left (one_add_log_top_le n) hC
  have hG' := mul_le_mul_of_nonneg_left hu hG
  calc
    _ ≤ (9*C+G)*(logDepth n:ℝ) := by nlinarith only [hC',hG']
    _ ≤ ((1/(8*10^13):ℝ)*D)*(logDepth n:ℝ) :=
      mul_le_mul_of_nonneg_right hnumD (by positivity)
    _ = _ := by rw [Nat.cast_mul, mul_assoc]

/-- An annular bound with fixed constants gives a polylogarithmic cutoff
for repeated-prime reciprocal mass. The wheel covers the ordinary prefix. -/
theorem repeated_mass_in_polylog_of_annulus {M : ℕ} {C G : ℝ}
    (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hWheel : ∀ q : ℕ, q.Prime → q ≤ Erdos1052Pure.prefixCutoff → q ∣ M)
    (hAnnulus : ∃ N : ℕ, ∀ l ≥ N, ∀ (J : ℕ) (R T : Finset ℕ),
      (∀ q ∈ R, 0 < q) → (∑ q ∈ R, (q:ℝ)⁻¹) ≤ 1/100 →
      (∀ p ∈ T, p.Prime ∧ 2^l ≤ p ∧ p ≤ 2^J ∧
        ∀ q, q.Prime → q ≤ 2^l → q ∣ p+1 → q ∣ M ∨ q ∈ R) →
      (∑ p ∈ T, (1:ℝ)/p) ≤ C*(1+Real.log J)/l + G/(l:ℝ)) :
    ∃ D A : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → A ≤ n.factorization 2 →
      (1:ℚ)/10^15 < ∑ r ∈ (Erdos1052LeafWeights.repeated n).filter
        (· ≤ (Nat.log 2 (n.factorization 2+3)+1)^D), (1:ℚ)/r := by
  obtain ⟨N, hN⟩ := hAnnulus
  obtain ⟨D, hD44, hDN, hD⟩ := choose_exponent C G hC hG N
  refine ⟨D, 42, ?_⟩
  intro n hn ha
  let l := D*logDepth n
  let R := (Erdos1052LeafWeights.repeated n).filter (· ≤ 2^l)
  have hDl : D ≤ l := by
    simpa only [l, mul_one] using Nat.mul_le_mul_left D (one_le_logDepth n)
  have hX : (10:ℝ)^13 ≤ ((2^l:ℕ):ℝ) := by
    exact_mod_cast (show (10:ℕ)^13 ≤ 2^l from
      (by decide : (10:ℕ)^13 ≤ 2^44).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (hD44.trans hDl)))
  by_contra! ht
  have hsmall : (∑ r ∈ R, (1:ℚ)/r) ≤ 1/10^15 := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans ht
    intro r hr
    obtain ⟨hrep, hlo⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hrep, hlo.trans (dyadic_lower_le_polylog n D)⟩
  have hsmallFloor : (∑ r ∈ (Erdos1052LeafWeights.repeated n).filter
      (· ≤ ⌊((2^l:ℕ):ℝ)⌋₊), (1:ℚ)/r) ≤ 1/10^15 := by
    simpa only [Nat.floor_natCast, R] using hsmall
  obtain ⟨B, hB, S, hS, hband, hmass⟩ :=
    Erdos1052ForcedMixed.exists_annular_mixed_mass_of_small_low_repeat_mass hn ha
      Erdos1052Pure.checked_certificate hX (le_refl (mixedCutoff n:ℝ)) hsmallFloor
  have hR q (hq : q ∈ R) : 0 < q :=
    ((Erdos1052LeafWeights.mem_repeated hn.2.ne').mp (mem_filter.mp hq).1).1.pos
  have hRmass : (∑ q ∈ R, (q:ℝ)⁻¹) ≤ 1/100 := by
    have h := (Rat.cast_le (K := ℝ)).mpr (hsmall.trans (by norm_num : (1:ℚ)/10^15 ≤ 1/100))
    push_cast at h
    simpa only [one_div] using h
  have hbound := hN l (hDN.trans hDl) (mixedTopIndex n) R S hR hRmass (fun p hp => by
    obtain ⟨hprime, hlo, hhi⟩ := hband p hp
    have hhiNat : p ≤ mixedCutoff n := by exact_mod_cast hhi
    refine ⟨hprime, by exact_mod_cast hlo, hhiNat.trans (mixedCutoff_lt_top n).le, ?_⟩
    intro q hq hql hd
    have hqFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, Nat.succ_ne_zero p⟩
    have hqSupport := (Erdos1052Prefix.repeated_boundary_support hn (hS hp)).1 hqFactors
    rcases mem_insert.mp hqSupport with htwo | hunion
    · exact Or.inl (hWheel q hq (htwo ▸ (by norm_num [Erdos1052Pure.prefixCutoff])))
    rcases mem_union.mp hunion with hfree | hrep
    · have hqB := (mem_filter.mp (mem_filter.mp hfree).1).2
      exact Or.inl (hWheel q hq (hqB.trans hB))
    · exact Or.inr (mem_filter.mpr ⟨hrep, hql⟩))
  exact (not_lt_of_ge (hbound.trans (hD n))) hmass

/-- A fixed positive mass of repeated odd prime reciprocals already occurs
below a fixed power of the binary logarithm of the exponent of 2. -/
theorem repeated_mass_in_polylog :
    ∃ D A : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → A ≤ n.factorization 2 →
      (1:ℚ)/10^15 < ∑ r ∈ (Erdos1052LeafWeights.repeated n).filter
        (· ≤ (Nat.log 2 (n.factorization 2+3)+1)^D), (1:ℚ)/r := by
  let K := Erdos1052Pure.prefixCutoff
  let M := K.factorial
  have h100 : 100 ≤ K := by norm_num [K, Erdos1052Pure.prefixCutoff]
  have hM : 0 < M := Nat.factorial_pos K
  have hWheel (q : ℕ) (hq : q.Prime) (h : q ≤ K) : q ∣ M := Nat.dvd_factorial hq.pos h
  have hC : 0 ≤ Erdos1052Selberg.shellConstant M := by
    unfold Erdos1052Selberg.shellConstant
    positivity
  apply repeated_mass_in_polylog_of_annulus hC (by norm_num : (0:ℝ) ≤ 16) hWheel
  exact Erdos1052Selberg.eventually_shifted_annulus M hM
    (fun q hq hl => hWheel q hq (hl.trans h100))

end Erdos1052Polylog

#print axioms Erdos1052Polylog.repeated_mass_in_polylog_of_annulus
#print axioms Erdos1052Polylog.repeated_mass_in_polylog
