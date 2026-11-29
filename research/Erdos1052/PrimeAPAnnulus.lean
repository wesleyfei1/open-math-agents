import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-! A reciprocal-prime bound for a multiplicative annulus in fixed arithmetic
progressions. The pole decomposition is Mathlib's Dirichlet argument by
Michael Stoll. The upper bound uses its continuous auxiliary function. -/

namespace Erdos1052PrimeAP

open Finset Filter Complex LSeries ArithmeticFunction.vonMangoldt
open scoped Topology LSeries.notation

/-- The regular part of the restricted Mangoldt series is bounded above on
the real interval just to the right of 1. -/
private theorem LSeries_residueClass_upper_bound {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) :
    ∃ C : ℝ, ∀ {x : ℝ}, x ∈ Set.Ioc 1 2 →
      (∑' n, residueClass a n / (n:ℝ)^x) ≤ (q.totient:ℝ)⁻¹ / (x-1) + C := by
  have hEq {x : ℝ} (hx : 1 < x) :
      (∑' n, residueClass a n / (n:ℝ)^x) =
        (LFunctionResidueClassAux a x).re + (q.totient:ℝ)⁻¹ / (x-1) := by
    refine ofReal_injective ?_
    simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
      ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
    simp_rw [← LFunctionResidueClassAux_real ha hx,
      eqOn_LFunctionResidueClassAux ha <| Set.mem_ofPred.mpr (ofReal_re x ▸ hx), sub_add_cancel,
      LSeries, term]
    refine tsum_congr fun n ↦ ?_
    split_ifs with hn
    · simp only [hn, residueClass_apply_zero, ofReal_zero, zero_div]
    · rfl
  have hCont : ContinuousOn (fun x : ℝ ↦ (LFunctionResidueClassAux a x).re) (Set.Icc 1 2) :=
    continuous_re.continuousOn.comp (t := Set.univ) (continuousOn_LFunctionResidueClassAux a)
      (fun ⦃x⦄ a ↦ trivial) |>.comp continuous_ofReal.continuousOn fun x hx ↦ by
        simpa only [Set.mem_ofPred_eq, ofReal_re] using hx.1
  obtain ⟨C, hC⟩ := IsCompact.bddAbove_image isCompact_Icc hCont
  refine ⟨C, fun {x} hx ↦ ?_⟩
  rw [hEq hx.1, add_comm]
  exact add_le_add_right (hC (Set.mem_image_of_mem _ (Set.mem_Icc_of_Ioc hx))) _

/-- For a fixed unit residue class, primes between X and X^d have reciprocal
mass at most 2 exp(d)/φ(q) for sufficiently large X. -/
theorem eventually_prime_reciprocal_single_class_le {q : ℕ} [NeZero q]
    (a : ZMod q) (ha : IsUnit a) (d : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ (p:ZMod q) = a ∧ X ≤ (p:ℝ) ∧ (p:ℝ) ≤ X^d) →
      (∑ p ∈ S, (1:ℝ)/p) ≤ 2*Real.exp d/q.totient := by
  obtain ⟨C, hC⟩ := LSeries_residueClass_upper_bound ha
  apply eventually_atTop.mpr
  refine ⟨Real.exp (max 1 (C*q.totient)), ?_⟩
  intro X hL S hS
  have hLpos : 0 < X := (Real.exp_pos _).trans_le hL
  have hlog := Real.log_le_log (Real.exp_pos _) hL
  rw [Real.log_exp] at hlog
  have hL1 : 1 ≤ Real.log X := (le_max_left _ _).trans hlog
  have hL2 : C*q.totient ≤ Real.log X := (le_max_right _ _).trans hlog
  have hlogPos : 0 < Real.log X := by linarith
  let x : ℝ := 1+1/Real.log X
  have hx1 : 1 < x := lt_add_of_pos_right _ (one_div_pos.mpr hlogPos)
  have hx2 : x ≤ 2 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hL1
    dsimp [x]
    linarith
  have htPos : (0:ℝ)<q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hpole : (q.totient:ℝ)⁻¹/(x-1) = Real.log X/q.totient := by
    rw [show x-1 = 1/Real.log X by dsimp [x]; ring]
    field_simp [hlogPos.ne', htPos.ne']
  let g (p : ℕ) : ℝ := residueClass a p/(p:ℝ)^x
  have hG : (∑' p, g p) ≤ 2*Real.log X/q.totient := by
    have h := hC ⟨hx1, hx2⟩
    rw [hpole] at h
    change _ ≤ _
    refine h.trans ?_
    have hC' := (le_div_iff₀ htPos).mpr hL2
    calc
      _ ≤ Real.log X/q.totient + Real.log X/q.totient := add_le_add_right hC' _
      _ = _ := by ring
  have hg0 (p : ℕ) : 0 ≤ g p :=
    div_nonneg (residueClass_nonneg a p) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hgSum : Summable g :=
    summable_real_of_abscissaOfAbsConv_lt <|
      (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| by exact_mod_cast hx1
  have hpoint (p : ℕ) (hp : p ∈ S) :
      (Real.log X/Real.exp d) * (1/(p:ℝ)) ≤ g p := by
    obtain ⟨hpr, hres, hpL, hpU⟩ := hS p hp
    have hp_pos : (0:ℝ) < p := by exact_mod_cast hpr.pos
    have hl := Real.log_le_log hLpos hpL
    have hu := Real.log_le_log hp_pos hpU
    rw [Real.log_rpow hLpos] at hu
    have hr : Real.log p/Real.log X ≤ d := (div_le_iff₀ hlogPos).mpr (by linarith)
    have hExp := Real.exp_le_exp.mpr hr
    have hval : residueClass a p = Real.log p := by
      simp [residueClass, hres, ArithmeticFunction.vonMangoldt_apply_prime hpr]
    calc
      _ = Real.log X / ((p:ℝ)*Real.exp d) := by ring
      _ ≤ Real.log p / ((p:ℝ)*Real.exp d) :=
        div_le_div_of_nonneg_right hl (by positivity)
      _ ≤ Real.log p / ((p:ℝ)*Real.exp (Real.log p/Real.log X)) :=
        div_le_div_of_nonneg_left (hlogPos.le.trans hl) (by positivity)
          (mul_le_mul_of_nonneg_left hExp hp_pos.le)
      _ = g p := by
        unfold g x
        rw [hval, Real.rpow_add hp_pos, Real.rpow_one, Real.rpow_def_of_pos hp_pos, mul_one_div]
  have hscale : 0 < Real.log X/Real.exp d := div_pos hlogPos (Real.exp_pos _)
  apply le_of_mul_le_mul_left ?_ hscale
  calc
    _ = ∑ p ∈ S, (Real.log X/Real.exp d)*(1/(p:ℝ)) := mul_sum _ _ _
    _ ≤ ∑ p ∈ S, g p := sum_le_sum hpoint
    _ ≤ ∑' p, g p := hgSum.sum_le_tsum S (fun p _ => hg0 p)
    _ ≤ 2*Real.log X/q.totient := hG
    _ = _ := by field_simp [htPos.ne', (Real.exp_pos d).ne']

/-- A finite collection of unit residue classes has the corresponding
combined annular reciprocal bound. -/
theorem eventually_prime_reciprocal_annulus_le {q : ℕ} [NeZero q]
    (A : Finset (ZMod q)) (hA : ∀ a ∈ A, IsUnit a) (d : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ (p:ZMod q) ∈ A ∧ X ≤ (p:ℝ) ∧ (p:ℝ) ≤ X^d) →
      (∑ p ∈ S, (1:ℝ)/p) ≤ 2*Real.exp d*A.card/q.totient := by
  have hAll := (eventually_all_finset A).mpr
    (fun a ha => eventually_prime_reciprocal_single_class_le a (hA a ha) d)
  filter_upwards [hAll] with X hL S hS
  let F (a : ZMod q) := S.filter (fun p : ℕ => (p:ZMod q) = a)
  have hU : A.biUnion F = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨a, _, hpF⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp hpF).1
    · intro hp
      exact mem_biUnion.mpr ⟨(p:ZMod q), (hS p hp).2.1, mem_filter.mpr ⟨hp, rfl⟩⟩
  have hD : (A : Set (ZMod q)).PairwiseDisjoint F := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro p hpa hpb
    exact hab ((mem_filter.mp hpa).2.symm.trans (mem_filter.mp hpb).2)
  rw [← hU, sum_biUnion hD]
  calc
    _ ≤ ∑ _ ∈ A, 2*Real.exp d/q.totient := by
      apply sum_le_sum
      intro a ha
      apply hL a ha (F a)
      intro p hp
      obtain ⟨hp', hres⟩ := mem_filter.mp hp
      obtain ⟨hppr, _, hlo, hhi⟩ := hS p hp'
      exact ⟨hppr, hres, hlo, hhi⟩
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

#print axioms eventually_prime_reciprocal_single_class_le
#print axioms eventually_prime_reciprocal_annulus_le

end Erdos1052PrimeAP
