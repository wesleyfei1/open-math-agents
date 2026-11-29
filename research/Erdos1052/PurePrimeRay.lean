import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

/-! Pure ascending prime rays arising from the ordinary part of a unitary
perfect number. The periodicity obstruction is from the argument in
sieve-worker/sol-supply/PersistentForests.md. -/

namespace Erdos1052Ray

open Finset Filter
open scoped Topology

/-- One odd prime factor of the next prime plus one, with the rest a power of two. -/
structure PrimeRay where
  p : ℕ → ℕ
  gap : ℕ → ℕ
  prime : ∀ i, (p i).Prime
  ne_two : ∀ i, p i ≠ 2
  gap_pos : ∀ i, 0 < gap i
  recurrence : ∀ i, p (i+1) + 1 = 2^(gap i) * p i

theorem PrimeRay.strictMono (r : PrimeRay) : StrictMono r.p := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hp := (r.prime i).two_le
  have hpow : 2 ≤ (2:ℕ)^r.gap i := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ r.gap i from r.gap_pos i)
  have hl := Nat.mul_le_mul_right (r.p i) hpow
  rw [← r.recurrence i] at hl
  omega

private theorem strict_collision {A : Type*} [Finite A] (x : ℕ → A) :
    ∃ i j, i < j ∧ x i = x j := by
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite x
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i, j, h, heq⟩
  · exact ⟨j, i, h, heq.symm⟩

private theorem returns_to_start {A : Type*} [Finite A] (f : A → A)
    (hf : Function.Injective f) (x : ℕ → A) (hx : ∀ i, x (i+1) = f (x i)) :
    ∃ d, 0 < d ∧ x d = x 0 := by
  have undo (i d : ℕ) (h : x (i+d) = x i) : x d = x 0 := by
    induction i with
    | zero => simpa only [zero_add] using h
    | succ i ih =>
      apply ih
      apply hf
      rw [← hx, ← hx]
      simpa only [Nat.succ_eq_add_one, Nat.add_right_comm i 1 d] using h
  obtain ⟨i, j, hlt, heq⟩ := strict_collision x
  refine ⟨j-i, by omega, undo i (j-i) ?_⟩
  rw [show i+(j-i)=j by omega, heq]

private def composeSteps {A : Type*} (step : ℕ → A → A) : ℕ → A → A
  | 0 => id
  | n+1 => step n ∘ composeSteps step n

private theorem composeSteps_injective {A : Type*} {step : ℕ → A → A}
    (hs : ∀ i, Function.Injective (step i)) :
    ∀ n, Function.Injective (composeSteps step n) := by
  intro n
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact (hs n).comp ih

/-- The gaps of an infinite prime ray cannot repeat periodically after any index.
A full period would induce an injective affine map modulo the starting prime. -/
theorem PrimeRay.not_eventually_periodic (r : PrimeRay) :
    ¬ ∃ m d, 0 < d ∧ ∀ i, r.gap (m+(i+d)) = r.gap (m+i) := by
  rintro ⟨m, d, hd, hper⟩
  let M := r.p m
  let : Fact (Nat.Prime M) := ⟨r.prime m⟩
  have htwo : (2 : ZMod M) ≠ 0 := by
    intro h
    have hdiv : M ∣ 2 := (ZMod.natCast_eq_zero_iff 2 M).mp (by simpa using h)
    exact r.ne_two m ((Nat.prime_dvd_prime_iff_eq (r.prime m) Nat.prime_two).mp hdiv)
  let step (j : ℕ) (x : ZMod M) : ZMod M := (2:ZMod M)^r.gap (m+j) * x - 1
  have hstep : ∀ j, Function.Injective (step j) := by
    intro j x y h
    have hz : (2:ZMod M)^r.gap (m+j) * x = (2:ZMod M)^r.gap (m+j) * y := by
      dsimp [step] at h
      exact sub_left_injective h
    exact mul_left_cancel₀ (pow_ne_zero _ htwo) hz
  have hshift (t j : ℕ) : r.gap (m+t*d+j) = r.gap (m+j) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show m+(t+1)*d+j = m+((t*d+j)+d) by rw [Nat.succ_mul]; omega,
        hper (t*d+j), ← Nat.add_assoc, ih]
  have hpstep (i : ℕ) :
      (r.p (i+1) : ZMod M) = (2:ZMod M)^r.gap i * (r.p i : ZMod M) - 1 := by
    have h := congrArg (fun t : ℕ => (t : ZMod M)) (r.recurrence i)
    push_cast at h
    exact eq_sub_of_add_eq h
  let x (t : ℕ) : ZMod M := (r.p (m+t*d) : ZMod M)
  have hblock (t j : ℕ) : (r.p (m+t*d+j) : ZMod M) = composeSteps step j (x t) := by
    induction j with
    | zero => simp [x, composeSteps]
    | succ j ih =>
      rw [show m+t*d+(j+1) = (m+t*d+j)+1 by omega, hpstep, hshift, ih]
      rfl
  have hx (t : ℕ) : x (t+1) = composeSteps step d (x t) := by
    simpa only [x, Nat.succ_mul, Nat.add_assoc] using hblock t d
  obtain ⟨t, ht, hval⟩ := returns_to_start (composeSteps step d)
    (composeSteps_injective hstep d) x hx
  have hzero : x 0 = 0 := by simp [x, ← show M = r.p m from rfl]
  have hdiv : r.p m ∣ r.p (m+t*d) :=
    (ZMod.natCast_eq_zero_iff _ M).mp (hval.trans hzero)
  have heq := (Nat.prime_dvd_prime_iff_eq (r.prime m) (r.prime (m+t*d))).mp hdiv
  have hlt : m < m+t*d := by have := Nat.mul_pos ht hd; omega
  exact (r.strictMono hlt).ne heq

#print axioms PrimeRay.not_eventually_periodic


def PrimeRay.height (r : PrimeRay) (i : ℕ) : ℕ := ∑ j ∈ range i, r.gap j

private theorem PrimeRay.height_succ (r : PrimeRay) (i : ℕ) :
    r.height (i+1) = r.height i + r.gap i := sum_range_succ _ _

noncomputable def PrimeRay.normalized (r : PrimeRay) (i : ℕ) : ℝ :=
  (r.p i : ℝ)/(2:ℝ)^r.height i

noncomputable def PrimeRay.limit (r : PrimeRay) : ℝ :=
  ⨅ i, r.normalized i

private theorem PrimeRay.normalized_step (r : PrimeRay) (i : ℕ) :
    r.normalized (i+1) = r.normalized i - 1/(2:ℝ)^r.height (i+1) := by
  have hp : (r.p (i+1):ℝ) + 1 = (2:ℝ)^r.gap i * r.p i := by
    exact_mod_cast r.recurrence i
  unfold PrimeRay.normalized
  rw [r.height_succ i, pow_add, show (r.p (i+1):ℝ) = (2:ℝ)^r.gap i * r.p i - 1 by linarith]
  field_simp

private theorem PrimeRay.normalized_pos (r : PrimeRay) (i : ℕ) :
    0 < r.normalized i := by
  have hp : (0:ℝ) < r.p i := by exact_mod_cast (r.prime i).pos
  unfold PrimeRay.normalized
  positivity

private theorem PrimeRay.normalized_bddBelow (r : PrimeRay) :
    BddBelow (Set.range r.normalized) :=
  ⟨0, fun _ ⟨i, hi⟩ => hi ▸ (r.normalized_pos i).le⟩

private theorem PrimeRay.normalized_strictAnti (r : PrimeRay) :
    StrictAnti r.normalized := by
  apply strictAnti_nat_of_succ_lt
  intro i
  rw [r.normalized_step]
  exact sub_lt_self _ (by positivity)

private theorem PrimeRay.lower_mono (r : PrimeRay) :
    Monotone (fun i => r.normalized i - 1/(2:ℝ)^r.height i) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [r.normalized_step]
  have hpow : (2:ℝ)^r.height i * 2 ≤ (2:ℝ)^r.height (i+1) := by
    rw [← pow_succ, r.height_succ]
    exact pow_le_pow_right₀ (by norm_num) (by have := r.gap_pos i; omega)
  have h : (2:ℝ)/(2:ℝ)^r.height (i+1) ≤ 1/(2:ℝ)^r.height i := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa [mul_comm] using hpow
  rw [show (2:ℝ)/(2:ℝ)^r.height (i+1) =
    1/(2:ℝ)^r.height (i+1) + 1/(2:ℝ)^r.height (i+1) by ring] at h
  linarith

/-- The shrinking interval containing the limit at each stage. -/
theorem PrimeRay.limit_bounds (r : PrimeRay) (i : ℕ) :
    r.normalized i - 1/(2:ℝ)^r.height i ≤ r.limit ∧ r.limit < r.normalized i := by
  constructor
  · unfold PrimeRay.limit
    apply le_ciInf
    intro j
    rcases le_total i j with hij | hji
    · exact (r.lower_mono hij).trans (sub_le_self _ (by positivity))
    · exact (sub_le_self _ (by positivity)).trans (r.normalized_strictAnti.antitone hji)
  · exact (ciInf_le r.normalized_bddBelow (i+1)).trans_lt (r.normalized_strictAnti (by omega))

theorem PrimeRay.limit_pos (r : PrimeRay) : 0 < r.limit := by
  have h := (r.limit_bounds 0).1
  have hp : (2:ℝ) ≤ r.p 0 := by exact_mod_cast (r.prime 0).two_le
  simp [PrimeRay.height, PrimeRay.normalized] at h
  linarith

/-- A rational limit would give finitely many integer remainders. Each remainder
uniquely determines the next gap, so any collision produces periodic gaps. -/
theorem PrimeRay.irrational_limit (r : PrimeRay) : Irrational r.limit := by
  rintro ⟨q, hq⟩
  let u : ℤ := q.num
  let v : ℤ := q.den
  let R (i : ℕ) : ℤ := v * (r.p i : ℤ) - u * (2:ℤ)^r.height i
  have hv : (0:ℝ) < (v:ℝ) := by dsimp [v]; positivity
  have hRat : r.limit * (v:ℝ) = (u:ℝ) := by
    apply (eq_div_iff hv.ne').mp
    rw [← hq, Rat.cast_def]
    simp [u, v]
  have hR (i : ℕ) : 0 < R i ∧ R i ≤ v := by
    obtain ⟨hupper, hlower⟩ := r.limit_bounds i
    have hpow : (0:ℝ) < (2:ℝ)^r.height i := by positivity
    have hpos : r.limit * (2:ℝ)^r.height i < r.p i := (lt_div_iff₀ hpow).mp hlower
    have hle : (r.p i:ℝ)-1 ≤ r.limit*(2:ℝ)^r.height i := by
      unfold PrimeRay.normalized at hupper
      rw [← sub_div] at hupper
      exact (div_le_iff₀ hpow).mp hupper
    have hA := mul_lt_mul_of_pos_left hpos hv
    have hB := mul_le_mul_of_nonneg_left hle hv.le
    have hmul := congrArg (fun x : ℝ => x * (2:ℝ)^r.height i) hRat
    constructor
    · have h : (0:ℝ) < (R i : ℝ) := by
        dsimp [R]
        push_cast
        nlinarith only [hA, hmul]
      exact_mod_cast h
    · have h : (R i : ℝ) ≤ (v:ℝ) := by
        dsimp [R]
        push_cast
        nlinarith only [hB, hmul]
      exact_mod_cast h
  have hnext (i : ℕ) : R (i+1) + v = (2:ℤ)^r.gap i * R i := by
    have hp : (r.p (i+1):ℤ)+1 = (2:ℤ)^r.gap i * r.p i := by
      exact_mod_cast r.recurrence i
    dsimp [R]
    rw [r.height_succ, pow_add]
    linear_combination v * hp
  have hless {i j : ℕ} (hij : R i = R j) (hg : r.gap i < r.gap j) : False := by
    have he : (2:ℤ)^r.gap i * 2 ≤ (2:ℤ)^r.gap j := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by decide) (by omega)
    have hm := mul_le_mul_of_nonneg_right he (hR j).1.le
    have hi := hnext i
    rw [hij] at hi
    nlinarith only [hm, hi, hnext j, (hR (i+1)).1, (hR (j+1)).2]
  have hgap {i j : ℕ} (hij : R i = R j) : r.gap i = r.gap j :=
    le_antisymm (le_of_not_gt (hless hij.symm)) (le_of_not_gt (hless hij))
  have hrstep {i j : ℕ} (hij : R i = R j) : R (i+1) = R (j+1) := by
    apply add_right_cancel (b := v)
    rw [hnext i, hnext j, hgap hij, hij]
  let state (i : ℕ) : (Icc (1:ℤ) v : Finset ℤ) :=
    ⟨R i, mem_Icc.mpr ⟨by have := (hR i).1; omega, (hR i).2⟩⟩
  obtain ⟨i, j, hlt, heq⟩ := strict_collision state
  have hperiod : ∀ t, R (i+t) = R (j+t) := by
    intro t
    induction t with
    | zero => exact congrArg Subtype.val heq
    | succ t ih => exact hrstep ih
  apply r.not_eventually_periodic
  refine ⟨i, j-i, by omega, ?_⟩
  intro t
  rw [show i+(t+(j-i)) = j+t by omega]
  exact (hgap (hperiod t)).symm

/-- The abundancy product over the first `n` vertices after the bottom prime
telescopes to the quotient of the bottom prime and the normalized last prime. -/
theorem PrimeRay.abundance_product (r : PrimeRay) (n : ℕ) :
    (∏ i ∈ range n, (1 + 1/(r.p (i+1):ℝ))) = (r.p 0:ℝ)/r.normalized n := by
  induction n with
  | zero =>
    simp only [range_zero, prod_empty, PrimeRay.normalized, PrimeRay.height, sum_empty,
      pow_zero, div_one]
    have hp : (0:ℝ) < r.p 0 := by exact_mod_cast (r.prime 0).pos
    rw [div_self hp.ne']
  | succ n ih =>
    rw [prod_range_succ, ih]
    have hn : (0:ℝ) < r.p n := by exact_mod_cast (r.prime n).pos
    have hs : (0:ℝ) < r.p (n+1) := by exact_mod_cast (r.prime (n+1)).pos
    have hp : (r.p (n+1):ℝ) + 1 = (2:ℝ)^r.gap n * r.p n := by
      exact_mod_cast r.recurrence n
    simp only [PrimeRay.normalized, r.height_succ, pow_add]
    field_simp
    linear_combination (r.p 0:ℝ) * hp

theorem PrimeRay.tendsto_abundance (r : PrimeRay) :
    Tendsto (fun n => ∏ i ∈ range n, (1 + 1/(r.p (i+1):ℝ))) atTop
      (𝓝 ((r.p 0:ℝ)/r.limit)) := by
  simp_rw [r.abundance_product]
  exact tendsto_const_nhds.div
    (tendsto_atTop_ciInf r.normalized_strictAnti.antitone r.normalized_bddBelow)
    r.limit_pos.ne'

/-- An infinite pure prime ray has an irrational limiting abundancy. -/
theorem PrimeRay.irrational_abundance_limit (r : PrimeRay) :
    ∃ x : ℝ, Irrational x ∧
      Tendsto (fun n => ∏ i ∈ range n, (1 + 1/(r.p (i+1):ℝ))) atTop (𝓝 x) :=
  ⟨(r.p 0:ℝ)/r.limit, irrational_natCast_div_iff.mpr
    ⟨(r.prime 0).ne_zero, r.irrational_limit⟩, r.tendsto_abundance⟩

theorem PrimeRay.hasProd_abundance (r : PrimeRay) :
    HasProd (fun i => (1 + 1/(r.p (i+1):ℝ))) ((r.p 0:ℝ)/r.limit) := by
  let f := fun i : ℕ => (1 + 1/(r.p (i+1):ℝ))
  have h1 (i : ℕ) : 1 ≤ f i := by dsimp [f]; exact le_add_of_nonneg_right (by positivity)
  have hmono : Monotone (fun S : Finset ℕ => ∏ i ∈ S, f i) := by
    intro S T hST
    exact prod_le_prod_of_subset_of_one_le hST
      (fun p _ => zero_le_one.trans (h1 p)) (fun p _ _ => h1 p)
  have hbdd : BddAbove (Set.range (fun S : Finset ℕ => ∏ i ∈ S, f i)) := by
    refine ⟨(r.p 0:ℝ)/r.limit, ?_⟩
    rintro _ ⟨S, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_subset_range S
    calc
      _ ≤ ∏ i ∈ range n, f i := hmono hn
      _ = (r.p 0:ℝ)/r.normalized n := r.abundance_product n
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) r.limit_pos (r.limit_bounds n).2.le
  have hM : Multipliable f := by
    refine ⟨⨆ S : Finset ℕ, ∏ i ∈ S, f i, ?_⟩
    exact tendsto_atTop_ciSup hmono hbdd
  exact hM.hasProd_iff_tendsto_nat.mpr (r.tendsto_abundance)

theorem PrimeRay.irrational_tprod_abundance (r : PrimeRay) :
    Irrational (∏' i, (1 + 1/(r.p (i+1):ℝ))) := by
  rw [r.hasProd_abundance.tprod_eq]
  exact irrational_natCast_div_iff.mpr ⟨(r.prime 0).ne_zero, r.irrational_limit⟩

/-- Multiplying the ray product by a nonzero rational number cannot give a rational
overall limit. -/
theorem PrimeRay.no_rational_multiple_limit (r : PrimeRay) {c q : ℚ} (hc : c ≠ 0) :
    ¬ Tendsto (fun n => (c:ℝ) * ∏ i ∈ range n, (1 + 1/(r.p (i+1):ℝ)))
      atTop (𝓝 (q:ℝ)) := by
  intro h
  obtain ⟨x, hx, hr⟩ := r.irrational_abundance_limit
  have heq := tendsto_nhds_unique h (hr.const_mul (c:ℝ))
  exact (irrational_ratCast_mul_iff.mpr ⟨hc, hx⟩) ⟨q, heq⟩

#print axioms PrimeRay.irrational_abundance_limit
#print axioms PrimeRay.irrational_tprod_abundance
#print axioms PrimeRay.no_rational_multiple_limit

end Erdos1052Ray
