import Mathlib

/-! Fixed prime wheels for the complements of ordinary successor factors. -/
namespace Erdos1052Wheel
open Finset

structure Wheel where
  primes : Finset ℕ
  prime : ∀ q ∈ primes, q.Prime
  large : ∀ q ∈ primes, 2 < q

def Wheel.modulus (w : Wheel) := ∏ q ∈ w.primes, q

instance (w : Wheel) : NeZero w.modulus :=
  ⟨(prod_pos (fun q h => (w.prime q h).pos)).ne'⟩

noncomputable def Wheel.allowed (w : Wheel) : Finset (ZMod w.modulus) := by
  classical
  exact univ.filter (fun z => IsUnit z ∧ ∀ q ∈ w.primes,
    0 < z.val % q ∧ z.val % q < q-1)

theorem Wheel.allowed_units (w : Wheel) (z : ZMod w.modulus) (h : z ∈ w.allowed) :
    IsUnit z := (mem_filter.mp h).2.1

private theorem cop_prod {q : ℕ} {S : Finset ℕ} (hq : q.Prime) (hn : q ∉ S)
    (hs : ∀ p ∈ S, p.Prime) : q.Coprime (∏ p ∈ S,p) :=
  Nat.Coprime.prod_right (fun p hp => (Nat.coprime_primes hq (hs p hp)).mpr
    (fun eq => hn (eq ▸ hp)))

private theorem congr_prod {a b : ℕ} (S : Finset ℕ)
    (hp : ∀ q ∈ S,q.Prime) (hh : ∀ q ∈ S,a ≡ b [MOD q]) :
    a ≡ b [MOD ∏ q ∈ S,q] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert q S hq ih =>
    have hs (p) (h : p ∈ S) := hp p (mem_insert_of_mem h)
    rw [prod_insert hq, ← Nat.modEq_and_modEq_iff_modEq_mul (cop_prod (hp q (mem_insert_self ..)) hq hs)]
    exact ⟨hh q (mem_insert_self ..),ih hs (fun p h => hh p (mem_insert_of_mem h))⟩

theorem Wheel.card_allowed (w : Wheel) : w.allowed.card ≤ ∏ q ∈ w.primes, (q-2) := by
  classical
  let f (a : w.allowed) (q : w.primes) : Fin (q.val-2) :=
    ⟨a.val.val % q.val - 1, by
      have h := (mem_filter.mp a.property).2.2 q.val q.property
      omega⟩
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply ZMod.val_injective w.modulus
    have hm := congr_prod w.primes w.prime (a := x.val.val) (b := y.val.val) (fun q hq => by
      have e := congrArg Fin.val (congrFun h ⟨q,hq⟩)
      change x.val.val % q - 1 = y.val.val % q - 1 at e
      have hx := (mem_filter.mp x.property).2.2 q hq
      have hy := (mem_filter.mp y.property).2.2 q hq
      change x.val.val % q = y.val.val % q
      omega)
    change x.val.val % w.modulus = y.val.val % w.modulus at hm
    simpa only [Nat.mod_eq_of_lt (ZMod.val_lt _),Nat.mod_eq_of_lt (ZMod.val_lt _)] using hm
  have c := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_pi] at c
  simp only [Fintype.card_fin] at c
  exact c.trans_eq (prod_coe_sort w.primes (fun q : ℕ => q-2))

private theorem phi_prod (S : Finset ℕ) (hs : ∀ q ∈ S,q.Prime) :
    (∏ q ∈ S,q).totient = ∏ q ∈ S,(q-1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    have hp := hs q (mem_insert_self ..)
    have hr (p) (h : p ∈ S) := hs p (mem_insert_of_mem h)
    rw [prod_insert hq,prod_insert hq,Nat.totient_mul (cop_prod hp hq hr),Nat.totient_prime hp,ih hr]

theorem Wheel.mem_allowed (w : Wheel) {p : ℕ} (hp : p.Prime)
    (hlarge : ∀ q ∈ w.primes, q < p) (hshift : ∀ q ∈ w.primes, ¬ q ∣ p+1) :
    (p : ZMod w.modulus) ∈ w.allowed := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_univ _,(ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.prod_right
    (fun q hq => (Nat.coprime_primes hp (w.prime q hq)).mpr (hlarge q hq).ne')),?_⟩
  intro q hq
  have dvd : q ∣ w.modulus := dvd_prod_of_mem (fun i : ℕ => i) hq
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ dvd]
  have hqpos := (w.prime q hq).pos
  have hmod := Nat.mod_lt p hqpos
  have nz : p%q ≠ 0 := by
    intro hz
    exact (hlarge q hq).ne ((Nat.prime_dvd_prime_iff_eq (w.prime q hq) hp).mp (Nat.dvd_of_mod_eq_zero hz))
  have ns := hshift q hq
  have nl : p%q ≠ q-1 := by
    intro hz
    apply ns
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,hz, Nat.mod_eq_of_lt (show 1<q by have := w.large q hq; omega)]
    simp [Nat.sub_add_cancel hqpos]
  omega

private theorem prod_lower (S : Finset ℕ) :
    1 + ∑ q ∈ S, (1:ℝ)/q ≤ ∏ q ∈ S, (1+1/(q:ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    rw [sum_insert hq, prod_insert hq]
    have h0 : 0 ≤ ∑ p ∈ S, (1:ℝ)/p := sum_nonneg (fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg p))
    have hq0 : (0:ℝ) ≤ 1/q := by positivity
    nlinarith only [ih,mul_nonneg hq0 (show 0 ≤ (∏ p ∈ S, (1+1/(p:ℝ)))-1 by linarith)]

/-- The surviving unit residue classes have small density as soon as the
prime reciprocals in the wheel have large sum. -/
theorem Wheel.density (w : Wheel) :
    (w.allowed.card:ℝ)/w.modulus.totient ≤ 1/(1+∑ q ∈ w.primes, (1:ℝ)/q) := by
  have hpos := Nat.totient_pos.mpr (NeZero.pos w.modulus)
  have s0 : 0 ≤ ∑ p ∈ w.primes, (1:ℝ)/p :=
    sum_nonneg (fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg p))
  apply (div_le_div_iff₀ (by exact_mod_cast hpos) (by linarith)).mpr
  have cm : (w.allowed.card:ℝ) ≤ ∏ q ∈ w.primes, ((q-2:ℕ):ℝ) := by exact_mod_cast w.card_allowed
  have h := mul_le_mul cm (prod_lower w.primes) (by linarith) (prod_nonneg (fun _ _ => Nat.cast_nonneg _))
  have pt (q) (hq : q ∈ w.primes) :
      ((q-2:ℕ):ℝ)*(1+1/(q:ℝ)) ≤ ((q-1:ℕ):ℝ) := by
    have hq2 := w.large q hq
    have pos : (0:ℝ) < q := by exact_mod_cast (w.prime q hq).pos
    rw [Nat.cast_sub (by omega : 2≤q),Nat.cast_sub (by omega : 1≤q)]
    push_cast
    field_simp
    linarith
  rw [← prod_mul_distrib] at h
  have u := prod_le_prod (s := w.primes)
    (fun q hq => mul_nonneg (Nat.cast_nonneg _) (by positivity : 0 ≤ 1+1/(q:ℝ))) pt
  have phi := phi_prod w.primes w.prime
  change w.modulus.totient = _ at phi
  rw [one_mul,phi,Nat.cast_prod]
  exact h.trans u

/-- Divergence of prime reciprocals applies beyond any prescribed prefix. -/
theorem exists_prime_wheel (B : ℕ) (U : ℝ) :
    ∃ W : Finset ℕ, (∀ q ∈ W, q.Prime ∧ B < q) ∧
      U < ∑ q ∈ W, (1:ℝ)/q := by
  classical
  have unbdd : ∃ T : Finset Nat.Primes,
      U+(B+1) < ∑ q ∈ T,(1:ℝ)/(q:ℕ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun q => by positivity) h)
  obtain ⟨T,hT⟩ := unbdd
  let P := T.image (fun q : Nat.Primes => (q:ℕ))
  let W := P.filter (B < ·)
  have congr : ∑ q ∈ P,(1:ℝ)/q = ∑ q ∈ T,(1:ℝ)/(q:ℕ) :=
    sum_image (fun _ _ _ _ h => Subtype.ext h)
  have pr (q : ℕ) (hq : q ∈ P) : q.Prime := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp hq
    exact p.property
  have sub : P.filter (fun q => ¬ B<q) ⊆ range (B+1) := by
    intro q hq
    have h := (mem_filter.mp hq).2
    exact mem_range.mpr (by omega)
  have lo : (∑ q ∈ P.filter (fun q => ¬ B<q),(1:ℝ)/q) ≤ B+1 := by
    calc
      _ ≤ ∑ _q ∈ P.filter (fun q => ¬ B<q),(1:ℝ) := by
        refine sum_le_sum (fun q hq => ?_)
        have h := (pr q (mem_filter.mp hq).1).one_le
        have h' : (1:ℝ) ≤ q := by exact_mod_cast h
        exact (div_le_one (by linarith)).mpr h'
      _ = ((P.filter (fun q => ¬ B<q)).card:ℝ) := by simp
      _ ≤ B+1 := by exact_mod_cast ((card_le_card sub).trans_eq (card_range _))
  have split := sum_filter_add_sum_filter_not P (fun q => B<q) (fun q => (1:ℝ)/q)
  refine ⟨W,(fun q h => ⟨pr q (mem_filter.mp h).1,(mem_filter.mp h).2⟩),?_⟩
  change U < ∑ q ∈ P.filter (B < ·), (1:ℝ)/q
  linarith only [split,lo,congr,hT]

/-- Removing a bounded reciprocal weight leaves enough wheel primes. -/
theorem remaining_wheel_mass (W R : Finset ℕ) {U V : ℝ}
    (hw : U+V < ∑ q ∈ W,(1:ℝ)/q)
    (hr : ∑ q ∈ W.filter (· ∈ R),(1:ℝ)/q ≤ V) :
    U < ∑ q ∈ W \ R,(1:ℝ)/q := by
  classical
  have split := sum_filter_add_sum_filter_not W (fun q => q ∈ R) (fun q => (1:ℝ)/q)
  have eq : W.filter (fun q => q ∉ R) = W \ R := by ext; simp
  rw [eq] at split
  linarith

#print axioms Wheel.density
#print axioms exists_prime_wheel
end Erdos1052Wheel
