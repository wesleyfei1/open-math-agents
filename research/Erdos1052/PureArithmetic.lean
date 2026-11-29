import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.Data.List.Sublists

/-! Arithmetic for the finite certificate of ordinary-prime prefixes. -/

namespace Erdos1052Pure

open Finset

def prefixCutoff : ℕ := 10^12
def leafLimit : ℕ := 10^14
def margin : ℚ := 1 / 10^12

def leafValue (C : List ℕ) (e : ℕ) : ℕ := 2^e * C.prod - 1

def properDivisor (d p : ℕ) : Prop := 1 < d ∧ d < p ∧ d ∣ p

instance (d p : ℕ) : Decidable (properDivisor d p) := by
  unfold properDivisor
  infer_instance

def mkCandidate (D : ℕ → ℕ) (B : ℕ) (C : List ℕ) (e : ℕ) : Option ℕ :=
  let p := leafValue C e
  if B < p ∧ p ≤ leafLimit ∧ ¬ properDivisor (D p) p then some p else none

def candidates (D : ℕ → ℕ) (B : ℕ) (C : List ℕ) : List ℕ :=
  (List.range' 1 46).filterMap (mkCandidate D B C)

def firstCandidate (D : ℕ → ℕ) (B : ℕ) (C : List ℕ) : Option ℕ :=
  (candidates D B C).min?

def candidateRows (D : ℕ → ℕ) (B : ℕ) (F : List ℕ) : List (ℕ × List ℕ) :=
  F.sublists.filterMap (fun C => (firstCandidate D B C).map (fun p => (p,C)))

def nextCandidate (D : ℕ → ℕ) (B : ℕ) (F : List ℕ) : ℕ :=
  ((candidateRows D B F).map Prod.fst).min?.getD (prefixCutoff+1)

def share (p : ℕ) (C : List ℕ) : ℚ := 2 / ((C.length:ℚ) * ((p:ℚ)+1))

def fallback : ℚ := 2 / ((leafLimit:ℚ)+1)

def charge (D : ℕ → ℕ) (B : ℕ) (F : List ℕ) (q : ℕ) : ℚ :=
  ((candidateRows D B F).map
    (fun (p,C) => if q ∈ C then share p C else 0)).foldr max fallback

def mersenneHead (D : ℕ → ℕ) (B : ℕ) : ℚ :=
  ∑ p ∈ (candidates D B []).toFinset, 2 / ((p:ℚ)+1)

def mersenneCap (D : ℕ → ℕ) (B : ℕ) : ℚ :=
  mersenneHead D B + 1 / (2:ℚ)^45

def outsideCap (D : ℕ → ℕ) (B : ℕ) (F : List ℕ) : ℚ :=
  mersenneCap D B + (F.map (charge D B F)).sum

theorem no_proper_divisor_of_prime {p : ℕ} (hp : p.Prime) (d : ℕ) :
    ¬ properDivisor d p := by
  rintro ⟨hd1, hdp, hd⟩
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

theorem exponent_le_of_leaf {C : List ℕ} {p e : ℕ} (hprod : 0 < C.prod)
    (hp : p ≤ leafLimit) (he : p+1 = 2^e * C.prod) :
    e ≤ 46 := by
  by_contra! h
  have hBig := Nat.pow_le_pow_right (by decide : 0 < 2) (show 47 ≤ e by omega)
  have hLe : 2^e ≤ 2^e * C.prod := Nat.le_mul_of_pos_right _ hprod
  norm_num [leafLimit] at hp hBig
  omega

theorem mem_candidates {D : ℕ → ℕ} {B p e : ℕ} {C : List ℕ}
    (hp : p.Prime) (hpB : B < p) (hpL : p ≤ leafLimit)
    (hpC : 0 < C.prod) (he : 1 ≤ e) (heq : p+1 = 2^e*C.prod) :
    p ∈ candidates D B C := by
  have h46 := exponent_le_of_leaf hpC hpL heq
  apply List.mem_filterMap.mpr
  refine ⟨e,List.mem_range'_1.mpr (by omega),?_⟩
  have hval : leafValue C e = p := by unfold leafValue; omega
  simp [mkCandidate,hval,hpB,hpL,no_proper_divisor_of_prime hp (D p)]

theorem min_le_of_mem' {l : List ℕ} {p : ℕ} (hp : p ∈ l) :
    ∃ m, l.min? = some m ∧ m ≤ p := by
  have hn : l ≠ [] := List.ne_nil_of_mem hp
  have hex := List.isSome_min?_of_ne_nil hn
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hex
  exact ⟨m, hm, (List.min?_eq_some_iff.mp hm).2 p hp⟩

theorem row_for_leaf {D : ℕ → ℕ} {B p e : ℕ} {C F : List ℕ}
    (hCF : List.Sublist C F) (hp : p.Prime) (hpB : B < p) (hpL : p ≤ leafLimit)
    (hpC : 0 < C.prod) (he : 1 ≤ e) (heq : p+1 = 2^e*C.prod) :
    ∃ m ≤ p, (m,C) ∈ candidateRows D B F := by
  obtain ⟨m, hm, hle⟩ := min_le_of_mem' (mem_candidates (D := D) hp hpB hpL hpC he heq)
  refine ⟨m,hle,List.mem_filterMap.mpr ⟨C,List.mem_sublists.mpr hCF,?_⟩⟩
  simp [firstCandidate, hm]

theorem next_le_of_leaf {D : ℕ → ℕ} {B p e : ℕ} {C F : List ℕ}
    (hCF : List.Sublist C F) (hp : p.Prime) (hpB : B < p) (hpL : p ≤ leafLimit)
    (hpC : 0 < C.prod) (he : 1 ≤ e) (heq : p+1 = 2^e*C.prod) :
    nextCandidate D B F ≤ p := by
  obtain ⟨m, hm, hr⟩ := row_for_leaf (D := D) hCF hp hpB hpL hpC he heq
  have hmem : m ∈ (candidateRows D B F).map Prod.fst :=
    List.mem_map.mpr ⟨(m,C),hr,rfl⟩
  obtain ⟨k,hk,hk'⟩ := min_le_of_mem' hmem
  simpa [nextCandidate,hk] using hk'.trans hm

private theorem base_le_foldMax (b : ℚ) (L : List ℚ) :
    b ≤ L.foldr max b := by
  induction L with
  | nil => simp
  | cons a L ih => exact ih.trans (le_max_right ..)

private theorem le_foldMax_of_mem {x b : ℚ} {L : List ℚ} (hx : x ∈ L) :
    x ≤ L.foldr max b := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left ..
    · exact (ih h).trans (le_max_right ..)

theorem charge_ge_fallback (D : ℕ → ℕ) (B : ℕ) (F : List ℕ) (q : ℕ) :
    fallback ≤ charge D B F q := base_le_foldMax _ _

theorem charge_nonneg (D : ℕ → ℕ) (B : ℕ) (F : List ℕ) (q : ℕ) :
    0 ≤ charge D B F q := (by unfold fallback; positivity : 0 ≤ fallback).trans
      (charge_ge_fallback D B F q)

theorem charge_ge_row {D : ℕ → ℕ} {B p q : ℕ} {C F : List ℕ}
    (hrow : (p,C) ∈ candidateRows D B F) (hq : q ∈ C) :
    share p C ≤ charge D B F q := by
  apply le_foldMax_of_mem
  apply List.mem_map.mpr
  exact ⟨(p,C),hrow,by simp [hq]⟩

theorem leaf_loss_le_charges {D : ℕ → ℕ} {B p e : ℕ} {C F : List ℕ}
    (hCF : List.Sublist C F) (hC : C ≠ []) (hp : p.Prime) (hpB : B < p)
    (hprod : 0 < C.prod) (he : 1 ≤ e) (heq : p+1 = 2^e*C.prod) :
    2/((p:ℚ)+1) ≤ (C.map (charge D B F)).sum := by
  have hlen : (0:ℚ) < C.length := by
    exact_mod_cast List.length_pos_iff.mpr hC
  have hsum : (C.map (fun _ => share p C)).sum = 2/((p:ℚ)+1) := by
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    unfold share
    field_simp
  rw [← hsum]
  apply List.sum_le_sum
  intro q hq
  by_cases hL : p ≤ leafLimit
  · obtain ⟨m, hm, hrow⟩ := row_for_leaf (D := D) hCF hp hpB hL hprod he heq
    apply (show share p C ≤ share m C from ?_).trans (charge_ge_row hrow hq)
    unfold share
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr
  · apply (show share p C ≤ fallback from ?_).trans (charge_ge_fallback D B F q)
    unfold share fallback
    have hsize : (1:ℚ) ≤ C.length := by exact_mod_cast List.length_pos_iff.mpr hC
    have hp' : (leafLimit:ℚ) ≤ p := by exact_mod_cast (by omega : leafLimit ≤ p)
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hsize) (show (0:ℚ) ≤ p+1 by positivity)]

end Erdos1052Pure
