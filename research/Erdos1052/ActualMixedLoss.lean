import ForestTransfer
import OutsidePrefix

/-! Bound the aggregate loss of all exterior terminals whose shift is
divisible by a repeated odd prime, with an arbitrary ordinary prefix. -/
namespace Erdos1052ForestTransfer
open Finset Erdos1052LeafWeights Erdos1052Prefix

theorem ordinary_eq_four_model (n : ℕ) : ordinary n = Erdos1052Four.ordinary n := by
  ext q
  simp only [mem_ordinary, Erdos1052Four.ordinary, mem_filter]

theorem actual_mixed_loss {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (B : ℕ)
    (ht : repeatMass n < 1) :
    (∑ p ∈ mixedWithRepeated n B, Erdos1052Prefix.terminalLoss p) ≤
        4*repeatMass n/(1-repeatMass n) := by
  classical
  let A := free n B
  let R := repeated n
  let L := mixedWithRepeated n B
  have fa : A ⊆ Erdos1052Four.ordinary n := fun q h => (mem_filter.mp (mem_filter.mp h).1).1
  have fl : A ⊆ ordinary n := by rw [ordinary_eq_four_model]; exact fa
  have d : Disjoint A R := by
    apply disjoint_left.mpr
    intro q hq hr
    obtain ⟨pr,_,hpow⟩ := (mem_repeated hn.2.ne').mp hr
    have ge := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp hpow
    rw [(mem_ordinary.mp (fl hq)).2.2] at ge
    omega
  have nt : 2 ∉ R := fun h => ((mem_repeated hn.2.ne').mp h).2.1 rfl
  have shape (p : ℕ) (hp : p ∈ L) : ∃ s u : ℕ, ∃ C : Finset ℕ,
      p+1 = 2^s*u*∏ q ∈ C, q ∧ 1 ≤ s ∧ 1 < u ∧ Erdos1052Leaves.smooth R u ∧ C ⊆ A := by
    have ho : p ∈ Erdos1052Four.ordinary n :=
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    obtain ⟨pf,n2,_⟩ := mem_filter.mp ho
    have he := even_iff_two_dvd.mp ((Nat.prime_of_mem_primeFactors pf).odd_of_ne_two n2).add_one
    obtain ⟨sup,r,hr,hd⟩ := repeated_boundary_support hn hp
    apply Erdos1052Leaves.mixed_factorization (by omega) he d nt
    · simpa only [union_comm] using sup
    · exact fun q hq => ordinary_shift_factorization_le hn ho (fa hq)
    · exact ⟨r,Nat.mem_primeFactors.mpr ⟨((mem_repeated hn.2.ne').mp hr).1,hd,by omega⟩,hr⟩
  let s (p : ℕ) := if h : p ∈ L then (shape p h).choose else 0
  let u (p : ℕ) := if h : p ∈ L then (shape p h).choose_spec.choose else 0
  let C (p : ℕ) := if h : p ∈ L then (shape p h).choose_spec.choose_spec.choose else ∅
  have spec (p : ℕ) (h : p ∈ L) : p+1 = 2^(s p)*u p*∏ q ∈ C p, q ∧
      1 ≤ s p ∧ 1 < u p ∧ Erdos1052Leaves.smooth R (u p) ∧ C p ⊆ A := by
    simpa only [s,u,C,dif_pos h] using (shape p h).choose_spec.choose_spec.choose_spec
  exact Erdos1052Leaves.mixed_prefix_loss_rat (L := L) s u C (fun p hp => (spec p hp).1)
    (fun p hp => (spec p hp).2) (prefixAbundance_le_two hn fl) ht

theorem outside_eq_sdiff (n B : ℕ) : outside n B = ordinary n \ headOrdinary n B := by
  rw [ordinary_eq_four_model]
  ext q
  by_cases h : q ∈ Erdos1052Four.ordinary n <;> simp [outside, headOrdinary, h]

theorem repeated_large_of_tiny {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ht : repeatMass n ≤ 1/10^13) (r : ℕ) (hr : r ∈ repeated n) : 10^12 < r := by
  have pos : (0:ℚ) < r := by exact_mod_cast ((mem_repeated hn.2.ne').mp hr).1.pos
  have hle : (1:ℚ)/r ≤ repeatMass n := single_le_sum (f := fun k : ℕ => (1:ℚ)/k)
    (fun k _ => div_nonneg zero_le_one (Nat.cast_nonneg k)) hr
  have hm := (div_le_iff₀ pos).mp (hle.trans ht)
  by_contra! h
  have ur : (r:ℚ) ≤ 10^12 := by exact_mod_cast h
  linarith

#print axioms actual_mixed_loss
end Erdos1052ForestTransfer
