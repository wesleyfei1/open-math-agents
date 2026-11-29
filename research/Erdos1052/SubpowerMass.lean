import SparseShiftAnnulus
import ForcedMixed

/-! Localization of a fixed positive mass of repeated prime bases inside any
positive power of the binary exponent. -/
namespace Erdos1052ForestTransfer
open Finset Filter Erdos1052LeafWeights Erdos1052ForcedMixed

def truncatedMass (n L : ℕ) : ℚ := ∑ r ∈ (repeated n).filter (· ≤ L),(1:ℚ)/r

theorem truncated_mass_of_power_range {D : ℕ → ℕ} (tree : Erdos1052Pure.Checked D 2 [] 1)
    (d : ℕ) : ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n, Erdos1052.IsUnitaryPerfect n →
    42 ≤ n.factorization 2 → n.factorization 2+1 ≤ L^d →
    (1:ℚ)/10^15 < truncatedMass n L := by
  let K := Erdos1052Pure.prefixCutoff
  let ε := (1/(8*10^13):ℝ)
  have ep : 0 < ε := by norm_num [ε]
  obtain ⟨X,hX⟩ := eventually_atTop.mp (Erdos1052Wheel.sparse_shift_annulus K ((d+1:ℕ):ℝ) ε ep)
  obtain ⟨L₀,h₀⟩ := exists_nat_ge (max X (4*10^13:ℝ))
  refine ⟨L₀,?_⟩
  intro L hL n hn ha hpow
  have ge : (L₀:ℝ) ≤ L := by exact_mod_cast hL
  have thr := ((le_max_right X (4*10^13:ℝ)).trans h₀).trans ge
  have cut := mixedCutoff_le_annulus_top (n := n) d thr (by exact_mod_cast hpow)
  by_contra! ht
  have low : (∑ r ∈ (repeated n).filter (· ≤ ⌊(L:ℝ)⌋₊), (1:ℚ)/r) ≤ 1/10^15 := by
    simpa only [Nat.floor_natCast,truncatedMass] using ht
  obtain ⟨B,hB,S,hS,spec,positive⟩ := exists_annular_mixed_mass_of_small_low_repeat_mass
    hn ha tree (by linarith only [thr] : (10:ℝ)^13 ≤ L) cut low
  unfold truncatedMass at ht
  have tr : (∑ r ∈ (repeated n).filter (fun r : ℕ => (r:ℝ) ≤ L),(1:ℝ)/r) ≤ 1 := by
    simp only [Nat.cast_le]
    have h := (Rat.cast_le (K := ℝ)).mpr (ht.trans (by norm_num : (1:ℚ)/10^15 ≤ 1))
    push_cast at h
    exact h
  have ub := hX (L:ℝ) (((le_max_left X _).trans h₀).trans ge) (repeated n) S tr
    (fun p hp => by
      obtain ⟨hp',lo,hi⟩ := spec p hp
      refine ⟨hp',lo,hi,?_⟩
      intro q hq hK hd
      have pf := Nat.mem_primeFactors.mpr ⟨hq,hd,(by omega : p+1 ≠ 0)⟩
      have sup := (Erdos1052Prefix.repeated_boundary_support hn (hS hp)).1 pf
      rcases mem_insert.mp sup with eq|un
      · subst q
        norm_num [K,Erdos1052Pure.prefixCutoff] at hK
      rcases mem_union.mp un with free|hr
      · have hb := (mem_filter.mp (mem_filter.mp free).1).2
        omega
      · exact hr)
  exact (not_lt_of_ge ub.le) positive

/-- Every positive power of the binary exponent captures a fixed positive
reciprocal mass of repeated primes, uniformly for large binary exponent. -/
theorem subpower_mass_of_tree {D : ℕ → ℕ} (tree : Erdos1052Pure.Checked D 2 [] 1)
    (d : ℕ) (hd : 1 ≤ d) : ∃ A : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n →
    A ≤ n.factorization 2 →
    (1:ℚ)/10^15 < ∑ r ∈ (repeated n).filter (fun r => r^d ≤ n.factorization 2+1),(1:ℚ)/r := by
  obtain ⟨L₀,h₀⟩ := truncated_mass_of_power_range tree (2*d)
  refine ⟨42 + 2^(d*(L₀+1)),?_⟩
  intro n hn ha
  let a := n.factorization 2+1
  let k := Nat.log 2 a
  let t := k/d
  let L := 2^t
  have hd0 : 0 < d := hd
  have ap : 0 < a := Nat.succ_pos _
  have ll : 2^(d*(L₀+1)) ≤ a := by dsimp [a]; omega
  have kl : d*(L₀+1) ≤ k := Nat.le_log_of_pow_le (by decide) ll
  have tl : L₀+1 ≤ t := (Nat.le_div_iff_mul_le hd0).mpr (by simpa only [Nat.mul_comm] using kl)
  have LL : L₀ ≤ L := by
    have h := Nat.lt_two_pow_self (n := t)
    change L₀ ≤ 2^t
    omega
  have td : t*d ≤ k := Nat.div_mul_le_self ..
  have spread : k+1 ≤ t*(2*d) := by
    have hrem := Nat.mod_lt k hd0
    have heq : k % d + d*t = k := Nat.mod_add_div k d
    have pos : 1 ≤ t := by omega
    have cover : d ≤ d*t := by simpa using Nat.mul_le_mul_left d pos
    rw [show t*(2*d)=d*t+d*t by ring]
    omega
  have upper : a ≤ L^(2*d) := by
    calc
      a ≤ 2^(k+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) a).le
      _ ≤ 2^(t*(2*d)) := Nat.pow_le_pow_right (by decide) spread
      _ = L^(2*d) := pow_mul ..
  have lower : L^d ≤ a := by
    calc
      L^d = 2^(t*d) := (pow_mul ..).symm
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) td
      _ ≤ a := Nat.pow_log_le_self _ ap.ne'
  have ha42 : 42 ≤ n.factorization 2 := (Nat.le_add_right 42 _).trans ha
  apply (h₀ L LL n hn ha42 upper).trans_le
  apply sum_le_sum_of_subset_of_nonneg
  · intro r hr
    obtain ⟨hp,hl⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hp,(Nat.pow_le_pow_left hl d).trans lower⟩
  · exact fun r _ _ => div_nonneg zero_le_one (Nat.cast_nonneg r)

#print axioms truncated_mass_of_power_range
#print axioms subpower_mass_of_tree
end Erdos1052ForestTransfer
