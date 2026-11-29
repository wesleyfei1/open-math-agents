import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.Analysis.SpecificLimits.Normed

/-!
For fixed K, the ordinary primes in all unitary-perfect numbers with at most K
repeated odd prime bases have uniformly small reciprocal tails. The estimate
on each dyadic interval comes from the merged Erdos1052PathCount.polylog_bound.
The cutoff is independent of the primes, their exponents, and the exponent of 2.
-/
namespace Erdos1052SieveWorker

open Finset Filter
open scoped BigOperators Topology

def repeated (n : ℕ) := (n.primeFactors.erase 2).filter (fun p => p^2 ∣ n)

def ordinary (n : ℕ) := (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)

private noncomputable def envelope (d j : ℕ) : ℝ := ((j : ℝ)+2)^d * (1/2:ℝ)^j

private theorem envelope_summable (d : ℕ) : Summable (envelope d) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) d
    (r := 1/2) (by norm_num)
  have hh := ((summable_nat_add_iff 2).mpr hs).mul_left 4
  apply hh.congr
  intro j
  simp only [envelope, Nat.cast_add, Nat.cast_ofNat, pow_add]
  ring

private theorem small_finite_tail (d : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ J : ℕ, ∀ s : Finset ℕ, (∀ j ∈ s, J ≤ j) → ∑ j ∈ s, envelope d j < ε := by
  have hs := envelope_summable d
  obtain ⟨J,hJ⟩ := Metric.tendsto_atTop.mp hs.hasSum.tendsto_sum_nat ε he
  refine ⟨J, ?_⟩
  intro s small
  have dis : Disjoint (range J) s := Finset.disjoint_left.mpr (fun _ hi hj =>
    (Nat.not_le.mpr (mem_range.mp hi)) (small _ hj))
  have hu := hs.sum_le_tsum (range J ∪ s) (fun i _ => by dsimp [envelope]; positivity)
  rw [sum_union dis] at hu
  have hh := hJ J le_rfl
  rw [Real.dist_eq, abs_lt] at hh
  linarith

private theorem shell_bound {n K : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : (repeated n).card ≤ K) {s : Finset ℕ} (hsub : s ⊆ ordinary n) (j : ℕ) :
    (∑ p ∈ s.filter (fun p => Nat.log 2 p = j), 1 / ((p:ℝ)+1)) ≤ envelope (K+2) j := by
  let b := s.filter (fun p => Nat.log 2 p = j)
  let X := 2^(j+1)
  have hpos : 2 ∣ n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have hrep (q : ℕ) : q ∈ repeated n ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n := by
    constructor
    · intro h
      obtain ⟨h0, hd⟩ := mem_filter.mp h
      exact ⟨Nat.prime_of_mem_primeFactors (mem_erase.mp h0).2,(mem_erase.mp h0).1,hd⟩
    · rintro ⟨hp,h2,hd⟩
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr
        ⟨hp,(dvd_pow_self q (by decide : 2 ≠ 0)).trans hd,hn.2.ne'⟩⟩,hd⟩
  have hcount := Erdos1052PathCount.polylog_bound hn hrep hpos X
  change ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1 ∧ q<X)).card ≤ _ at hcount
  have cover : b ⊆ (n.primeFactors.erase 2).filter (fun q => n.factorization q = 1 ∧ q<X) := by
    intro p hp
    obtain ⟨hs,hl⟩ := mem_filter.mp hp
    obtain ⟨hpr,he⟩ := mem_filter.mp (hsub hs)
    have hx := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
    rw [hl] at hx
    exact mem_filter.mpr ⟨hpr,he,hx⟩
  have count := (Finset.card_le_card cover).trans hcount
  rw [show Nat.log 2 X = j + 1 from Nat.log_pow (by decide) _] at count
  have count' : b.card ≤ (j+2)^(K+2) := count.trans
    (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hk 2))
  have point {p : ℕ} (hp : p ∈ b) : 1/((p:ℝ)+1) ≤ (1/2:ℝ)^j := by
    have hpr := (mem_erase.mp (mem_filter.mp (hsub (mem_filter.mp hp).1)).1).2
    have hpow := Nat.pow_log_le_self 2 (Nat.prime_of_mem_primeFactors hpr).ne_zero
    rw [(mem_filter.mp hp).2] at hpow
    have hreal : (2:ℝ)^j ≤ p := by exact_mod_cast hpow
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) (by linarith : (2:ℝ)^j ≤ p+1)
  calc
    _ ≤ ∑ _p ∈ b, (1/2:ℝ)^j := Finset.sum_le_sum (fun _ hp => point hp)
    _ = (b.card:ℝ) * (1/2:ℝ)^j := by simp
    _ ≤ envelope (K+2) j := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast count'

/-- A single cutoff works for every solution with the indicated bound on the
number of repeated odd bases. No bound is required on their actual sizes. -/
theorem uniform_ordinary_tail (K : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ X : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → (repeated n).card ≤ K →
      (∑ p ∈ (ordinary n).filter (fun p => X ≤ p), 1/((p:ℝ)+1)) < ε := by
  obtain ⟨J, hJ⟩ := small_finite_tail (K+2) ε he
  refine ⟨2^J, ?_⟩
  intro n hn hk
  let s := (ordinary n).filter (fun p => 2^J ≤ p)
  let bins := s.image (Nat.log 2)
  have small : ∀ j ∈ bins, J ≤ j := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact Nat.le_log_of_pow_le (by decide) (mem_filter.mp hp).2
  calc
    _ = ∑ j ∈ bins, ∑ p ∈ s.filter (fun p => Nat.log 2 p = j), 1/((p:ℝ)+1) :=
      (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem (Nat.log 2) hp)
        (fun p : ℕ => 1/((p:ℝ)+1))).symm
    _ ≤ ∑ j ∈ bins, envelope (K+2) j :=
      sum_le_sum (fun j _ => shell_bound hn hk (filter_subset _ _) j)
    _ < ε := hJ bins small

#print axioms uniform_ordinary_tail

end Erdos1052SieveWorker
