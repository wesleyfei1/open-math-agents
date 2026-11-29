import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! Summing a weighted bound over dyadic intervals. -/

namespace Erdos1052Dyadic

open Finset

/-- The elements whose sizes lie in `[2^j, 2^(j+1))`. -/
def shell {α : Type*} (S : Finset α) (n : α → ℕ) (j : ℕ) : Finset α :=
  S.filter fun p => 2 ^ j ≤ n p ∧ n p < 2 ^ (j + 1)

private theorem sum_inv_Icc_le {l J : ℕ} (hl : 0 < l) :
    (∑ j ∈ Icc l J, (j : ℝ)⁻¹) ≤ 1 + Real.log J := by
  calc
    _ ≤ ∑ j ∈ Icc 1 J, (j : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (by
        intro j hj
        obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
        exact mem_Icc.mpr ⟨by omega, hj₂⟩) (by intros; positivity)
    _ = (harmonic J : ℝ) := by simp [harmonic_eq_sum_Icc]
    _ ≤ 1 + Real.log J := harmonic_le_one_add_log J

private theorem sum_pow_Icc_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (l J : ℕ) :
    (∑ j ∈ Icc l J, ρ ^ j) ≤ ρ ^ l / (1 - ρ) := by
  have hI : Icc l J = Ico l (J + 1) := by
    ext j
    simp only [mem_Icc, mem_Ico]
    omega
  calc
    _ = ρ ^ l * ∑ i ∈ range (J + 1 - l), ρ ^ i := by
      rw [hI, sum_Ico_eq_sum_range, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [pow_add]
    _ ≤ ρ ^ l * (1 - ρ)⁻¹ := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0 _)
      rw [← tsum_geometric_of_lt_one hρ0 hρ1]
      exact (summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum _ (by
        intro i _
        exact pow_nonneg hρ0 i)
    _ = _ := by rw [div_eq_mul_inv]

/-- The dyadic sum of a main term and a geometric error. The sizes may repeat. -/
theorem sum_shell_mass {α : Type*} (S : Finset α) (n : α → ℕ) (w : α → ℝ)
    {l J : ℕ} {C E ρ : ℝ} (hl : 0 < l) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hS : ∀ p ∈ S, 2 ^ l ≤ n p ∧ n p ≤ 2 ^ J)
    (hShell : ∀ j ∈ Icc l J,
      (∑ p ∈ shell S n j, w p) ≤ C / ((j : ℝ) * (min l j : ℕ)) + E * ρ ^ j) :
    (∑ p ∈ S, w p) ≤ C * (1 + Real.log J) / l + E * (ρ ^ l / (1 - ρ)) := by
  have hmap : ∀ p ∈ S, Nat.log 2 (n p) ∈ Icc l J := by
    intro p hp
    obtain ⟨hlo, hhi⟩ := hS p hp
    refine mem_Icc.mpr ⟨Nat.le_log_of_pow_le (by decide) hlo, ?_⟩
    exact (Nat.log_mono_right hhi).trans_eq (Nat.log_pow (by decide) J)
  have heq (j : ℕ) : shell S n j = S.filter (fun p => Nat.log 2 (n p) = j) := by
    ext p
    simp only [shell, mem_filter]
    refine and_congr_right fun hp => ⟨fun h => Nat.log_eq_of_pow_le_of_lt_pow h.1 h.2, ?_⟩
    intro h
    have hp0 : n p ≠ 0 := (lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) _) (hS p hp).1).ne'
    rw [← h]
    exact ⟨Nat.pow_log_le_self 2 hp0, Nat.lt_pow_succ_log_self (by decide) _⟩
  have hpart : (∑ j ∈ Icc l J, ∑ p ∈ shell S n j, w p) = ∑ p ∈ S, w p := by
    simp_rw [heq]
    exact sum_fiberwise_of_maps_to hmap w
  have hMain j (hj : j ∈ Icc l J) :
      C / ((j : ℝ) * (min l j : ℕ)) = (C / l) * (j : ℝ)⁻¹ := by
    have hlj := (mem_Icc.mp hj).1
    rw [min_eq_left hlj]
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (hl.trans_le hlj)
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
    field_simp
  calc
    _ = ∑ j ∈ Icc l J, ∑ p ∈ shell S n j, w p := hpart.symm
    _ ≤ ∑ j ∈ Icc l J, ((C / l) * (j : ℝ)⁻¹ + E * ρ ^ j) := by
      apply sum_le_sum
      intro j hj
      simpa only [hMain j hj] using hShell j hj
    _ = (C / l) * (∑ j ∈ Icc l J, (j : ℝ)⁻¹) + E * (∑ j ∈ Icc l J, ρ ^ j) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ (C / l) * (1 + Real.log J) + E * (ρ ^ l / (1 - ρ)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (sum_inv_Icc_le hl) (by positivity))
        (mul_le_mul_of_nonneg_left (sum_pow_Icc_le hρ0 hρ1 l J) hE)
    _ = _ := by ring

/-- A uniform bound on the geometric tail after multiplying by the shell index. -/
private theorem pow_le_inv_div {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {l : ℕ}
    (hl : 0 < l) : ρ ^ l ≤ (1 - ρ)⁻¹ / l := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  apply (le_div_iff₀ hl0).2
  calc
    _ = ∑ j ∈ range l, ρ ^ l := by simp [mul_comm]
    _ ≤ ∑ j ∈ range l, ρ ^ j := by
      apply sum_le_sum
      intro j hj
      exact pow_le_pow_of_le_one hρ0 hρ1.le (mem_range.mp hj).le
    _ ≤ (1 - ρ)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hρ0 hρ1]
      exact (summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum _ (by
        intro j _
        exact pow_nonneg hρ0 j)

/-- An index-uniform bound that absorbs the geometric error into `1/l`. -/
theorem sum_shell_mass_absorb {α : Type*} (S : Finset α) (n : α → ℕ) (w : α → ℝ)
    {l J : ℕ} {C E ρ : ℝ} (hl : 0 < l) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hS : ∀ p ∈ S, 2 ^ l ≤ n p ∧ n p ≤ 2 ^ J)
    (hShell : ∀ j ∈ Icc l J,
      (∑ p ∈ shell S n j, w p) ≤ C / ((j : ℝ) * (min l j : ℕ)) + E * ρ ^ j) :
    (∑ p ∈ S, w p) ≤ (C * (1 + Real.log J) + E / (1 - ρ)^2) / l := by
  refine (sum_shell_mass S n w hl hC hE hρ0 hρ1 hS hShell).trans ?_
  have hρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  calc
    _ ≤ C * (1 + Real.log J) / l + E * (((1 - ρ)⁻¹ / l) / (1 - ρ)) := by
      exact add_le_add_right
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_inv_div hρ0 hρ1 hl) hρ.le) hE) _
    _ = _ := by field_simp

/-- Turn a bound on a dyadic count into a bound on its reciprocal weight. -/
theorem shell_inv_sum_le_card {α : Type*} (S : Finset α) (n : α → ℕ) (j : ℕ) :
    (∑ p ∈ shell S n j, (n p : ℝ)⁻¹) ≤ (shell S n j).card / (2 : ℝ)^j := by
  calc
    _ ≤ ∑ _p ∈ shell S n j, ((2 : ℝ)^j)⁻¹ := by
      apply sum_le_sum
      intro p hp
      have h := (mem_filter.mp hp).2.1
      exact inv_anti₀ (by positivity) (by exact_mod_cast h)
    _ = _ := by simp [div_eq_mul_inv]

theorem sum_inv_le_of_shell_card {α : Type*} (S : Finset α) (n : α → ℕ)
    {l J : ℕ} {C E ρ : ℝ} (hl : 0 < l) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hS : ∀ p ∈ S, 2 ^ l ≤ n p ∧ n p ≤ 2 ^ J)
    (hShell : ∀ j ∈ Icc l J,
      ((shell S n j).card : ℝ) ≤ (2 : ℝ)^j * (C / ((j : ℝ) * (min l j : ℕ)) + E * ρ ^ j)) :
    (∑ p ∈ S, (n p : ℝ)⁻¹) ≤ C * (1 + Real.log J) / l + E * (ρ ^ l / (1 - ρ)) := by
  refine sum_shell_mass S n (fun p => (n p : ℝ)⁻¹) hl hC hE hρ0 hρ1 hS ?_
  intro j hj
  refine (shell_inv_sum_le_card S n j).trans ((div_le_iff₀ (by positivity)).2 ?_)
  simpa only [mul_comm ((2 : ℝ)^j)] using hShell j hj

end Erdos1052Dyadic

#print axioms Erdos1052Dyadic.sum_shell_mass
#print axioms Erdos1052Dyadic.sum_shell_mass_absorb
#print axioms Erdos1052Dyadic.sum_inv_le_of_shell_card
