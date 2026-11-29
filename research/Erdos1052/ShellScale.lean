import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Explicit dyadic scales in the two-dimensional sieve. -/
namespace Erdos1052Selberg
open Finset

def shellWidth (j : ℕ) : ℕ := 2^(j/32)
def secondWidth (l j : ℕ) : ℕ := 2^(min l (j/32))

theorem shellWidth_sq_cut (j : ℕ) : ((shellWidth j)^2)^12 ≤ 2^j := by
  unfold shellWidth
  simp only [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem secondWidth_le_first (l j : ℕ) : secondWidth l j ≤ shellWidth j :=
  Nat.pow_le_pow_right (by decide) (min_le_right ..)

theorem secondWidth_le_cut (l j : ℕ) : secondWidth l j ≤ 2^l :=
  Nat.pow_le_pow_right (by decide) (min_le_left ..)

theorem secondWidth_large {N l j : ℕ} (hN : 32*(N+1) ≤ l) (hlj : l ≤ j) :
    N ≤ secondWidth l j := by
  have h : N ≤ min l (j/32) := by omega
  exact h.trans (Nat.lt_two_pow_self (n := min l (j/32))).le

private theorem log_shellWidth {j : ℕ} (hj : 64 ≤ j) :
    (j:ℝ)*Real.log 2 / 64 ≤ Real.log (shellWidth j) := by
  have h : j ≤ 64*(j/32) := by omega
  have h' : (j:ℝ) ≤ 64*↑(j/32) := by exact_mod_cast h
  rw [shellWidth,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  nlinarith only [mul_le_mul_of_nonneg_right h' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

private theorem log_secondWidth {j l : ℕ} (hl : 64 ≤ l) (hlj : l ≤ j) :
    (l:ℝ)*Real.log 2 / 64 ≤ Real.log (secondWidth l j) := by
  have h : l ≤ 64*min l (j/32) := by omega
  have h' : (l:ℝ) ≤ 64*↑(min l (j/32)) := by exact_mod_cast h
  rw [secondWidth,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  nlinarith only [mul_le_mul_of_nonneg_right h' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

noncomputable def shellConstant (M : ℕ) : ℝ := 4*(M:ℝ)^2 * 64^2 / (Real.log 2)^2

theorem shell_grid_log {M l j : ℕ} (hM : 0 < M) (hl : 64 ≤ l) (hlj : l ≤ j) :
    (j:ℝ)*l / shellConstant M ≤
      Real.log (shellWidth j) * Real.log (secondWidth l j) / (4*(M:ℝ)^2) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have mp : (0:ℝ) < M := by exact_mod_cast hM
  have hx := log_shellWidth (hl.trans hlj)
  have hy := log_secondWidth hl hlj
  have nn : (0:ℝ) ≤ j*Real.log 2 /64 := by positivity
  have hh := mul_le_mul hx hy (by positivity) (nn.trans hx)
  calc
    _ = ((j:ℝ)*Real.log 2/64 * (l*Real.log 2/64)) / (4*(M:ℝ)^2) := by
      unfold shellConstant
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hh (by positivity)

private theorem shell_error (j : ℕ) :
    (((shellWidth j)^2 : ℕ):ℝ)^6 ≤ (3/2:ℝ)^j := by
  have hh : j/32 * 32 ≤ j := Nat.div_mul_le_self .. 
  have base : (2:ℝ)^12 ≤ (3/2:ℝ)^32 := by norm_num
  calc
    _ = ((2:ℝ)^12)^(j/32) := by
      simp only [shellWidth,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
      congr 1
      omega
    _ ≤ ((3/2:ℝ)^32)^(j/32) := pow_le_pow_left₀ (by norm_num) base _
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by simpa [Nat.mul_comm] using hh)

theorem shell_mass_from_card {T : Finset ℕ} {j l M : ℕ} {G : ℝ}
    (hM : 0 < M) (hl : 64 ≤ l) (hlj : l ≤ j)
    (hT : ∀ p ∈ T, 2^j ≤ p)
    (hG : Real.log (shellWidth j)*Real.log (secondWidth l j) / (4*(M:ℝ)^2) ≤ G)
    (hcard : (T.card:ℝ) ≤ (2:ℝ)^j / G + (((shellWidth j)^2 : ℕ):ℝ)^6) :
    ∑ p ∈ T, (1:ℝ)/p ≤ shellConstant M / ((j:ℝ)*(min l j:ℕ)) + (3/4:ℝ)^j := by
  have hC : 0 < shellConstant M := by
    unfold shellConstant
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    have mp : (0:ℝ) < M := by exact_mod_cast hM
    positivity
  have hl' : (0:ℝ)<l := by exact_mod_cast (show 0<l by omega)
  have hj' : (0:ℝ)<j := by exact_mod_cast (show 0<j by omega)
  have gd := (shell_grid_log hM hl hlj).trans hG
  have low : 0 < (j:ℝ)*l / shellConstant M := by positivity
  have denom := one_div_le_one_div_of_le low gd
  have hf : (1:ℝ)/G ≤ shellConstant M / ((j:ℝ)*l) := by
    simpa only [one_div,inv_div] using denom
  rw [min_eq_left hlj]
  calc
    _ ≤ ∑ _p ∈ T, (1:ℝ)/(2:ℝ)^j := sum_le_sum (fun p hp =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hT p hp))
    _ = (T.card:ℝ)/(2:ℝ)^j := by simp [div_eq_mul_inv]
    _ ≤ ((2:ℝ)^j / G + (3/2:ℝ)^j) / (2:ℝ)^j :=
      div_le_div_of_nonneg_right (hcard.trans (add_le_add le_rfl (shell_error j))) (by positivity)
    _ = (1:ℝ)/G + (3/4:ℝ)^j := by
      rw [add_div, ← div_pow]
      field_simp
      <;> ring
    _ ≤ _ := add_le_add hf le_rfl

#print axioms shell_mass_from_card
end Erdos1052Selberg
