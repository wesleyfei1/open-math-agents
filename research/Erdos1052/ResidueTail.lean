import FourExclusion
import ResidueHead

/-! Tail bounds for the repeated prime-power product. -/

namespace Erdos1052Residue

open Finset Erdos1052Four

private def squareLoss (p : ℕ) : ℚ := 1 / ((p:ℚ)^2+1)

private theorem progression_tail (S : Finset ℕ) (r : ℕ) :
    ∀ k : ℕ, 210 < k → (∀ p ∈ S, k ≤ p ∧ p % 210 = r) →
      ∑ p ∈ S, squareLoss p ≤ 1 / (210*((k:ℚ)-210)) := by
  induction S using Finset.induction_on_min with
  | empty =>
    intro k hk _
    have h : (210:ℚ) < k := by exact_mod_cast hk
    simp only [sum_empty]
    positivity
  | insert p S hmin ih =>
    intro k hk hS
    obtain ⟨hkp, hpr⟩ := hS p (mem_insert_self ..)
    have hp : (210:ℚ) < p := by exact_mod_cast (show 210 < p by omega)
    have hq : ∀ q ∈ S, p + 210 ≤ q ∧ q % 210 = r := by
      intro q hmem
      have hpq := hmin q hmem
      have hqr := (hS q (mem_insert_of_mem hmem)).2
      exact ⟨by omega, hqr⟩
    have ht := ih (p+210) (by omega) hq
    push_cast at ht
    rw [add_sub_cancel_right] at ht
    rw [sum_insert (show p ∉ S from fun hm => (Nat.lt_irrefl p) (hmin p hm))]
    calc
      _ ≤ squareLoss p + 1/(210*(p:ℚ)) := add_le_add_right ht _
      _ ≤ 1/((p:ℚ)*((p:ℚ)-210)) + 1/(210*(p:ℚ)) := by
        apply add_le_add_left
        unfold squareLoss
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ = 1/(210*((p:ℚ)-210)) := by
        field_simp [show (p:ℚ)-210 ≠ 0 by linarith, show (p:ℚ) ≠ 0 by linarith]
        ring
      _ ≤ _ := by
        have hk' : (210:ℚ) < k := by exact_mod_cast hk
        have hkp' : (k:ℚ) ≤ p := by exact_mod_cast hkp
        exact one_div_le_one_div_of_le (by positivity) (by linarith)

private def squareClasses : Finset ℕ :=
  (range 210).filter (fun r => r.Coprime 210 ∧ ¬ 5 ∣ r^2+1)

private theorem squareClasses_card : squareClasses.card = 24 := by
  decide +kernel

private theorem mem_squareClasses {p : ℕ} (hp : p.Prime) (hgt : 210 < p)
    (h5 : ¬ 5 ∣ p^2+1) : p % 210 ∈ squareClasses := by
  have hcop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hgt)
  have hmod := (Nat.ModEq.of_dvd (by decide : 5 ∣ 210) (Nat.mod_modEq p 210)).pow 2
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.mod_lt p (by decide)), ?_, ?_⟩
  · exact (ZMod.coprime_mod_iff_coprime _ _).2 hcop
  · exact fun hd => h5 (Nat.modEq_zero_iff_dvd.mp ((hmod.add_right 1).symm.trans hd.modEq_zero_nat))

theorem square_tail_bound (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 33599 < p ∧ ¬ 5 ∣ p^2+1) :
    ∑ p ∈ S, squareLoss p ≤ (24:ℚ) / (210*(33600-210)) := by
  have hclass : ∀ p ∈ S, p % 210 ∈ squareClasses := by
    intro p h
    obtain ⟨hpr, hgt, h5⟩ := hS p h
    exact mem_squareClasses hpr (by omega) h5
  calc
    _ = ∑ r ∈ squareClasses, ∑ p ∈ S with p % 210 = r, squareLoss p :=
      (sum_fiberwise_of_maps_to hclass squareLoss).symm
    _ ≤ ∑ _r ∈ squareClasses, 1 / (210*((33600:ℚ)-210)) := by
      apply sum_le_sum
      intro r _
      exact progression_tail _ r 33600 (by decide) (fun p hp =>
        let ⟨hmem, heq⟩ := mem_filter.mp hp
        ⟨by have := (hS p hmem).2.1; omega, heq⟩)
    _ = _ := by simp [squareClasses_card, nsmul_eq_mul, div_eq_mul_inv]

theorem weak_tail_bound {n : ℕ} (S : Finset ℕ) (k : ℕ) (hk : 1 < k)
    (hS : ∀ p ∈ S, p.Prime ∧ 2*k ≤ p ∧ 2 ≤ n.factorization p) :
    ∑ p ∈ S, loss n p ≤ 1/(4*(k:ℚ)) := by
  calc
    _ ≤ ∑ p ∈ S, squareLoss p := sum_le_sum (fun p hm => by
      obtain ⟨hp, _, he⟩ := hS p hm
      simpa [squareLoss] using loss_le_of_exponent_le hp.pos he)
    _ ≤ _ := odd_square_tail S k (by omega) (fun p hm => by
      obtain ⟨hp, hgt, _⟩ := hS p hm
      have hp2 : p ≠ 2 := by
        by_contra! h
        subst p
        omega
      obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2
      exact ⟨j, by omega, by omega⟩)

theorem tail_loss_bound {n : ℕ} (s : Scenario) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ cutoff s < p ∧ 2 ≤ n.factorization p ∧
      ¬ 5 ∣ block n p) :
    ∑ p ∈ T, loss n p ≤ tailDeficit s := by
  cases s with
  | absent29 =>
    exact (weak_tail_bound T 1000 (by decide) fun p hm => by
      have hp := hT p hm
      exact ⟨hp.1, by have h : 1999 < p := hp.2.1; omega, hp.2.2.1⟩).trans (by norm_num [tailDeficit])
  | absent41 =>
    exact (weak_tail_bound T 1000 (by decide) fun p hm => by
      have hp := hT p hm
      exact ⟨hp.1, by have h : 1999 < p := hp.2.1; omega, hp.2.2.1⟩).trans (by norm_num [tailDeficit])
  | saturated =>
    let S := T.filter (fun p => n.factorization p = 2)
    let U := T.filter (fun p => n.factorization p ≠ 2)
    have hS : ∀ p ∈ S, p.Prime ∧ 33599 < p ∧ ¬ 5 ∣ p^2+1 := by
      intro p hp
      obtain ⟨hmem, he⟩ := mem_filter.mp hp
      obtain ⟨hpr, hgt, _, h5⟩ := hT p hmem
      exact ⟨hpr, hgt, by simpa [block, he, Nat.add_comm] using h5⟩
    have hSq := square_tail_bound S hS
    have hEq : ∑ p ∈ S, loss n p = ∑ p ∈ S, squareLoss p := by
      apply sum_congr rfl
      intro p hp
      have he := (mem_filter.mp hp).2
      simp [loss, block, squareLoss, he, add_comm]
    have hCube : ∀ p ∈ U, loss n p ≤ squareLoss p / 33599 := by
      intro p hp
      obtain ⟨hmem, he⟩ := mem_filter.mp hp
      obtain ⟨hpr, hgt, he2, _⟩ := hT p hmem
      have hgt' : (33600:ℚ) ≤ p := by
        change 33599 < p at hgt
        exact_mod_cast Nat.succ_le_of_lt hgt
      have hm := mul_le_mul_of_nonneg_right hgt' (sq_nonneg (p:ℚ))
      have hp2 : (p:ℚ) ≤ (p:ℚ)^2 := by nlinarith [sq_nonneg ((p:ℚ)-1)]
      calc
        _ ≤ 1/((p:ℚ)^3+1) := by
          simpa using loss_le_of_exponent_le hpr.pos (show 3 ≤ n.factorization p by omega)
        _ ≤ _ := by
          unfold squareLoss
          rw [div_div]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hU : ∑ p ∈ U, loss n p ≤ 1/(2 * (33600:ℚ) * 33599) := by
      calc
        _ ≤ ∑ p ∈ U, squareLoss p / 33599 := sum_le_sum hCube
        _ = (∑ p ∈ U, squareLoss p) / 33599 := by rw [sum_div]
        _ ≤ (1 / (4 * (16800:ℚ))) / 33599 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact odd_square_tail U 16800 (by decide) (fun p hp => by
            have hm := (mem_filter.mp hp).1
            have hpr := (hT p hm).1
            have hgt : 33599 < p := (hT p hm).2.1
            obtain ⟨j,hj⟩ := hpr.odd_of_ne_two (by omega)
            exact ⟨j, by omega, by omega⟩)
        _ = _ := by norm_num
    have hsplit : (∑ p ∈ S, loss n p) + (∑ p ∈ U, loss n p) = ∑ p ∈ T, loss n p := by
      exact sum_filter_add_sum_filter_not T _ _
    rw [← hsplit, hEq]
    exact add_le_add hSq hU

end Erdos1052Residue
