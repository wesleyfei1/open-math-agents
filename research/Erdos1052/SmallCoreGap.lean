import CoreSaturation

/-! At most one further unit of a repeated base leaves an explicit reciprocal gap. -/
namespace Erdos1052CoreSaturation
open Finset
open Erdos1052Four (ordinary)
open Erdos1052Budget (loss loss_antitone)
open Erdos1052Prefix (terminalsIn childrenIn inverseFactor)

theorem pure_loss_without_three_seven (S : Finset ℕ) (hpr : ∀ p ∈ S, p.Prime)
    (h3 : 3 ∉ S) (h7 : 7 ∉ S) (hpow : ∀ p ∈ S, ∃ e, p+1 = 2^e) :
    (∑ p ∈ S, loss p) ≤ 1/12 := by
  classical
  have hform (p : ℕ) (hp : p ∈ S) : ∃ j : ℕ, p+1 = 2^(2*j+5) := by
    obtain ⟨e,he⟩ := hpow p hp
    have hmm : mersenne e = p := by unfold mersenne; omega
    have hep := Nat.Prime.of_mersenne (hmm ▸ hpr p hp)
    have he2 : e ≠ 2 := by
      intro h
      rw [h] at he
      exact h3 ((show p = 3 by omega) ▸ hp)
    have he3 : e ≠ 3 := by
      intro h
      rw [h] at he
      exact h7 ((show p = 7 by omega) ▸ hp)
    have hl := hep.two_le
    obtain ⟨j,hj⟩ := hep.odd_of_ne_two he2
    exact ⟨j-2,by rw [he]; congr 1; omega⟩
  let index (p : ℕ) := if hp : p ∈ S then (hform p hp).choose else 0
  have hi (p : ℕ) (hp : p ∈ S) : p+1 = 2^(2*index p+5) := by
    simpa only [index,dif_pos hp] using (hform p hp).choose_spec
  have hinj : Set.InjOn index (↑S : Set ℕ) := by
    intro p hp q hq h
    have hq' := hi q hq
    rw [← h,← hi p hp] at hq'
    omega
  have hgeom := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.geom_inv_le
    (z := 4) (by decide) (S.image index)
  calc
    _ = (1/16:ℚ) * ∑ j ∈ S.image index, (1/4:ℚ)^j := by
      rw [sum_image hinj,mul_sum]
      apply sum_congr rfl
      intro p hp
      unfold loss
      have hh : (p:ℚ)+1 = 2^(2*index p+5) := by exact_mod_cast hi p hp
      rw [hh,pow_add,pow_mul,div_pow,one_pow]
      norm_num
      field_simp <;> norm_num
    _ ≤ _ := by norm_num at hgeom; linarith only [hgeom]

theorem one_unit_terminal_gap {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (hS : S ⊆ ordinary n) (h3 : 3 ∉ S) (h7 : 7 ∉ S)
    (hr : r.Prime) (hr2 : r ≠ 2) (hcomposite : ¬(2*r-1).Prime)
    (hbound : (∑ p ∈ S, (p+1).factorization r) ≤ 1)
    (hsupport : ∀ p ∈ S, ∀ q, q.Prime → q ∣ p+1 → q = 2 ∨ q = r ∨ q ∈ S) :
    1-(1/12+1/(2*(r:ℚ))) ≤ ∏ p ∈ S, inverseFactor p := by
  classical
  let L := terminalsIn S
  let P := L.filter (fun p => (p+1).factorization r = 0)
  let M := L.filter (fun p => (p+1).factorization r ≠ 0)
  have hP : (∑ p ∈ P, loss p) ≤ 1/12 := by
    apply pure_loss_without_three_seven
    · intro p hp
      exact (ordinary_prime_info (hS (mem_filter.mp (mem_filter.mp hp).1).1)).1
    · intro h
      exact h3 (mem_filter.mp (mem_filter.mp h).1).1
    · intro h
      exact h7 (mem_filter.mp (mem_filter.mp h).1).1
    · intro p hp
      obtain ⟨hpL,hp0⟩ := mem_filter.mp hp
      obtain ⟨e,_,he⟩ := terminal_shape hS hr hr2 hpL
        (hsupport p (mem_filter.mp hpL).1)
      exact ⟨e,by simpa [hp0] using he⟩
  have hMsum : (∑ p ∈ M, (p+1).factorization r) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg
      (show M ⊆ S from fun _ h => (mem_filter.mp (mem_filter.mp h).1).1)
      (fun _ _ _ => Nat.zero_le _)).trans hbound
  have hM : (∑ p ∈ M, loss p) ≤ 1/(2*(r:ℚ)) := by
    have hc : M.card ≤ 1 := by
      calc
        _ = ∑ _ ∈ M, (1:ℕ) := by simp
        _ ≤ ∑ p ∈ M, (p+1).factorization r := by
          exact sum_le_sum (fun _ h => Nat.pos_of_ne_zero (mem_filter.mp h).2)
        _ ≤ _ := hMsum
    have hpLoss (p : ℕ) (hp : p ∈ M) : loss p ≤ 1/(2*(r:ℚ)) := by
      obtain ⟨hpL,hpne⟩ := mem_filter.mp hp
      obtain ⟨e,he,hform⟩ := terminal_shape hS hr hr2 hpL (hsupport p (mem_filter.mp hpL).1)
      have hpval : (p+1).factorization r = 1 := le_antisymm
        ((single_le_sum (f := fun p : ℕ => (p+1).factorization r) (fun _ _ => Nat.zero_le _) hp).trans hMsum)
        (Nat.pos_of_ne_zero hpne)
      have he2 : 2 ≤ e := by
        by_contra! h
        have h1 : e=1 := by omega
        rw [h1,hpval,pow_one,pow_one] at hform
        have hpeq : 2*r-1=p := by omega
        exact hcomposite (hpeq ▸ (ordinary_prime_info (hS (mem_filter.mp hpL).1)).1)
      have hge := Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide : 0 < 2) he2)
      rw [hpval,pow_one] at hform
      change 4*r ≤ 2^e*r at hge
      have hge' : (4:ℚ)*r ≤ (p:ℚ)+1 := by
        exact_mod_cast (show 4*r ≤ p+1 by omega)
      have hrp : (0:ℚ) < r := by exact_mod_cast hr.pos
      unfold loss
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith only [hge']
    calc
      _ ≤ ∑ _ ∈ M, 1/(2*(r:ℚ)) := sum_le_sum hpLoss
      _ = (M.card:ℚ)*(1/(2*(r:ℚ))) := by simp
      _ ≤ _ := by
        have hc' : (M.card:ℚ) ≤ 1 := by exact_mod_cast hc
        simpa using mul_le_mul_of_nonneg_right hc' (by positivity : (0:ℚ) ≤ 1/(2*(r:ℚ)))
  have heq : (∑ p ∈ P, loss p) + (∑ p ∈ M, loss p) = ∑ p ∈ L, loss p := by
    simp [P,M,sum_filter_add_sum_filter_not]
  have h := Erdos1052Prefix.inverse_ge_terminal_deficit hn S hS
  change 1-(∑ p ∈ L, loss p) ≤ _ at h
  linarith only [h,hP,hM,heq]

#print axioms one_unit_terminal_gap
end Erdos1052CoreSaturation
