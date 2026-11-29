import OMAReductions.R_Erdos1052_erdos_1052_R4

/-! A product of a bounded number of unitary abundancy factors cannot approach
two from below, uniformly over the sizes of the component denominators. -/

namespace Erdos1052Accumulation
open Finset

def gapDen : ℕ → ℕ
  | 0 => 1
  | k+1 => (4 * gapDen k)^(k+1) + 2 * gapDen k

theorem gapDen_pos (k : ℕ) : 0 < gapDen k := by
  induction k with
  | zero => decide
  | succ k ih => simp only [gapDen]; positivity

/-- For a deficient product U/D with at most k factors, 2-U/D ≥ 1/gapDen k.
Identical component denominators at different indices are permitted. -/
theorem gap_integer {ι : Type*} [DecidableEq ι] (x : ι → ℕ) (k : ℕ) (S : Finset ι)
    (hk : S.card ≤ k) (hx : ∀ i ∈ S, 0 < x i)
    (hlt : (∏ i ∈ S, (x i+1)) < 2*(∏ i ∈ S, x i)) :
    (∏ i ∈ S, x i) ≤ gapDen k * (2*(∏ i ∈ S, x i) - ∏ i ∈ S, (x i+1)) := by
  classical
  induction k generalizing S with
  | zero =>
    have he : S = ∅ := card_eq_zero.mp (by omega)
    subst S
    simp [gapDen]
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using (show 1 ≤ gapDen (k+1) by have h := gapDen_pos (k+1); omega)
    obtain ⟨i,him,hmax⟩ := S.exists_max_image x hne
    let T := S.erase i
    let D := ∏ j ∈ T, x j
    let U := ∏ j ∈ T, (x j+1)
    let c := gapDen k
    have hc : 0 < c := gapDen_pos k
    have hd : (∏ j ∈ S, x j) = x i * D := (mul_prod_erase S x him).symm
    have hu : (∏ j ∈ S, (x j+1)) = (x i+1) * U :=
      (mul_prod_erase S (fun j => x j+1) him).symm
    rw [hd, hu] at hlt ⊢
    have hup : U < 2*D := by
      by_contra! hn
      nlinarith only [Nat.mul_le_mul_left (x i) hn, hlt]
    have smaller : T.card ≤ k := by
      dsimp [T]
      rw [card_erase_of_mem him]
      omega
    have hprev : D ≤ c * (2*D-U) :=
      ih T smaller (fun j hj => hx j (mem_of_mem_erase hj)) hup
    let E := 2 * (x i * D) - (x i+1)*U
    have hE : E + (x i+1)*U = 2*(x i*D) := Nat.sub_add_cancel hlt.le
    have hEpos : 1 ≤ E := by dsimp [E]; omega
    have hsub : (2*D-U)+U = 2*D := Nat.sub_add_cancel hup.le
    change x i * D ≤ ((4*c)^(k+1) + 2*c) * E
    by_cases large : 4*c ≤ x i
    · have hupp : U ≤ 2*c*(2*D-U) := by nlinarith only [hup,hprev]
      have hbig : 2*U ≤ x i*(2*D-U) := by
        nlinarith only [hupp, Nat.mul_le_mul_right (2*D-U) large]
      have heq : E + U = x i * (2*D-U) := by
        nlinarith only [hE, congrArg (fun z : ℕ => x i*z) hsub]
      have hhalf : x i*(2*D-U) ≤ 2*E := by omega
      have hD : x i * D ≤ 2*c*E := by
        nlinarith only [Nat.mul_le_mul_left (x i) hprev, Nat.mul_le_mul_left c hhalf]
      exact hD.trans (Nat.mul_le_mul_right E (by omega))
    · have hb : (∏ j ∈ S, x j) ≤ (4*c)^S.card := by
        calc
          _ ≤ ∏ _j ∈ S, (4*c) := prod_le_prod' (fun j hj => (hmax j hj).trans (by omega))
          _ = _ := by simp
      have hc' : 0 < 4*c := by omega
      rw [hd] at hb
      have hpow := Nat.pow_le_pow_right hc' hk
      have hmul := Nat.mul_le_mul_left ((4*c)^(k+1)+2*c) hEpos
      rw [Nat.mul_one] at hmul
      exact (hb.trans hpow).trans ((Nat.le_add_right _ _).trans hmul)

#print axioms gap_integer
end Erdos1052Accumulation
