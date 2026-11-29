import ForcedMixed
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! A weighted squarefree coprime grid for lower bounds on a Selberg denominator. -/

open Finset Filter
open scoped Finset

namespace Erdos1052Selberg

/-- Positive integers through `X` in the fixed residue class one modulo `M`. -/
def progression (M X : ℕ) : Finset ℕ := (Icc 1 X).filter (Nat.ModEq M · 1)

private theorem mem_progression {M X j : ℕ} :
    j ∈ progression M X ↔ 1 ≤ j ∧ j ≤ X ∧ j ≡ 1 [MOD M] := by
  simp only [progression, mem_filter, mem_Icc, and_assoc]

private theorem progression_coprime {M X j : ℕ} (hj : j ∈ progression M X) :
    j.Coprime M := Nat.coprime_of_mul_modEq_one 1 (by
      simpa only [mul_one] using (mem_progression.mp hj).2.2)

private theorem sum_reciprocal_Icc (X : ℕ) :
    (∑ j ∈ Icc 1 X, (j : ℝ)⁻¹) = (harmonic X : ℝ) := by
  simp [harmonic_eq_sum_Icc]

/-- One harmonic summand for each full block of `M` integers gives the lower bound. -/
theorem progression_sum_ge (M X : ℕ) (hM : 0 < M) :
    (Real.log X - Real.log M) / M ≤ ∑ j ∈ progression M X, (j : ℝ)⁻¹ := by
  let f (j : ℕ) := M * (j - 1) + 1
  have hsub : (Icc 1 (X / M)).image f ⊆ progression M X := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    obtain ⟨hj0, hjX⟩ := mem_Icc.mp hj
    have h1 := Nat.mul_le_mul_left M (show j ≤ X / M from hjX)
    have he := Nat.mul_div_le X M
    have h2 : M * (j - 1) + 1 ≤ M * j := by
      have h3 : M * (j - 1) + M = M * j := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    exact mem_progression.mpr ⟨by dsimp [f]; omega, h2.trans (h1.trans he), by
      dsimp [f]
      rw [Nat.mul_comm M, Nat.mul_modulus_add_modEq_iff]⟩
  have hinj : Set.InjOn f ↑(Icc 1 (X / M)) := by
    intro j hj k hk h
    have hj0 := (mem_Icc.mp (by simpa using hj : j ∈ Icc 1 (X / M))).1
    have hk0 := (mem_Icc.mp (by simpa using hk : k ∈ Icc 1 (X / M))).1
    have hh : M * (j - 1) = M * (k - 1) := by dsimp [f] at h; omega
    have := Nat.eq_of_mul_eq_mul_left hM hh
    omega
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hlog : Real.log X - Real.log M ≤ (harmonic (X / M) : ℝ) := by
    refine le_trans ?_ (log_add_one_le_harmonic _)
    rcases X with _ | X
    · simp only [Nat.cast_zero, Real.log_zero, zero_sub, Nat.zero_div, Nat.zero_add,
        Nat.cast_one, Real.log_one, neg_nonpos]
      exact Real.log_nonneg (by exact_mod_cast hM)
    · have hX : 0 < ((X + 1 : ℕ) : ℝ) := by positivity
      have ht : (X + 1 : ℕ) ≤ M * ((X + 1) / M + 1) := by
        have e := Nat.mod_add_div (X + 1) M
        have h := Nat.mod_lt (X + 1) hM
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have ht' : ((X + 1 : ℕ) : ℝ) ≤ (M : ℝ) * ↑((X + 1) / M + 1) := by exact_mod_cast ht
      have h := Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr hX)
        (Set.mem_Ioi.mpr (by positivity : 0 < (M : ℝ) * ↑((X + 1) / M + 1))) ht'
      rw [Real.log_mul hM'.ne' (by positivity)] at h
      linarith
  calc
    _ ≤ (harmonic (X / M) : ℝ) / M := div_le_div_of_nonneg_right hlog hM'.le
    _ = ∑ j ∈ Icc 1 (X / M), ((M : ℝ) * j)⁻¹ := by
      rw [← sum_reciprocal_Icc, div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro j hj
      simp [mul_inv_rev]
    _ ≤ ∑ j ∈ Icc 1 (X / M), (f j : ℝ)⁻¹ := by
      apply sum_le_sum
      intro j hj
      have hj0 := (mem_Icc.mp hj).1
      have h2 : f j ≤ M * j := by
        have h3 : M * (j - 1) + M = M * j := by
          rw [← Nat.mul_succ]; congr 1; omega
        dsimp [f]; omega
      exact inv_anti₀ (by dsimp [f]; positivity) (by exact_mod_cast h2)
    _ = ∑ j ∈ (Icc 1 (X / M)).image f, (j : ℝ)⁻¹ :=
      (sum_image (f := fun j : ℕ => (j : ℝ)⁻¹) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

private theorem quot_sub_one_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k) (hd : k ∣ n) :
    1 ≤ n / k := by
  exact Nat.div_pos (Nat.le_of_dvd hn hd) hk

/-- Within the multiples of `k`, the quotient is in a single residue class modulo
`M`. Packing that progression into blocks keeps the error proportional to `1/k`. -/
theorem progression_divisible_sum_le (M X k : ℕ) (hM : 0 < M) (hk : 0 < k) :
    (∑ j ∈ (progression M X).filter (k ∣ ·), (j : ℝ)⁻¹) ≤
      (1 + (harmonic X : ℝ) / M) / k := by
  let A := (progression M X).filter (k ∣ ·)
  let f (j : ℕ) := (j / k - 1) / M
  have hsub : A.image f ⊆ insert 0 (Icc 1 X) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    have hjX := (mem_progression.mp (mem_filter.mp hj).1).2.1
    have h : f j ≤ X := (Nat.div_le_self ..).trans
      ((Nat.sub_le ..).trans ((Nat.div_le_self ..).trans hjX))
    by_cases h0 : f j = 0
    · exact mem_insert.mpr (Or.inl h0)
    · exact mem_insert_of_mem (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h0, h⟩)
  have hinj : Set.InjOn f ↑A := by
    intro j hj l hl he
    have hj' : j ∈ A := by simpa using hj
    have hl' : l ∈ A := by simpa using hl
    obtain ⟨hjA, hjd⟩ := mem_filter.mp hj'
    obtain ⟨hlA, hld⟩ := mem_filter.mp hl'
    have hj1 := quot_sub_one_pos (mem_progression.mp hjA).1 hk hjd
    have hl1 := quot_sub_one_pos (mem_progression.mp hlA).1 hk hld
    have hjk := Nat.mul_div_cancel' hjd
    have hlk := Nat.mul_div_cancel' hld
    have hjmod : k * (j / k) ≡ 1 [MOD M] := by
      rw [hjk]
      exact (mem_progression.mp hjA).2.2
    have hMco : M.Coprime k := (Nat.coprime_of_mul_modEq_one (j / k) hjmod).symm
    have hmod : j / k ≡ l / k [MOD M] := by
      have cancel {a b : ℕ} (hab : a ≤ b) (h : k * a ≡ k * b [MOD M]) :
          a ≡ b [MOD M] := by
        apply (Nat.modEq_iff_dvd' hab).mpr
        apply hMco.dvd_mul_left.mp
        rw [Nat.mul_sub]
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left k hab)).mp h
      have h : k * (j / k) ≡ k * (l / k) [MOD M] := by
        rw [hjk, hlk]
        exact (mem_progression.mp hjA).2.2.trans (mem_progression.mp hlA).2.2.symm
      rcases le_total (j/k) (l/k) with hab | hba
      · exact cancel hab h
      · exact (cancel hba h.symm).symm
    have hsubmod : j / k - 1 ≡ l / k - 1 [MOD M] := by
      apply Nat.ModEq.add_left_cancel' 1
      simpa only [Nat.add_sub_of_le hj1, Nat.add_sub_of_le hl1] using hmod
    have e1 := Nat.mod_add_div (j / k - 1) M
    have e2 := Nat.mod_add_div (l / k - 1) M
    change (j / k - 1) % M = (l / k - 1) % M at hsubmod
    change (j / k - 1) / M = (l / k - 1) / M at he
    rw [← he, ← hsubmod] at e2
    have eq : j / k = l / k := by omega
    exact hjk.symm.trans ((congrArg (k * ·) eq).trans hlk)
  let g (i : ℕ) : ℝ := if i = 0 then 1 else ((M : ℝ) * i)⁻¹
  have hg (j : ℕ) (hj : j ∈ A) : (j : ℝ)⁻¹ ≤ g (f j) / k := by
    obtain ⟨hjA, hjd⟩ := mem_filter.mp hj
    have hj1 := quot_sub_one_pos (mem_progression.mp hjA).1 hk hjd
    have hjk := Nat.mul_div_cancel' hjd
    have hcast : (j : ℝ) = (k : ℝ) * ↑(j / k) := by exact_mod_cast hjk.symm
    rw [hcast, mul_inv_rev, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (k : ℝ))
    by_cases hf : f j = 0
    · simp only [g, if_pos hf]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hj1)
    · simp only [g, if_neg hf]
      apply inv_anti₀ (by have : 0 < f j := Nat.pos_of_ne_zero hf; positivity)
      exact_mod_cast (Nat.mul_div_le (j/k-1) M).trans (Nat.sub_le ..)
  calc
    _ ≤ ∑ j ∈ A, g (f j) / k := sum_le_sum hg
    _ = (∑ i ∈ A.image f, g i) / k := by
      rw [sum_div, sum_image (f := fun i => g i / (k : ℝ)) hinj]
    _ ≤ (∑ i ∈ insert 0 (Icc 1 X), g i) / k := by
      apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (k : ℝ))
      exact sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by dsimp [g]; split <;> positivity)
    _ = _ := by
      congr 1
      rw [sum_insert (by simp : 0 ∉ Icc 1 X), show g 0 = 1 from if_pos rfl]
      congr 1
      rw [← sum_reciprocal_Icc, div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro i hi
      have hi' := Nat.ne_zero_of_lt (mem_Icc.mp hi).1
      simp [g, hi', mul_inv_rev]

/-- A finite weighted union bound, leaving the specified good subset intact. -/
private theorem sum_le_good_add_bad {α β : Type*} [DecidableEq α]
    (A G : Finset α) (B : Finset β) (bad : β → α → Prop) [DecidableRel bad]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hG : G ⊆ A)
    (hcover : ∀ a ∈ A, a ∉ G → ∃ b ∈ B, bad b a) :
    ∑ a ∈ A, w a ≤ (∑ a ∈ G, w a) + ∑ b ∈ B, ∑ a ∈ A.filter (bad b), w a := by
  calc
    _ ≤ ∑ a ∈ A, ((if a ∈ G then w a else 0) + ∑ b ∈ B, if bad b a then w a else 0) := by
      apply sum_le_sum
      intro a ha
      by_cases hg : a ∈ G
      · simp only [if_pos hg, le_add_iff_nonneg_right]
        exact sum_nonneg (fun b _ => by split <;> simp [hw])
      · obtain ⟨b, hb, hbad⟩ := hcover a ha hg
        simp only [if_neg hg, zero_add]
        calc
          w a = (if bad b a then w a else 0) := (if_pos hbad).symm
          _ ≤ _ := single_le_sum (f := fun j : β => if bad j a then w a else 0)
            (fun j _ => by split <;> simp [hw]) hb
    _ = _ := by
      rw [sum_add_distrib, sum_comm]
      simp_rw [← sum_filter]
      rw [show A.filter (· ∈ G) = G from filter_mem_eq_inter.trans (inter_eq_right.mpr hG)]

private theorem reciprocal_square_sum_le (P : Finset ℕ) (hP : ∀ p ∈ P, 100 < p) :
    ∑ p ∈ P, (1:ℝ)/(p:ℝ)^2 ≤ 1/100 := by
  have h := Erdos1052ForcedMixed.reciprocal_square_tail P 100 (by decide) hP
  have hc := (Rat.cast_le (K := ℝ)).mpr h
  simpa [Rat.cast_sum, Rat.cast_div, Rat.cast_pow] using hc

/-- Squarefree members of the progression with none of the extra forbidden divisors. -/
noncomputable def roughProgression (M X : ℕ) (S : Finset ℕ) : Finset ℕ := by
  classical
  exact (progression M X).filter (fun u => Squarefree u ∧ ∀ p ∈ S, ¬p ∣ u)

theorem mem_roughProgression {M X u : ℕ} {S : Finset ℕ} :
    u ∈ roughProgression M X S ↔
      1 ≤ u ∧ u ≤ X ∧ u ≡ 1 [MOD M] ∧ Squarefree u ∧ (∀ p ∈ S, ¬p ∣ u) := by
  classical
  simp only [roughProgression, mem_filter, mem_progression, and_assoc]

/-- Each component is rough, and a prime can appear in at most one component. -/
noncomputable def roughPairs (M X Y : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (roughProgression M X S ×ˢ roughProgression M Y S).filter
    (fun pair => pair.1.Coprime pair.2)

theorem mem_roughPairs {M X Y : ℕ} {S : Finset ℕ} {u v : ℕ} :
    (u,v) ∈ roughPairs M X Y S ↔
      u ∈ roughProgression M X S ∧ v ∈ roughProgression M Y S ∧ u.Coprime v := by
  simp only [roughPairs, mem_filter, mem_product, and_assoc]

theorem coprime_of_mem_roughProgression {M X u : ℕ} {S : Finset ℕ}
    (hu : u ∈ roughProgression M X S) : u.Coprime M :=
  progression_coprime (mem_progression.mpr ⟨(mem_roughProgression.mp hu).1,
    (mem_roughProgression.mp hu).2.1, (mem_roughProgression.mp hu).2.2.1⟩)

private theorem progression_divisible_sum_le_scaled {M X k : ℕ} (hM : 0 < M)
    (hk : 0 < k) (hX : (M : ℝ) + 1 ≤ Real.log X) :
    ∑ j ∈ (progression M X).filter (k ∣ ·), (j : ℝ)⁻¹ ≤
      (2 * (Real.log X / M)) / k := by
  refine (progression_divisible_sum_le M X k hM hk).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (k : ℝ))
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hH := harmonic_le_one_add_log X
  calc
    _ = ((M:ℝ) + harmonic X)/M := by field_simp
    _ ≤ 2*Real.log X/M := div_le_div_of_nonneg_right (by linarith) hm.le
    _ = _ := mul_div_assoc ..

private theorem roughProgression_sum_ge {M X : ℕ} {S : Finset ℕ} (hM : 0 < M)
    (hWheel : ∀ p : ℕ, p.Prime → p ≤ 100 → p ∣ M)
    (hS : ∀ p ∈ S, 0 < p) (hs : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ 1/100)
    (hX : (M : ℝ) + 1 ≤ Real.log X) (hX' : 4 * Real.log M ≤ Real.log X) :
    (7/10:ℝ) * (Real.log X/M) ≤ ∑ j ∈ roughProgression M X S, (j : ℝ)⁻¹ := by
  classical
  let A := progression M X
  let Q := A.filter Squarefree
  let G := roughProgression M X S
  let w (j : ℕ) := (j : ℝ)⁻¹
  let C := 2 * (Real.log X/M)
  have hC : 0 ≤ C := by
    have : 0 ≤ Real.log X := by linarith
    dsimp [C]
    positivity
  have hbound (k : ℕ) (hk : 0 < k) :
      ∑ j ∈ A.filter (k ∣ ·), w j ≤ C/k :=
    progression_divisible_sum_le_scaled hM hk hX
  have noSmall {p j : ℕ} (hp : p.Prime) (hj : j ∈ A) (hd : p ∣ j) : 100 < p := by
    by_contra! h
    have he := (progression_coprime hj).of_dvd_left hd
    exact (hp.coprime_iff_not_dvd.mp he) (hWheel p hp h)
  have hbadSquare : ∑ j ∈ A, w j ≤ (∑ j ∈ Q, w j) +
      ∑ p ∈ Ioc 100 X, ∑ j ∈ A.filter (p*p ∣ ·), w j := by
    apply sum_le_good_add_bad A Q (Ioc 100 X) (fun p j => p*p ∣ j) w
      (fun j => by dsimp [w]; positivity) (filter_subset _ _)
    intro j hj hq
    have hn : ¬Squarefree j := fun h => hq (mem_filter.mpr ⟨hj,h⟩)
    have he := mt Nat.squarefree_iff_prime_squarefree.mpr hn
    push Not at he
    obtain ⟨p,hp,hd⟩ := he
    have hpd := (dvd_mul_right p p).trans hd
    exact ⟨p,mem_Ioc.mpr ⟨noSmall hp hj hpd,
      (Nat.le_of_dvd (mem_progression.mp hj).1 hpd).trans (mem_progression.mp hj).2.1⟩,hd⟩
  have hbadAvoid : ∑ j ∈ Q, w j ≤ (∑ j ∈ G, w j) +
      ∑ p ∈ S, ∑ j ∈ Q.filter (p ∣ ·), w j := by
    have hsub : G ⊆ Q := fun j hj => by
      obtain ⟨ha,h⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨ha,h.1⟩
    apply sum_le_good_add_bad Q G S (fun p j => p ∣ j) w
      (fun j => by dsimp [w]; positivity) hsub
    intro j hj hnot
    by_contra! h
    have hq := mem_filter.mp hj
    exact hnot (mem_filter.mpr ⟨hq.1,hq.2,h⟩)
  have hSq : ∑ p ∈ Ioc 100 X, ∑ j ∈ A.filter (p*p ∣ ·), w j ≤ C/100 := by
    calc
      _ ≤ ∑ p ∈ Ioc 100 X, C*((1:ℝ)/(p:ℝ)^2) := by
        apply sum_le_sum
        intro p hp
        have hp0 : 0 < p := by have := (mem_Ioc.mp hp).1; omega
        simpa only [Nat.cast_mul, pow_two, mul_one_div] using hbound (p*p) (Nat.mul_pos hp0 hp0)
      _ = C * (∑ p ∈ Ioc 100 X, (1:ℝ)/(p:ℝ)^2) := by rw [mul_sum]
      _ ≤ _ := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left
          (reciprocal_square_sum_le _ (fun p hp => (mem_Ioc.mp hp).1)) hC
  have hAv : ∑ p ∈ S, ∑ j ∈ Q.filter (p ∣ ·), w j ≤ C/100 := by
    calc
      _ ≤ ∑ p ∈ S, C * (p:ℝ)⁻¹ := by
        apply sum_le_sum
        intro p hp
        rw [← div_eq_mul_inv]
        refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by dsimp [w]; positivity))
          (hbound p (hS p hp))
        exact filter_subset_filter _ (filter_subset _ _)
      _ = C * (∑ p ∈ S, (p:ℝ)⁻¹) := by rw [mul_sum]
      _ ≤ _ := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hs hC
  have hAP := progression_sum_ge M X hM
  change (Real.log X - Real.log M) / M ≤ ∑ j ∈ A, w j at hAP
  have hlow : (3/4:ℝ)*(Real.log X/M) ≤ (Real.log X - Real.log M) / M := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  change (7/10:ℝ)*(Real.log X/M) ≤ ∑ j ∈ G, w j
  dsimp [C] at hSq hAv hC
  linarith

private theorem roughProgression_divisible_sum_le {M X k : ℕ} {S : Finset ℕ} (hM : 0 < M)
    (hk : 0 < k) (hX : (M : ℝ) + 1 ≤ Real.log X) :
    ∑ j ∈ (roughProgression M X S).filter (k ∣ ·), (j : ℝ)⁻¹ ≤
      (2 * (Real.log X / M))/k := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity))
    (progression_divisible_sum_le_scaled hM hk hX)
  exact filter_subset_filter _ (by unfold roughProgression; exact filter_subset _ _)

theorem roughPairs_sum_ge {M X Y : ℕ} {S : Finset ℕ} (hM : 0 < M)
    (hWheel : ∀ p : ℕ, p.Prime → p ≤ 100 → p ∣ M)
    (hS : ∀ p ∈ S, 0 < p) (hs : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ 1/100)
    (hX : (M : ℝ) + 1 ≤ Real.log X) (hY : (M : ℝ) + 1 ≤ Real.log Y)
    (hX' : 4 * Real.log M ≤ Real.log X) (hY' : 4 * Real.log M ≤ Real.log Y) :
    Real.log X * Real.log Y / (4 * (M : ℝ)^2) ≤
      ∑ uv ∈ roughPairs M X Y S, (uv.1 : ℝ)⁻¹ * (uv.2 : ℝ)⁻¹ := by
  let Q := roughProgression M X S
  let R := roughProgression M Y S
  let G := roughPairs M X Y S
  let w (uv : ℕ × ℕ) := (uv.1 : ℝ)⁻¹ * (uv.2 : ℝ)⁻¹
  let LX := Real.log X/M
  let LY := Real.log Y/M
  have hw (uv : ℕ × ℕ) : 0 ≤ w uv := by dsimp [w]; positivity
  have hLX : 0 ≤ LX := div_nonneg (by linarith) (by positivity)
  have hLY : 0 ≤ LY := div_nonneg (by linarith) (by positivity)
  have hcover : ∑ uv ∈ Q ×ˢ R, w uv ≤ (∑ uv ∈ G, w uv) +
      ∑ p ∈ Ioc 100 X, ∑ uv ∈ (Q ×ˢ R).filter
        (fun uv => p ∣ uv.1 ∧ p ∣ uv.2), w uv := by
    apply sum_le_good_add_bad (Q ×ˢ R) G (Ioc 100 X) (fun p uv => p∣uv.1 ∧ p∣uv.2) w hw
      (filter_subset _ _)
    rintro ⟨u,v⟩ huv hnot
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    have hnotcop : ¬u.Coprime v := fun h => hnot (mem_roughPairs.mpr ⟨hu,hv,h⟩)
    obtain ⟨p,hp,hpu,hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnotcop
    have hpM := hp.coprime_iff_not_dvd.mp ((coprime_of_mem_roughProgression hu).of_dvd_left hpu)
    have hplo : 100 < p := by by_contra! h; exact hpM (hWheel p hp h)
    obtain ⟨hu0,huX,-⟩ := mem_roughProgression.mp hu
    have hph : p ≤ X := (Nat.le_of_dvd hu0 hpu).trans huX
    exact ⟨p, mem_Ioc.mpr ⟨hplo,hph⟩, hpu,hpv⟩
  have hbad : ∑ p ∈ Ioc 100 X, ∑ uv ∈ (Q ×ˢ R).filter
        (fun uv => p ∣ uv.1 ∧ p ∣ uv.2), w uv ≤ (4*LX*LY)/100 := by
    calc
      _ ≤ ∑ p ∈ Ioc 100 X, (4*LX*LY)*((1:ℝ)/(p:ℝ)^2) := by
        apply sum_le_sum
        intro p hp
        have hp0 : 0 < p := by have := (mem_Ioc.mp hp).1; omega
        have heq : (Q ×ˢ R).filter (fun uv => p ∣ uv.1 ∧ p ∣ uv.2) =
            Q.filter (p∣·) ×ˢ R.filter (p∣·) := by
          ext uv
          simp only [mem_filter, mem_product]
          tauto
        rw [heq, sum_product]
        simp only [w, ← mul_sum, ← sum_mul]
        have hx : ∑ x ∈ Q.filter (p ∣ ·), (x:ℝ)⁻¹ ≤ 2*LX/p :=
          roughProgression_divisible_sum_le (S := S) hM hp0 hX
        have hy : ∑ y ∈ R.filter (p ∣ ·), (y:ℝ)⁻¹ ≤ 2*LY/p :=
          roughProgression_divisible_sum_le (S := S) hM hp0 hY
        refine (mul_le_mul hx hy (sum_nonneg (fun y _ => by positivity)) (by positivity)).trans_eq ?_
        have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp0.ne'
        field_simp
        ring
      _ = (4*LX*LY) * ∑ p ∈ Ioc 100 X, (1:ℝ)/(p:ℝ)^2 := by rw [mul_sum]
      _ ≤ _ := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left
          (reciprocal_square_sum_le _ (fun p hp => (mem_Ioc.mp hp).1)) (by positivity)
  have hx : (7/10:ℝ)*LX ≤ ∑ x ∈ Q, (x:ℝ)⁻¹ :=
    roughProgression_sum_ge hM hWheel hS hs hX hX'
  have hy : (7/10:ℝ)*LY ≤ ∑ y ∈ R, (y:ℝ)⁻¹ :=
    roughProgression_sum_ge hM hWheel hS hs hY hY'
  have hprod : ((7/10:ℝ)*LX) * ((7/10:ℝ)*LY) ≤ ∑ uv ∈ Q ×ˢ R, w uv := by
    rw [sum_product]
    simp only [w, ← mul_sum, ← sum_mul]
    exact mul_le_mul hx hy (by positivity) (sum_nonneg (fun x _ => by positivity))
  have heq : Real.log X * Real.log Y / (4 * (M:ℝ)^2) = LX * LY / 4 := by
    dsimp [LX,LY]
    have hm : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp
  rw [heq]
  change LX * LY / 4 ≤ ∑ uv ∈ G, w uv
  linarith only [hcover,hbad,hprod,mul_nonneg hLX hLY]

/-- The lower bound is uniform in the finite set of exceptional denominators. -/
theorem eventually_roughPairs_mass (M : ℕ) (hM : 0 < M)
    (hWheel : ∀ p : ℕ, p.Prime → p ≤ 100 → p ∣ M) :
    ∃ N : ℕ, ∀ X ≥ N, ∀ Y ≥ N, ∀ S : Finset ℕ,
      (∀ p ∈ S, 0 < p) → (∑ p ∈ S, (p : ℝ)⁻¹) ≤ 1/100 →
      Real.log X * Real.log Y / (4 * (M : ℝ)^2) ≤
        ∑ uv ∈ roughPairs M X Y S, (uv.1 : ℝ)⁻¹ * (uv.2 : ℝ)⁻¹ := by
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he : ∀ᶠ X : ℕ in atTop, max ((M : ℝ)+1) (4*Real.log M) ≤ Real.log X :=
    ht.eventually (eventually_ge_atTop _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨N, ?_⟩
  intro X hX Y hY S hS hs
  obtain ⟨hx,hx'⟩ := max_le_iff.mp (hN X hX)
  obtain ⟨hy,hy'⟩ := max_le_iff.mp (hN Y hY)
  exact roughPairs_sum_ge hM hWheel hS hs hx hy hx' hy'

#print axioms progression_divisible_sum_le
#print axioms eventually_roughPairs_mass

end Erdos1052Selberg
