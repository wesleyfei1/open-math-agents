import LeafWeights
import OMAReductions.R_Erdos1052_erdos_1052_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! Bounds on the terminal product for a single repeated prime base. -/

namespace Erdos1052SingleLeaf

open Finset Erdos1052LeafWeights

private theorem rectangle_weight_le (r : ℕ) (hr : 2 ≤ r) (S : Finset (ℕ × ℕ)) :
    (∑ x ∈ S, (1 / (2 : ℚ)) ^ x.1 * (1 / (r : ℚ)) ^ x.2) ≤
      2 * ((r : ℚ) / ((r : ℚ) - 1)) := by
  let I := S.image Prod.fst
  let J := S.image Prod.snd
  have hsub : S ⊆ I ×ˢ J :=
    fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
  have hi :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.geom_inv_le
      (z := 2) (by decide) I
  have hj :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.geom_inv_le hr J
  norm_num at hi
  calc
    _ ≤ ∑ x ∈ I ×ˢ J, (1 / (2 : ℚ)) ^ x.1 * (1 / (r : ℚ)) ^ x.2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (∑ i ∈ I, (1 / (2 : ℚ)) ^ i) * (∑ j ∈ J, (1 / (r : ℚ)) ^ j) := by
      rw [sum_product]
      simp_rw [← mul_sum]
      rw [← sum_mul]
    _ ≤ _ := mul_le_mul hi hj (sum_nonneg (fun _ _ => by positivity)) (by norm_num)

private theorem shifted_loss_le (r I J : ℕ) (hr : 2 ≤ r) (L : Finset ℕ)
    (hL : ∀ p ∈ L, ∃ i j : ℕ, p + 1 = 2 ^ (i + 1 + I) * r ^ (j + J)) :
    (∑ p ∈ L, terminalLoss p) ≤
      ((1 / (2 : ℚ)) ^ I * (1 / (r : ℚ)) ^ J) * (2 * ((r : ℚ) / ((r : ℚ) - 1))) := by
  classical
  let e (p : ℕ) : ℕ × ℕ :=
    if hp : p ∈ L then ((hL p hp).choose, (hL p hp).choose_spec.choose) else (0, 0)
  have he (p : ℕ) (hp : p ∈ L) :
      p + 1 = 2 ^ ((e p).1 + 1 + I) * r ^ ((e p).2 + J) := by
    simpa only [e, dif_pos hp] using (hL p hp).choose_spec.choose_spec
  have hinj : Set.InjOn e ↑L := by
    intro p hp q hq hh
    have hp' := he p hp
    rw [hh, ← he q hq] at hp'
    omega
  have hreal (p : ℕ) (hp : p ∈ L) :
      terminalLoss p =
        ((1 / (2 : ℚ)) ^ I * (1 / (r : ℚ)) ^ J) *
          ((1 / (2 : ℚ)) ^ (e p).1 * (1 / (r : ℚ)) ^ (e p).2) := by
    have hc : (p : ℚ) + 1 = (2 : ℚ) ^ ((e p).1 + 1 + I) * (r : ℚ) ^ ((e p).2 + J) := by
      exact_mod_cast he p hp
    unfold terminalLoss
    rw [hc]
    simp only [pow_add, pow_one, div_pow, one_pow]
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
    ring
  calc
    _ = ((1 / (2 : ℚ)) ^ I * (1 / (r : ℚ)) ^ J) *
        ∑ x ∈ L.image e, (1 / (2 : ℚ)) ^ x.1 * (1 / (r : ℚ)) ^ x.2 := by
      rw [sum_image hinj, mul_sum]
      exact sum_congr rfl hreal
    _ ≤ _ := mul_le_mul_of_nonneg_left (rectangle_weight_le r hr _) (by positivity)

private theorem loss_outside_rectangle (r : ℕ) (hr : 2 ≤ r) (L : Finset ℕ)
    (hL : ∀ p ∈ L, ∃ i j : ℕ, p + 1 = 2 ^ (i + 1) * r ^ j ∧ (4 ≤ i ∨ 3 ≤ j)) :
    (∑ p ∈ L, terminalLoss p) ≤
      ((1 / (2 : ℚ)) ^ 4 + (1 / (r : ℚ)) ^ 3) * (2 * ((r : ℚ) / ((r : ℚ) - 1))) := by
  classical
  let P (p : ℕ) := ∃ i j : ℕ, p + 1 = 2 ^ (i + 1 + 4) * r ^ (j + 0)
  have ha := shifted_loss_le r 4 0 hr (L.filter P) (fun p hp => (mem_filter.mp hp).2)
  have hb := shifted_loss_le r 0 3 hr (L.filter (fun p => ¬ P p)) (by
    intro p hp
    obtain ⟨hp, hn⟩ := mem_filter.mp hp
    obtain ⟨i, j, hshape, hi | hj⟩ := hL p hp
    · exfalso
      apply hn
      exact ⟨i - 4, j, by simpa only [Nat.add_zero, show i - 4 + 1 + 4 = i + 1 by omega]⟩
    · exact ⟨i, j - 3, by simpa only [Nat.add_zero, Nat.sub_add_cancel hj]⟩)
  rw [← sum_filter_add_sum_filter_not L P terminalLoss]
  simpa only [pow_zero, mul_one, one_mul, add_mul] using add_le_add ha hb

private theorem product_ge_rectangle (r : ℕ) (hr : 2 ≤ r) (L H : Finset ℕ)
    (hp : ∀ p ∈ L, 1 ≤ p) (hpH : ∀ p ∈ H, 1 ≤ p)
    (hshape : ∀ p ∈ L, ∃ i j : ℕ, p + 1 = 2 ^ (i + 1) * r ^ j)
    (hH : ∀ p ∈ L, ∀ i < 4, ∀ j < 3, p + 1 = 2 ^ (i + 1) * r ^ j → p ∈ H) :
    let T := ((1 / (2 : ℚ)) ^ 4 + (1 / (r : ℚ)) ^ 3) *
      (2 * ((r : ℚ) / ((r : ℚ) - 1)))
    (∏ p ∈ H, terminalFactor p) * (1 - T) ≤ ∏ p ∈ L, terminalFactor p := by
  intro T
  have hf0 (p : ℕ) (h : 1 ≤ p) : 0 ≤ terminalFactor p := by
    have hq : (1 : ℚ) ≤ p := by exact_mod_cast h
    unfold terminalFactor
    positivity
  have hf1 (p : ℕ) : terminalFactor p ≤ 1 := by
    unfold terminalFactor
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hfirst : (∏ p ∈ H, terminalFactor p) ≤ ∏ p ∈ L ∩ H, terminalFactor p :=
    prod_le_prod_of_subset_of_le_one inter_subset_right
      (fun p hp => hf0 p (hpH p hp)) (fun p _ _ => hf1 p)
  have hsecond : 1 - T ≤ ∏ p ∈ L \ H, terminalFactor p := by
    have ht := loss_outside_rectangle r hr (L \ H) (by
      intro p hp'
      obtain ⟨hp', hnot⟩ := mem_sdiff.mp hp'
      obtain ⟨i, j, h⟩ := hshape p hp'
      refine ⟨i, j, h, ?_⟩
      by_contra! hb
      exact hnot (hH p hp' i hb.1 j hb.2 h))
    exact (sub_le_sub_left ht 1).trans (terminal_deficit _ (fun p hp' => hp p (mem_sdiff.mp hp').1))
  have htail : 0 ≤ ∏ p ∈ L \ H, terminalFactor p :=
    prod_nonneg (fun p hp' => hf0 p (hp p (mem_sdiff.mp hp').1))
  have hhead : 0 ≤ ∏ p ∈ H, terminalFactor p :=
    prod_nonneg (fun p hp' => hf0 p (hpH p hp'))
  rw [← prod_inter_mul_prod_sdiff L H terminalFactor]
  exact (mul_le_mul_of_nonneg_left hsecond hhead).trans (mul_le_mul_of_nonneg_right hfirst htail)

private def headFive : Finset ℕ := {7, 19, 79, 199}

private def headSeven : Finset ℕ := {13, 97}

set_option maxRecDepth 10000 in
private theorem head_five_check : ∀ i : Fin 4, ∀ j : Fin 3,
    let p := 2 ^ (i.val + 1) * 5 ^ j.val - 1
    p.Prime → p % 3 = 1 → p ≠ 5 → p ∈ headFive := by
  decide

set_option maxRecDepth 10000 in
private theorem head_seven_check : ∀ i : Fin 4, ∀ j : Fin 3,
    let p := 2 ^ (i.val + 1) * 7 ^ j.val - 1
    p.Prime → p % 3 = 1 → p ≠ 7 → p ∈ headSeven := by
  decide

/-- A uniform lower bound on the reciprocal terminal product for five and seven. -/
theorem terminal_product_ge_sixty_seven_div_one_twenty_five
    (r : ℕ) (hr : r = 5 ∨ r = 7) (L : Finset ℕ)
    (hL : ∀ p ∈ L, p.Prime ∧ p % 3 = 1 ∧ p ≠ r ∧
      ∃ i j : ℕ, p + 1 = 2 ^ (i + 1) * r ^ j) :
    (67 : ℚ) / 125 ≤ ∏ p ∈ L, terminalFactor p := by
  have hp (p : ℕ) (h : p ∈ L) : 1 ≤ p := (hL p h).1.one_lt.le
  have hs (p : ℕ) (h : p ∈ L) : ∃ i j : ℕ, p + 1 = 2 ^ (i + 1) * r ^ j := (hL p h).2.2.2
  rcases hr with rfl | rfl
  · apply le_trans _ (product_ge_rectangle 5 (by decide) L headFive hp _ hs _)
    · norm_num [headFive, prod_insert, terminalFactor]
    · intro p hp'
      simp only [headFive, mem_insert, mem_singleton] at hp'
      rcases hp' with rfl | rfl | rfl | rfl <;> decide
    · intro p hp' i hi j hj h
      obtain ⟨hpr, hmod, hne, _⟩ := hL p hp'
      have hh := head_five_check ⟨i, hi⟩ ⟨j, hj⟩
      dsimp only at hh
      rw [← h, Nat.add_sub_cancel] at hh
      exact hh hpr hmod hne
  · apply le_trans _ (product_ge_rectangle 7 (by decide) L headSeven hp _ hs _)
    · norm_num [headSeven, prod_insert, terminalFactor]
    · intro p hp'
      simp only [headSeven, mem_insert, mem_singleton] at hp'
      rcases hp' with rfl | rfl <;> decide
    · intro p hp' i hi j hj h
      obtain ⟨hpr, hmod, hne, _⟩ := hL p hp'
      have hh := head_seven_check ⟨i, hi⟩ ⟨j, hj⟩
      dsimp only at hh
      rw [← h, Nat.add_sub_cancel] at hh
      exact hh hpr hmod hne

/-- The reciprocal terminal product exceeds the bound allowed by a binary
exponent at least six and a single repeated base equal to five or seven. -/
theorem terminal_product_gt (r : ℕ) (hr : r = 5 ∨ r = 7) (L : Finset ℕ)
    (hL : ∀ p ∈ L, p.Prime ∧ p % 3 = 1 ∧ p ≠ r ∧
      ∃ i j : ℕ, p + 1 = 2 ^ (i + 1) * r ^ j) :
    (65 / 128 : ℚ) * (1 + 1 / (r : ℚ)^2) < ∏ p ∈ L, terminalFactor p := by
  apply lt_of_lt_of_le _ (terminal_product_ge_sixty_seven_div_one_twenty_five r hr L hL)
  rcases hr with rfl | rfl <;> norm_num

private theorem shape_of_single_base {p r : ℕ} (hodd : Odd p) (hr : r ≠ 2)
    (hsub : (p + 1).primeFactors ⊆ {2, r}) :
    ∃ i j : ℕ, p + 1 = 2 ^ (i + 1) * r ^ j := by
  have hd : 2 ∣ p + 1 := even_iff_two_dvd.mp hodd.add_one
  have hne : p + 1 ≠ 0 := by omega
  have hpos := Nat.prime_two.factorization_pos_of_dvd hne hd
  have hprod := Nat.prod_primeFactors_pow_factorization hne
  have hsup : (∏ q ∈ (p + 1).primeFactors, q ^ (p + 1).factorization q) =
      ∏ q ∈ ({2, r} : Finset ℕ), q ^ (p + 1).factorization q := by
    apply prod_subset hsub
    intro q _ hq
    have hz : (p + 1).factorization q = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    simp [hz]
  rw [hsup, prod_insert (by simpa using hr.symm), prod_singleton] at hprod
  refine ⟨(p + 1).factorization 2 - 1, (p + 1).factorization r, ?_⟩
  rw [show (p + 1).factorization 2 - 1 + 1 = (p + 1).factorization 2 by omega]
  exact hprod

theorem ordinary_product_gt_of_single_repeated {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬ 3 ∣ n) (hr : r = 5 ∨ r = 7) (hrepeated : repeated n = {r}) :
    (65 / 128 : ℚ) * (1 + 1 / (r : ℚ)^2) <
      ∏ p ∈ ordinary n, (p : ℚ) / ((p : ℚ) + 1) := by
  have hr2 : r ≠ 2 := by rcases hr with rfl | rfl <;> decide
  have hrep : r ∈ repeated n := by simp [hrepeated]
  obtain ⟨hrprime, _, hrdvd⟩ := (mem_repeated hn.2.ne').mp hrep
  have hre := (hrprime.pow_dvd_iff_le_factorization hn.2.ne').mp hrdvd
  refine (terminal_product_gt r hr (terminals n) ?_).trans_le
    (inverse_ordinary_ge_terminal_product hn)
  intro p hp
  obtain ⟨hord, hsub⟩ := mem_filter.mp hp
  obtain ⟨hpf, hp2, he⟩ := mem_ordinary.mp hord
  have hpr := Nat.prime_of_mem_primeFactors hpf
  have h3p : ¬ 3 ∣ p := fun hd => hthree (hd.trans (Nat.dvd_of_mem_primeFactors hpf))
  have h3p1 : ¬ 3 ∣ p + 1 := by
    intro hd
    have hq : 3 ∣ 1 + p ^ n.factorization p := by simpa [he, Nat.add_comm] using hd
    have hprod := hq.trans (dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hpf)
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hprod
    exact hthree ((Nat.prime_three.dvd_mul.mp hprod).resolve_left (by decide))
  have hmod : p % 3 = 1 := by omega
  have hpne : p ≠ r := by intro hh; rw [hh] at he; omega
  rw [hrepeated] at hsub
  exact ⟨hpr, hmod, hpne, shape_of_single_base (hpr.odd_of_ne_two hp2) hr2 hsub⟩

#print axioms terminal_product_ge_sixty_seven_div_one_twenty_five
#print axioms terminal_product_gt
#print axioms ordinary_product_gt_of_single_repeated

end Erdos1052SingleLeaf
