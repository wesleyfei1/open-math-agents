import TerminalBox

/-! Reduction to three ordered repeated bases and the exact upper bound
on the improved terminal product. -/
namespace Erdos1052LeafWeights

open Finset

theorem triple_prescription_of_card_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3 ∣ n) (hcard : (repeated n).card = 3) :
    ∃ r s t : ℕ, r.Prime ∧ s.Prime ∧ t.Prime ∧ 5≤r ∧ r<s ∧ s<t ∧ r<30 ∧ t<512 ∧
      (1:ℚ)/10 < 1/(r:ℚ)+1/(s:ℚ)+1/(t:ℚ) ∧ repeated n = {r,s,t} := by
  let R := repeated n
  have Rpos : R.Nonempty := card_pos.mp (by change 0 < (repeated n).card; omega)
  let r := R.min' Rpos
  have hr : r ∈ R := min'_mem _ _
  let R₁ := R.erase r
  have hcard₁ : R₁.card = 2 := by simp [R₁,R,card_erase_of_mem hr,hcard]
  have R₁pos : R₁.Nonempty := card_pos.mp (by omega)
  let s := R₁.min' R₁pos
  have hs₁ : s ∈ R₁ := min'_mem _ _
  have hs : s ∈ R := (mem_erase.mp hs₁).2
  let R₂ := R₁.erase s
  have hcard₂ : R₂.card = 1 := by rw [show R₂ = R₁.erase s from rfl, card_erase_of_mem hs₁,hcard₁]
  obtain ⟨t, ht⟩ := card_eq_one.mp hcard₂
  have ht₂ : t ∈ R₂ := by rw [ht]; simp
  have ht₁ : t ∈ R₁ := (mem_erase.mp ht₂).2
  have htR : t ∈ R := (mem_erase.mp ht₁).2
  have hrs : r<s := lt_of_le_of_ne (min'_le _ _ hs) (mem_erase.mp hs₁).1.symm
  have hst : s<t := lt_of_le_of_ne (min'_le _ _ ht₁) (mem_erase.mp ht₂).1.symm
  have hrt : r<t := hrs.trans hst
  have hF : repeated n = {r,s,t} := by
    change R = insert r (insert s {t})
    calc
      R = insert r R₁ := (insert_erase hr).symm
      _ = insert r (insert s R₂) := by rw [show insert s R₂ = R₁ from insert_erase hs₁]
      _ = _ := by rw [ht]
  obtain ⟨hpr, hr2, hrD⟩ := (mem_repeated hn.2.ne').mp hr
  have hps := ((mem_repeated hn.2.ne').mp hs).1
  have hpt := ((mem_repeated hn.2.ne').mp htR).1
  have hr3 : r≠3 := by
    intro he
    rw [he] at hrD
    exact hthree ((dvd_pow_self 3 (by decide : 2 ≠ 0)).trans hrD)
  have hr4 : r≠4 := by intro he; rw [he] at hpr; norm_num at hpr
  have h5 : 5≤r := by have := hpr.two_le; omega
  have hm := repeated_mass_gt_one_div_ten_of_three_not_dvd_unconditional hn hthree
  rw [hF,sum_insert (by simp [hrs.ne,hrt.ne]),sum_pair hst.ne] at hm
  have hm' : (1:ℚ)/10 < 1/(r:ℚ)+1/(s:ℚ)+1/(t:ℚ) := by linarith
  have hr30 : r<30 := by
    by_contra! he
    have hrq : (30:ℚ) ≤ r := by exact_mod_cast he
    have hsq : (30:ℚ) ≤ s := by exact_mod_cast (by omega : 30 ≤ s)
    have htq : (30:ℚ) ≤ t := by exact_mod_cast (by omega : 30 ≤ t)
    have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<30) hrq
    have h₂ := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<30) hsq
    have h₃ := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<30) htq
    linarith
  have ht512 : t<512 := by
    have h := repeated_sdiff_pair_mass_gt hn hthree hrs hr hs
    have hf : repeated n \ ({r,s}:Finset ℕ) = {t} := by
      rw [hF]
      ext p
      simp only [mem_sdiff,mem_insert,mem_singleton]
      constructor
      · tauto
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), fun h' => h'.elim hrt.ne' hst.ne'⟩
    rw [hf,sum_singleton] at h
    by_contra! he
    have htq : (512:ℚ) ≤ t := by exact_mod_cast he
    exact (not_lt_of_ge (one_div_le_one_div_of_le (by norm_num) htq)) h
  exact ⟨r,s,t,hpr,hps,hpt,h5,hrs,hst,hr30,ht512,hm',hF⟩

/-- Exact upper bound for the improved terminal product without any
restriction on the number of repeated bases. -/
theorem improved_terminal_product_cap {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3 ∣ n) :
    (∏ p ∈ terminals n, improvedTerminalFactor p) ≤
      (65/128:ℚ) * ∏ r ∈ repeated n, (1+1/(r:ℚ)^2) := by
  let R := repeated n
  let P := ∏ r ∈ R, squareInverse r
  let Q := ∏ r ∈ R, (1+1/(r:ℚ)^2)
  have rpos (r : ℕ) (hr : r ∈ R) : (0:ℚ)<r := by
    exact_mod_cast ((mem_repeated hn.2.ne').mp hr).1.pos
  have hP : 0<P := prod_pos (fun r hr => by
    have := rpos r hr
    unfold squareInverse
    positivity)
  have hPQ : P*Q=1 := by
    dsimp [P,Q]
    rw [←prod_mul_distrib]
    apply prod_eq_one
    intro r hr
    have h0 := (rpos r hr).ne'
    unfold squareInverse
    field_simp
    ring
  have hRep : P ≤ ∏ r ∈ R, invFactor n r :=
    prod_le_prod (fun r hr => by unfold squareInverse; positivity) (fun _ hr => square_inverse_le hn hr)
  have hOrd := inverse_ordinary_ge_improved_terminal_product hn hthree
  have hOrd0 : 0 ≤ ∏ p ∈ terminals n, improvedTerminalFactor p :=
    prod_nonneg (fun p hp => improvedTerminalFactor_nonneg (terminal_member_facts hp).1.one_lt.le)
  have hb := inverse_binary_ge (binary_six_le_of_three_not_dvd hn hthree)
  norm_num at hb
  have hb0 : 0 ≤ invFactor n 2 := le_trans (by norm_num) hb
  have h := mul_le_mul (mul_le_mul hb hOrd hOrd0 hb0) hRep hP.le (mul_nonneg hb0 (hOrd0.trans hOrd))
  have hd2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd2,hn.2.ne'⟩
  rw [inverse_eq_binary_ordinary_repeated hn h2] at h
  have hpos : 0 < ((64:ℚ)/65)*P := mul_pos (by norm_num) hP
  have hquot : (∏ p ∈ terminals n, improvedTerminalFactor p) ≤ (1:ℚ)/2/(((64:ℚ)/65)*P) := by
    apply (le_div_iff₀ hpos).mpr
    calc
      _ = ((64:ℚ)/65)*(∏ p ∈ terminals n, improvedTerminalFactor p)*P := by ring
      _ ≤ _ := h
  refine hquot.trans_eq ?_
  apply (div_eq_iff hpos.ne').mpr
  change (1/2:ℚ) = ((65/128:ℚ)*Q)*((64/65:ℚ)*P)
  calc
    _ = (1/2:ℚ)*(P*Q) := by rw [hPQ]; ring
    _ = _ := by ring

#print axioms triple_prescription_of_card_three
#print axioms improved_terminal_product_cap

end Erdos1052LeafWeights
