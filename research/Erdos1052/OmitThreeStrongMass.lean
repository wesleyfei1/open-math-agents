import ParityMixed
import TerminalBox

/-! Modulo-3 parity and the improved terminal factor at 7 give a uniform
mass lower bound for all unitary perfect numbers omitting 3. -/
namespace Erdos1052LeafWeights

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_none)

private theorem improved_pure_product_ge (L : Finset ℕ)
    (hprime : ∀ p ∈ L, p.Prime) (hthree : 3 ∉ L)
    (hpure : ∀ p ∈ L, ∃ a : ℕ, p+1=2^a) :
    (187:ℚ)/256 ≤ ∏ p ∈ L, improvedTerminalFactor p := by
  let T := L.erase 7
  let S := insert 7 T
  have h7 : 7 ∉ T := notMem_erase _ _
  have hS (p : ℕ) (hp : p∈S) : p.Prime ∧ ∃ a : ℕ, p+1=2^a := by
    rcases mem_insert.mp hp with rfl|hp'
    · exact ⟨by decide,3,by decide⟩
    · have hm := (mem_erase.mp hp').2
      exact ⟨hprime p hm,hpure p hm⟩
  have h3 : 3∉S := by
    intro hp
    rcases mem_insert.mp hp with h|hp'
    · omega
    · exact hthree (mem_erase.mp hp').2
  have h := pure_mersenne_product_ge S (fun p hp => (hS p hp).1) h3 (fun p hp => (hS p hp).2)
  rw [show S = insert 7 T from rfl,prod_insert h7,
    show terminalFactor 7 = (3:ℚ)/4 by norm_num [terminalFactor]] at h
  have hlo : (11:ℚ)/12 ≤ ∏ p ∈ T, terminalFactor p := by linarith
  have heq : (∏ p ∈ T, terminalFactor p) = ∏ p ∈ T, improvedTerminalFactor p := by
    apply prod_congr rfl
    intro p hp
    simp [improvedTerminalFactor,(mem_erase.mp hp).1]
  rw [heq] at hlo
  have hsub : L ⊆ S := by
    intro p hp
    by_cases he : p=7
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨he,hp⟩)
  calc
    _ = ((51:ℚ)/64)*(11/12) := by norm_num
    _ ≤ ((51:ℚ)/64)*∏ p ∈ T, improvedTerminalFactor p :=
      mul_le_mul_of_nonneg_left hlo (by norm_num)
    _ = ∏ p ∈ S, improvedTerminalFactor p := by
      rw [show S = insert 7 T from rfl,prod_insert h7]
      norm_num [improvedTerminalFactor]
    _ ≤ _ := prod_le_prod_of_subset_of_le_one hsub
      (fun p hp => improvedTerminalFactor_nonneg (hS p hp).1.one_lt.le)
      (fun p _ _ => improvedTerminalFactor_le_one p)

/-- If 3 is absent, the reciprocal mass of repeated odd bases exceeds 1/6. -/
theorem repeated_mass_gt_one_div_six_of_three_not_dvd {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hthree : ¬3 ∣ n) :
    (1:ℚ)/6 < ∑ r ∈ repeated n, (1:ℚ)/r := by
  classical
  by_contra! ht
  let R := repeated n
  let mixed := (terminals n).filter (fun p => ∃ r ∈ R, r∣p+1)
  let pure := (terminals n).filter (fun p => ¬∃ r ∈ R, r∣p+1)
  have hR (r : ℕ) (hr : r ∈ R) := (mem_repeated hn.2.ne').mp hr
  have hNone := branch_none hn (fun r => mem_repeated (p := r) hn.2.ne') hthree
  have hM := mixed_terminal_loss_mod_three_le R mixed
    (fun r hr => ⟨(hR r hr).1,(hR r hr).2.1⟩)
    (fun p hp => by
      obtain ⟨hp',hh⟩ := mem_filter.mp hp
      obtain ⟨hpr,hp2,hsub⟩ := terminal_member_facts hp'
      obtain ⟨hpf,_,he⟩ := mem_ordinary.mp (mem_filter.mp hp').1
      exact ⟨hpr.odd_of_ne_two hp2,hNone.2.2.1 p hpf hp2 he,hsub,hh⟩)
    ht (by norm_num)
  have hM' : (∑ p ∈ mixed, 2/((p:ℚ)+1)) ≤ 4/15 := hM.trans (by norm_num)
  have hpure := improved_pure_product_ge pure
    (fun p hp => (terminal_member_facts (mem_filter.mp hp).1).1)
    (fun hp => hthree (Nat.dvd_of_mem_primeFactors
      (mem_ordinary.mp (mem_filter.mp (mem_filter.mp hp).1).1).1))
    (fun p hp => by
      apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime
      intro r hr hr2 hd
      obtain ⟨hp',hno⟩ := mem_filter.mp hp
      have h := (terminal_member_facts hp').2.2 (Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩)
      exact hno ⟨r,(mem_insert.mp h).resolve_left hr2,hd⟩)
  have hMixed : (11:ℚ)/15 ≤ ∏ p ∈ mixed, improvedTerminalFactor p := by
    have h := terminal_deficit mixed (fun p hp => (terminal_member_facts (mem_filter.mp hp).1).1.one_lt.le)
    unfold terminalLoss at h
    have hle := prod_le_prod (s := mixed) (f := terminalFactor) (g := improvedTerminalFactor)
      (fun p hp => by
        have hh : (1:ℚ) ≤ p := by
          exact_mod_cast (terminal_member_facts (mem_filter.mp hp).1).1.one_lt.le
        unfold terminalFactor
        positivity) (fun p _ => improvedTerminalFactor_ge p)
    linarith only [hM',h,hle]
  have hOrd : (187:ℚ)/256*(11/15) ≤ ∏ p ∈ ordinary n, (p:ℚ)/((p:ℚ)+1) := by
    have hs := prod_filter_mul_prod_filter_not (terminals n)
      (fun p => ∃ r ∈ R, r∣p+1) improvedTerminalFactor
    change (∏ p ∈ mixed, improvedTerminalFactor p)*(∏ p ∈ pure, improvedTerminalFactor p) =
      ∏ p ∈ terminals n, improvedTerminalFactor p at hs
    rw [mul_comm]
    calc
      _ ≤ (∏ p ∈ mixed, improvedTerminalFactor p)*(∏ p ∈ pure, improvedTerminalFactor p) :=
        mul_le_mul hMixed hpure (by norm_num) (by linarith)
      _ = _ := hs
      _ ≤ _ := inverse_ordinary_ge_improved_terminal_product hn hthree
  have hRep : (29:ℚ)/30 ≤ ∏ r ∈ R, invFactor n r := by
    have h := repeated_subset_inverse_ge hn hthree R (Subset.refl _)
    linarith
  have hBin := inverse_binary_ge (binary_six_le_of_three_not_dvd hn hthree)
  norm_num at hBin
  have hBin0 : 0 ≤ invFactor n 2 := le_trans (by norm_num) hBin
  have h := mul_le_mul (mul_le_mul hBin hOrd (by norm_num) hBin0) hRep
    (by norm_num) (mul_nonneg hBin0 (le_trans (by norm_num) hOrd))
  have hd2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd2,hn.2.ne'⟩
  rw [inverse_eq_binary_ordinary_repeated hn h2] at h
  norm_num at h

theorem exists_repeated_lt_six_mul_of_three_not_dvd {n K : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hthree : ¬3 ∣ n)
    (hK : (repeated n).card ≤ K) : ∃ p ∈ repeated n, p<6*K :=
  exists_lt_mul_of_reciprocal_mass (by decide)
    (repeated_mass_gt_one_div_six_of_three_not_dvd hn hthree) hK

#print axioms repeated_mass_gt_one_div_six_of_three_not_dvd
#print axioms exists_repeated_lt_six_mul_of_three_not_dvd

end Erdos1052LeafWeights
