import TwoBaseBounds
import PairHead

/-! The slack in the two-base terminal sieve remains positive after adding
a sufficiently light set of further repeated bases. -/
namespace Erdos1052LeafWeights

open Finset Erdos1052PairHead

private theorem repeated_ge_five {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3 ∣ n) (hq : q ∈ repeated n) : 5 ≤ q := by
  obtain ⟨hp,h2,hd⟩ := (mem_repeated hn.2.ne').mp hq
  have h3 : q ≠ 3 := by
    intro eq
    subst q
    exact hthree ((dvd_pow_self 3 (by decide : 2 ≠ 0)).trans hd)
  have h4 : q ≠ 4 := by intro eq; subst q; norm_num at hp
  have hlo := hp.two_le
  omega

/-- After removing any two distinct repeated bases, the remaining inverse
prime mass is still bounded away from zero. -/
theorem repeated_sdiff_pair_mass_gt {n r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3 ∣ n) (hrs : r<s) (hr : r ∈ repeated n) (hs : s ∈ repeated n) :
    (1:ℚ)/512 < ∑ q ∈ repeated n \ ({r,s}:Finset ℕ), (1:ℚ)/q := by
  classical
  let R := repeated n
  let Q : Finset ℕ := {r,s}
  let U := R \ Q
  let t := ∑ q ∈ U, (1:ℚ)/q
  change 1/512 < t
  by_contra! ht
  have hR (p : ℕ) (hp : p ∈ R) := (mem_repeated hn.2.ne').mp hp
  have hQ : Q ⊆ R := by
    intro q hq
    simp only [Q,mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl <;> assumption
  have hQu : Q ∪ U = R := by
    ext p
    simp only [mem_union,U,mem_sdiff]
    exact ⟨fun h => h.elim (fun q => hQ q) And.left, fun h => by
      by_cases b : p ∈ Q
      · exact Or.inl b
      · exact Or.inr ⟨h,b⟩⟩
  have hdis : Disjoint Q U := disjoint_left.mpr (fun p hp hq => (mem_sdiff.mp hq).2 hp)
  have hsum := sum_union (f := fun q : ℕ => (1:ℚ)/q) hdis
  rw [hQu, show Q = {r,s} from rfl, sum_pair hrs.ne] at hsum
  change (∑ q ∈ R, (1:ℚ)/q) = _ + t at hsum
  have hm := repeated_mass_gt_one_div_ten_of_three_not_dvd_unconditional hn hthree
  have hab : (1:ℚ)/10 - 1/512 < 1/(r:ℚ)+1/(s:ℚ) := by
    change (1:ℚ)/10 < ∑ q ∈ R, (1:ℚ)/q at hm
    linarith
  have hrP := (hR r hr).1
  have hsP := (hR s hs).1
  have h5 := repeated_ge_five hn hthree hr
  have h7 : 7 ≤ s := by
    by_contra! h
    have he : s = 6 := by omega
    rw [he] at hsP
    norm_num at hsP
  have hr20 : r < 20 := by
    by_contra! he
    have hr23 : 23 ≤ r := by
      by_contra! hb
      interval_cases r <;> norm_num at hrP
    have hrq : (23:ℚ) ≤ r := by exact_mod_cast hr23
    have hsq : (23:ℚ) ≤ s := by exact_mod_cast (by omega : 23 ≤ s)
    have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 23) hrq
    have h2 := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 23) hsq
    linarith
  have hs256 : s < 512 := by
    have hsEr : s ∈ R.erase r := mem_erase.mpr ⟨hrs.ne',hs⟩
    have he : (R.erase r).erase s = U := by
      ext q
      simp only [U,Q,mem_sdiff,mem_insert,mem_singleton,mem_erase,not_or]
      tauto
    have hsum₁ := sum_erase_add (s := R.erase r) (f := fun q => (1:ℚ)/q) hsEr
    rw [he] at hsum₁
    have hmass₁ := repeated_erase_mass_gt_one_div_two_fifty_six_of_three_not_dvd (r := r) hn hthree
    change (1:ℚ)/256 < ∑ q ∈ R.erase r, (1:ℚ)/q at hmass₁
    change t + 1/(s:ℚ) = _ at hsum₁
    by_contra! hb
    have hsq : (512:ℚ) ≤ s := by exact_mod_cast hb
    have hd := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 512) hsq
    linarith

  let far := (terminals n).filter (fun p => ∃ q ∈ U, q ∣ p+1)
  let near := (terminals n).filter (fun p => ¬∃ q ∈ U, q ∣ p+1)
  have hns (p : ℕ) (hp : p ∈ near) : (p+1).primeFactors ⊆ insert 2 Q := by
    intro q hq
    have hBase := (terminal_member_facts (mem_filter.mp hp).1).2.2 hq
    rcases mem_insert.mp hBase with rfl|hqr
    · exact mem_insert_self ..
    · by_cases hqq : q ∈ Q
      · exact mem_insert_of_mem hqq
      · exact ((mem_filter.mp hp).2 ⟨q,mem_sdiff.mpr ⟨hqr,hqq⟩,Nat.dvd_of_mem_primeFactors hq⟩).elim
  have hshape (p : ℕ) (hp : p ∈ near) :=
    shape_of_terminal_with_two_anchors hn hthree hrs hr hs (mem_filter.mp hp).1 (hns p hp)
  have hRect := terminal_product_ge_of_pair_head r s hrP hsP h5 hrs near (pairHead r s)
    (fun p hp => ⟨(hshape p hp).1.one_lt.le,hns p hp,(hshape p hp).2.2.2.2⟩)
    (fun p hp => (one_lt_of_mem_pairHead hp).le)
    (fun p hp i j k hi hj hk he => by
      obtain ⟨hpr,hmod,hpr',hps',_⟩ := hshape p hp
      exact mem_pairHead_of_exponents hpr hmod hpr' hps' hi hj hk he)
  have hSlack := pairHead_product_slack hrP hsP h5 hrs hr20 hs256 hab
  unfold pairTailBound at hSlack
  let A : ℚ := (65/128:ℚ)*(1+1/(r:ℚ)^2)*(1+1/(s:ℚ)^2)
  have hNear : A+47/10000 ≤ ∏ p ∈ near, terminalFactor p :=
    (hSlack.trans_le hRect).le

  have h5q : (5:ℚ) ≤ r := by exact_mod_cast h5
  have h7q : (7:ℚ) ≤ s := by exact_mod_cast h7
  have hpR : 0 < (r:ℚ) := by positivity
  have hpS : 0 < (s:ℚ) := by positivity
  have hUp : (∏ q ∈ insert 2 R, (q:ℚ)/((q:ℚ)-1)) ≤ 2*((5/4)*(7/6))*(512/511) := by
    have hn2 : 2 ∉ R := fun hq => (hR 2 hq).2.1 rfl
    rw [prod_insert hn2, ← hQu, prod_union hdis, show Q = {r,s} from rfl, prod_pair hrs.ne]
    have hq₁ : (r:ℚ)/((r:ℚ)-1) ≤ 5/4 := by
      apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
      linarith
    have hq₂ : (s:ℚ)/((s:ℚ)-1) ≤ 7/6 := by
      apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
      linarith
    have hl₁ : 0 ≤ (r:ℚ)/((r:ℚ)-1) := div_nonneg hpR.le (by linarith)
    have hl₂ : 0 ≤ (s:ℚ)/((s:ℚ)-1) := div_nonneg hpS.le (by linarith)
    have hU := euler_product_le U (fun q hq => (hR q (mem_sdiff.mp hq).1).1)
      (b := (1:ℚ)/512) ht (by norm_num)
    have hU0 : 0 ≤ ∏ q ∈ U, (q:ℚ)/((q:ℚ)-1) := by
      apply prod_nonneg
      intro q hq
      have hh : (2:ℚ) ≤ q := by exact_mod_cast (hR q (mem_sdiff.mp hq).1).1.two_le
      exact div_nonneg (by linarith) (by linarith)
    have hU' := hU.trans (by norm_num : (1:ℚ)/(1-1/512) ≤ 512/511)
    have h := mul_le_mul (mul_le_mul hq₁ hq₂ hl₂ (by norm_num)) hU' hU0 (by norm_num)
    calc
      _ ≤ ((2:ℚ)/((2:ℚ)-1)) * ((5/4)*(7/6)*(512/511)) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by norm_num
  have hB (q : ℕ) (hq : q ∈ insert 2 R) : q.Prime := by
    rcases mem_insert.mp hq with rfl|h
    · exact Nat.prime_two
    · exact (hR q h).1
  have hP0 : 0 ≤ ∏ q ∈ insert 2 R, (q:ℚ)/((q:ℚ)-1) := by
    apply prod_nonneg
    intro q hq
    have hh : (2:ℚ) ≤ q := by exact_mod_cast (hB q hq).two_le
    exact div_nonneg (by linarith) (by linarith)
  have hFar := marked_terminal_loss_le (insert 2 R) U far hB
    (fun q hq => let h := hR q (mem_sdiff.mp hq).1; ⟨h.1,h.2.1⟩)
    (fun p hp => by
      obtain ⟨hp',hp''⟩ := mem_filter.mp hp
      obtain ⟨hpr,hne,hsub⟩ := terminal_member_facts hp'
      exact ⟨hpr.odd_of_ne_two hne,hsub,hp''⟩)
  have hFarBound : (∑ p ∈ far, (2:ℚ)/((p:ℚ)+1)) ≤ 35/6132 :=
    hFar.trans ((mul_le_mul ht hUp hP0 (by norm_num)).trans (by norm_num))
  have hD := terminal_deficit far (fun p hp => (terminal_member_facts (mem_filter.mp hp).1).1.one_lt.le)
  unfold terminalLoss at hD
  have hFarProd : 1-(35:ℚ)/6132 ≤ ∏ p ∈ far, terminalFactor p := by linarith
  let C := (A+47/10000)*(1-35/6132)
  have hA0 : 0 < A := by dsimp [A]; positivity
  have hC0 : 0 ≤ C := mul_nonneg (by linarith) (by norm_num)
  have hOrd : C ≤ ∏ p ∈ ordinary n, (p:ℚ)/((p:ℚ)+1) := by
    have hsplit := prod_filter_mul_prod_filter_not (terminals n)
      (fun p => ∃ q ∈ U, q ∣ p+1) terminalFactor
    change (∏ p ∈ far, terminalFactor p) * (∏ p ∈ near, terminalFactor p) =
      ∏ p ∈ terminals n, terminalFactor p at hsplit
    calc
      _ = (1-35/6132)*(A+47/10000) := mul_comm _ _
      _ ≤ (∏ p ∈ far, terminalFactor p) * (∏ p ∈ near, terminalFactor p) :=
        mul_le_mul hFarProd hNear (by linarith) (by linarith)
      _ = _ := hsplit
      _ ≤ _ := inverse_ordinary_ge_terminal_product hn

  have hAmax : A ≤ (27:ℚ)/50 := by
    have h1 : 1 + 1/(r:ℚ)^2 ≤ 1+1/25 := by
      have hr25 : (25:ℚ) ≤ (r:ℚ)^2 := by nlinarith [mul_nonneg hpR.le (sub_nonneg.mpr h5q)]
      linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<25) hr25]
    have h2 : 1 + 1/(s:ℚ)^2 ≤ 1+1/49 := by
      have hs49 : (49:ℚ) ≤ (s:ℚ)^2 := by nlinarith [mul_nonneg hpS.le (sub_nonneg.mpr h7q)]
      linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<49) hs49]
    have h := mul_le_mul h1 h2 (by positivity) (by norm_num)
    calc
      A ≤ (65/128:ℚ)*((1+1/25)*(1+1/49)) := by
        unfold A
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h (by norm_num)
      _ ≤ _ := by norm_num
  have hStrict : A < C*(2559/2560) := by
    dsimp [C]
    linarith only [hAmax]
  let P := squareInverse r*squareInverse s
  have hP : 0 < P := by dsimp [P,squareInverse]; positivity
  have hRepQ : P ≤ ∏ q ∈ Q, invFactor n q := by
    rw [show Q = {r,s} from rfl, prod_pair hrs.ne]
    have hpS0 : 0 ≤ squareInverse s := by unfold squareInverse; positivity
    have hpR0 : 0 ≤ invFactor n r := by unfold invFactor; positivity
    exact mul_le_mul (square_inverse_le hn hr) (square_inverse_le hn hs) hpS0 hpR0
  have hRepU : (2559:ℚ)/2560 ≤ ∏ q ∈ U, invFactor n q := by
    have h := repeated_subset_inverse_ge hn hthree U (fun _ hq => (mem_sdiff.mp hq).1)
    change 1-t/5 ≤ _ at h
    linarith
  have hRep : P*(2559/2560) ≤ ∏ q ∈ R, invFactor n q := by
    rw [← hQu,prod_union hdis]
    exact mul_le_mul hRepQ hRepU (by norm_num) (hP.le.trans hRepQ)
  have hBin := inverse_binary_ge (binary_six_le_of_three_not_dvd hn hthree)
  norm_num at hBin
  have hBin0 : 0 ≤ invFactor n 2 := le_trans (by norm_num) hBin
  have hmul := mul_le_mul (mul_le_mul hBin hOrd hC0 hBin0) hRep
    (mul_nonneg hP.le (by norm_num)) (mul_nonneg hBin0 (hC0.trans hOrd))
  have hd2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd2,hn.2.ne'⟩
  change _ ≤ invFactor n 2 * (∏ p ∈ ordinary n, (p:ℚ)/((p:ℚ)+1)) *
    (∏ q ∈ repeated n, invFactor n q) at hmul
  rw [inverse_eq_binary_ordinary_repeated hn h2] at hmul
  have hExact : ((64:ℚ)/65) * P * A = 1/2 := by
    dsimp [P,A,squareInverse]
    field_simp
    ring
  have hlt := mul_lt_mul_of_pos_left hStrict (mul_pos (by norm_num : 0 < (64:ℚ)/65) hP)
  rw [hExact, show ((64:ℚ)/65)*P*(C*(2559/2560)) = (64/65)*C*(P*(2559/2560)) from by ring] at hlt
  exact (not_lt_of_ge hmul) hlt

#print axioms repeated_sdiff_pair_mass_gt

end Erdos1052LeafWeights
