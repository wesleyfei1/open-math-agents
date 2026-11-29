import OmitThreeThreeRepeats
import RobustPairMargin

/-! Adding a sufficiently small mass outside two bases still gives the
same terminal-product contradiction as the exact two-base argument. -/
namespace Erdos1052Local.ThirdRepeatMass

open Finset Erdos1052LeafWeights Erdos1052PairHead
open OMA.R_Erdos1052_erdos_1052_R1 (prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_none)

def pairTarget (r s : ℕ) : ℚ :=
  (65/128:ℚ) * (1+1/(r:ℚ)^2) * (1+1/(s:ℚ)^2)

private theorem repeated_prime {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ repeated n) : p.Prime :=
  ((mem_repeated hn.2.ne').mp hp).1

private theorem repeated_ge_five {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3∣n) (hp : p∈repeated n) : 5  ≤  p := by
  obtain ⟨hpr,h2,hpow⟩ := (mem_repeated hn.2.ne').mp hp
  have h3 : p≠3 := fun h => hthree ((dvd_pow_self 3 (by decide : 2≠0)).trans (h ▸ hpow))
  have h4 : p≠4 := by intro h; subst p; norm_num at hpr
  have := hpr.two_le
  omega

private theorem tail_pair_range {n r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3∣n) (hr : r∈repeated n) (hs : s∈repeated n) (hrs : r<s)
    (ht : (∑ q ∈ repeated n \ {r,s}, (1:ℚ)/q)   ≤   1/512) :
    r<20 ∧ s<512 ∧ (1:ℚ)/10-1/512 < 1/(r:ℚ)+1/(s:ℚ) := by
  classical
  let f (q : ℕ) := (1:ℚ)/q
  let T := repeated n \ {r,s}
  have he : ((repeated n).erase r).erase s = T := by
    ext q
    simp only [T,mem_erase,mem_sdiff,mem_insert,mem_singleton]
    tauto
  have hser : s∈(repeated n).erase r := mem_erase.mpr ⟨hrs.ne',hs⟩
  have hS := sum_erase_add ((repeated n).erase r) f hser
  rw [he] at hS
  have hR := sum_erase_add (repeated n) f hr
  have herase := repeated_erase_mass_gt_one_div_two_fifty_six_of_three_not_dvd (r:=r) hn hthree
  have hFull := repeated_mass_gt_one_div_ten_of_three_not_dvd_unconditional hn hthree
  change (∑ q ∈ T, f q)  ≤  _ at ht
  change _ < ∑ q ∈ (repeated n).erase r, f q at herase
  change _ < ∑ q ∈ repeated n, f q at hFull
  have hb : (1:ℚ)/10-1/512 < f r+f s := by linarith
  have hs512 : s<512 := by
    by_contra! h
    have hf : f s  ≤  1/512 := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast h
    linarith
  have hr20 : r<20 := by
    by_contra! h
    have hsr : 21  ≤  s := by omega
    have hrlo : f r   ≤   1/20 := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast h
    have hslo : f s   ≤   1/21 := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast hsr
    linarith
  exact ⟨hr20,hs512,hb⟩

private theorem near_head_shape {n r s p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3∣n) (hr : r∈repeated n) (hs : s∈repeated n) (hrs : r<s)
    (hp : p∈terminals n) (hno : ¬∃ q∈repeated n \ {r,s}, q∣p+1) :
    p.Prime ∧ p%3=1 ∧ p≠r ∧ p≠s ∧
      (p+1).primeFactors  ⊆  insert 2 ({r,s}:Finset ℕ) ∧
      ∃ i j k, p+1 = 2^(i+1)*r^j*s^k := by
  obtain ⟨hpr,hp2,hsub⟩ := terminal_member_facts hp
  obtain ⟨hpf,_,he⟩ := mem_ordinary.mp (mem_filter.mp hp).1
  have hr2 := ((mem_repeated hn.2.ne').mp hr).2.1
  have hs2 := ((mem_repeated hn.2.ne').mp hs).2.1
  have hnot {q : ℕ} (hq : q ∈ repeated n) : p≠q := by
    intro eq
    have hd := ((mem_repeated hn.2.ne').mp hq).2.2
    rw [← eq] at hd
    have := (hpr.pow_dvd_iff_le_factorization hn.2.ne').mp hd
    omega
  have hclass := branch_none hn (fun q => mem_repeated (p:=q) hn.2.ne') hthree
  have hmod := hclass.2.2.1 p hpf hp2 he
  have hthin : (p+1).primeFactors  ⊆  insert 2 ({r,s}:Finset ℕ) := by
    intro q hq
    rcases mem_insert.mp (hsub hq) with rfl | hqR
    · exact mem_insert_self ..
    have hPair : q∈({r,s}:Finset ℕ) := by
      by_contra h
      exact hno ⟨q,mem_sdiff.mpr ⟨hqR,h⟩,Nat.dvd_of_mem_primeFactors hq⟩
    exact mem_insert_of_mem hPair
  refine ⟨hpr,hmod,hnot hr,hnot hs,hthin,?_⟩
  let m := p+1
  let e := m.factorization 2
  have hm0 : m≠0 := by dsimp [m]; omega
  have hep : 1  ≤  e := Nat.prime_two.factorization_pos_of_dvd hm0
    (even_iff_two_dvd.mp (hpr.odd_of_ne_two hp2).add_one)
  have hprod : (∏ q ∈ insert 2 ({r,s}:Finset ℕ), q^m.factorization q) = m := by
    rw [← prod_subset hthin (f:=fun q => q^m.factorization q)
      (fun q _ hq => by
        have hz : m.factorization q=0 := Finsupp.notMem_support_iff.mp
          (by simpa [Nat.support_factorization] using hq)
        simp [hz])]
    exact prod_primeFactors_pow_self hm0
  rw [prod_insert (by simp [Ne.symm hr2,Ne.symm hs2]),prod_pair hrs.ne] at hprod
  refine ⟨e-1,m.factorization r,m.factorization s,?_⟩
  rw [Nat.sub_add_cancel hep,mul_assoc]
  exact hprod.symm

private theorem smooth_euler_le {T : Finset ℕ} (hpr : ∀ q∈T, q.Prime)
    (ht : (∑ q ∈ T, (1:ℚ)/q)   ≤   1/512) :
    (∏ q∈T,(q:ℚ)/((q:ℚ)-1))   ≤   512/511 := by
  have hD := deficit_ge T (fun q => (1:ℚ)/q)
    (fun _ _ => by positivity) (fun q hq => by
      have hq1 : (1:ℚ)  ≤  q := by exact_mod_cast (hpr q hq).one_lt.le
      exact (div_le_one (by linarith)).mpr hq1)
  have hD' : (511:ℚ)/512   ≤   ∏ q∈T, (1-(1:ℚ)/q) := by linarith
  have eq (q : ℕ) (hq : q∈T) : (q:ℚ)/((q:ℚ)-1) = (1-(1:ℚ)/q)⁻¹ := by
    have hqp : (1:ℚ)<q := by exact_mod_cast (hpr q hq).one_lt
    have hq0 : (q:ℚ)≠0 := by positivity
    have hq1 : (q:ℚ)-1≠0 := (sub_pos.mpr hqp).ne'
    field_simp
  rw [prod_congr rfl eq,prod_inv_distrib]
  rw [← one_div]
  exact (one_div_le_one_div_of_le (by norm_num) hD').trans_eq (by norm_num)

private theorem divide_shift_bounds {n r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3∣n) (hr : r∈repeated n) (hs : s∈repeated n) (hrs : r<s)
    (ht : (∑ q ∈ repeated n \ {r,s}, (1:ℚ)/q)   ≤   1/512) :
    (∏ q∈insert 2 (repeated n), (q:ℚ)/((q:ℚ)-1))   ≤   3 := by
  let f (q : ℕ) := (q:ℚ)/((q:ℚ)-1)
  let T := repeated n \ {r,s}
  have hsub : ({r,s}:Finset ℕ) ⊆ repeated n := insert_subset hr (singleton_subset_iff.mpr hs)
  have hT := smooth_euler_le (T:=T)
    (fun q hq => repeated_prime hn (mem_sdiff.mp hq).1) ht
  have base (q : ℕ) (hq : q∈repeated n) : f q  ≤  5/4 := by
    have hp : (5:ℚ)  ≤  q := by exact_mod_cast repeated_ge_five hn hthree hq
    unfold f
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have pos (q : ℕ) (hq : q∈repeated n) : 0  ≤   f q := by
    have hp : (5:ℚ)  ≤  q := by exact_mod_cast repeated_ge_five hn hthree hq
    exact div_nonneg (by linarith) (by linarith)
  have h2 : 2∉repeated n := fun h => ((mem_repeated hn.2.ne').mp h).2.1 rfl
  have heq := prod_sdiff (f:=f) hsub
  rw [prod_pair hrs.ne] at heq
  change (∏ q∈T,f q)*(f r*f s)=∏ q∈repeated n,f q at heq
  change ∏ q∈insert 2 (repeated n),f q ≤ _
  rw [prod_insert h2,← heq,show f 2=2 by norm_num [f]]
  change (∏ q∈T,f q) ≤ 512/511 at hT
  have hs6 : s≠6 := by
    intro eq
    have hpr := repeated_prime hn hs
    norm_num [eq] at hpr
  have hnat : 7  ≤  s := by have := repeated_ge_five hn hthree hr; omega
  have hs7 : (7:ℚ) ≤ s := by exact_mod_cast hnat
  have fs : f s  ≤  7/6 := by
    unfold f
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hb := mul_le_mul (base r hr) fs (pos s hs) (by norm_num)
  have hh := mul_le_mul hT hb (mul_nonneg (pos r hr) (pos s hs)) (by norm_num)
  calc
    _  ≤  2*((512/511:ℚ)*((5/4:ℚ)*(7/6))) := mul_le_mul_of_nonneg_left hh (by norm_num)
    _  ≤  3 := by norm_num

private theorem square_inverse_le {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ repeated n) : (p:ℚ)^2/(1+(p:ℚ)^2)   ≤   invFactor n p := by
  obtain ⟨hpr,_,hpow⟩ := (mem_repeated hn.2.ne').mp hp
  have hle := (hpr.pow_dvd_iff_le_factorization hn.2.ne').mp hpow
  have hh : (p:ℚ)^2  ≤  (p:ℚ)^n.factorization p := by
    exact_mod_cast Nat.pow_le_pow_right hpr.pos hle
  unfold invFactor
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [hh])

/-- The exact pair comparison remains a contradiction if the rest of the
repeated support has reciprocal mass at most 1/512. -/
private theorem tail_mass_from_margin {n r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3∣n) (hr : r∈repeated n) (hs : s∈repeated n) (hrs : r<s)
    (cert : r<20 → s<512 → (1:ℚ)/10-1/512 < 1/(r:ℚ)+1/(s:ℚ) →
      pairTarget r s + 1/256 <
        (∏ p∈pairHead r s,terminalFactor p)*(1-pairTailBound r s)) :
    (1:ℚ)/512 < ∑ q ∈ repeated n \ {r,s}, 1/(q:ℚ) := by
  classical
  by_contra! ht
  let R := repeated n
  let T := R \ {r,s}
  let near := (terminals n).filter (fun p => ¬∃ q∈T, q∣p+1)
  let far := (terminals n).filter (fun p => ∃ q∈T, q∣p+1)
  let U := pairTarget r s
  have facts := tail_pair_range hn hthree hr hs hrs ht
  have hmr : U + 1/256 <
      (∏ p∈pairHead r s,terminalFactor p)*(1-pairTailBound r s) :=
    cert facts.1 facts.2.1 facts.2.2
  have h5 := repeated_ge_five hn hthree hr
  have h5s := repeated_ge_five hn hthree hs
  have hp (p : ℕ) (hp : p∈near) := near_head_shape hn hthree hr hs hrs
    (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have hN := terminal_product_ge_of_pair_head r s (repeated_prime hn hr) (repeated_prime hn hs)
    h5 hrs near (pairHead r s)
    (fun p hm => ⟨(hp p hm).1.one_lt.le,(hp p hm).2.2.2.2⟩)
    (fun _ hm => (one_lt_of_mem_pairHead hm).le)
    (fun p hm i j k hi hj hk eq => by
      obtain ⟨hpr,hmod,hrne,hsne,_,_⟩ := hp p hm
      exact mem_pairHead_of_exponents hpr hmod hrne hsne hi hj hk eq)
  have hNear : U+1/256   ≤   ∏ p∈near,terminalFactor p := hmr.le.trans (by
    unfold pairTailBound
    exact hN)
  have hFar := marked_terminal_loss_le (insert 2 R) T far
    (fun q hq => by
      rcases mem_insert.mp hq with rfl | hq
      · exact Nat.prime_two
      · exact repeated_prime hn hq)
    (fun q hq => ⟨repeated_prime hn (mem_sdiff.mp hq).1,
      ((mem_repeated hn.2.ne').mp (mem_sdiff.mp hq).1).2.1⟩)
    (fun p hp => by
      obtain ⟨hp',hm⟩ := mem_filter.mp hp
      obtain ⟨hpr,hp2,hsub⟩ := terminal_member_facts hp'
      exact ⟨hpr.odd_of_ne_two hp2,hsub,hm⟩)
  have heuler := divide_shift_bounds hn hthree hr hs hrs ht
  have hNonneg : (0:ℚ)   ≤   ∏ q∈insert 2 R, (q:ℚ)/((q:ℚ)-1) := by
    apply prod_nonneg
    intro q hq
    have hf : (2:ℚ)  ≤  q := by
      rcases mem_insert.mp hq with rfl|hq
      · norm_num
      · exact_mod_cast (repeated_prime hn hq).two_le
    exact div_nonneg (by linarith) (by linarith)
  have lossFar : (∑ p∈far,2/((p:ℚ)+1))  ≤  3/512 :=
    hFar.trans ((mul_le_mul ht heuler hNonneg (by norm_num)).trans_eq (by norm_num))
  have hF : (509:ℚ)/512   ≤   ∏ p∈far,terminalFactor p := by
    have h := terminal_deficit far (fun _ hp =>
      (terminal_member_facts (mem_filter.mp hp).1).1.one_lt.le)
    unfold terminalLoss at h
    linarith
  have hU0 : 0   ≤   U := by
    unfold U pairTarget
    positivity
  have hU1 : U   ≤   3/5 := by
    have hrv : (5:ℚ)  ≤  r := by exact_mod_cast h5
    have hsv : (5:ℚ)  ≤  s := by exact_mod_cast h5s
    have aux (x : ℚ) (hx : 5  ≤  x) : 1+1/x^2   ≤   26/25 := by
      have hx2 : (25:ℚ)   ≤   x^2 := by nlinarith
      have hb := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<25) hx2
      linarith
    have h := mul_le_mul (aux r hrv) (aux s hsv) (by positivity) (by norm_num)
    have h' := mul_le_mul_of_nonneg_left h (show (0:ℚ)  ≤  65/128 by norm_num)
    unfold U pairTarget
    calc _ = (65/128:ℚ)*((1+1/(r:ℚ)^2)*(1+1/(s:ℚ)^2)) := by ring
      _  ≤  (65/128:ℚ)*(26/25*(26/25)) := h'
      _  ≤  3/5 := by norm_num
  have hOrd : (U+1/256)*(509/512)   ≤   ∏ p∈ordinary n, (p:ℚ)/((p:ℚ)+1) := by
    have hsplit := prod_filter_mul_prod_filter_not (terminals n)
      (fun p => ∃ q∈T, q∣p+1) terminalFactor
    change (∏ p∈far,terminalFactor p)*(∏ p∈near,terminalFactor p) =
      ∏ p∈terminals n,terminalFactor p at hsplit
    calc
      _ = (509/512:ℚ)*(U+1/256) := mul_comm _ _
      _   ≤   (∏ p∈far,terminalFactor p)*(∏ p∈near,terminalFactor p) :=
        mul_le_mul hF hNear (by linarith) (by linarith)
      _ = _ := hsplit
      _   ≤   _ := inverse_ordinary_ge_terminal_product hn
  let f (q : ℕ) := (q:ℚ)^2/(1+(q:ℚ)^2)
  have hRbase : f r*f s   ≤   invFactor n r*invFactor n s :=
    mul_le_mul (square_inverse_le hn hr) (square_inverse_le hn hs) (by unfold f; positivity)
      (by unfold invFactor; positivity)
  have hsT : T  ⊆  R := sdiff_subset
  have hT : (2559:ℚ)/2560   ≤   ∏ q∈T, invFactor n q := by
    have hh := repeated_subset_inverse_ge hn hthree T hsT
    linarith
  have hRep : (f r*f s)*(2559/2560)   ≤   ∏ q∈R, invFactor n q := by
    have hsub : ({r,s}:Finset ℕ)  ⊆  R := insert_subset hr (singleton_subset_iff.mpr hs)
    have hprod := prod_sdiff (f:=invFactor n) hsub
    rw [prod_pair hrs.ne] at hprod
    change (∏ q∈T,invFactor n q)*(invFactor n r*invFactor n s) = ∏ q∈R,invFactor n q at hprod
    rw [mul_comm,← hprod]
    exact mul_le_mul hT hRbase (by unfold f; positivity) (by linarith)
  have hbin := inverse_binary_ge (binary_six_le_of_three_not_dvd hn hthree)
  norm_num at hbin
  have hbin0 : 0  ≤  invFactor n 2 := le_trans (by norm_num) hbin
  have hOrd0 : 0  ≤  (U+1/256)*(509/512) :=
    mul_nonneg (by linarith) (by norm_num)
  have hR0 : 0  ≤  (f r*f s)*(2559/2560) := by unfold f; positivity
  have hL := mul_le_mul (mul_le_mul hbin hOrd hOrd0 hbin0) hRep hR0
    (mul_nonneg hbin0 (hOrd0.trans hOrd))
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  change _   ≤   invFactor n 2 * (∏ p∈ordinary n,(p:ℚ)/((p:ℚ)+1)) *
    (∏ q∈repeated n,invFactor n q) at hL
  rw [inverse_eq_binary_ordinary_repeated hn h2] at hL
  let scale := ((64:ℚ)/65)*(f r*f s)
  have hr0 : (r:ℚ)≠0 := by exact_mod_cast (repeated_prime hn hr).ne_zero
  have hs0 : (s:ℚ)≠0 := by exact_mod_cast (repeated_prime hn hs).ne_zero
  have hscale : 0<scale := by unfold scale f; positivity
  have hUeq : U*scale = 1/2 := by
    unfold U pairTarget scale f
    field_simp [hr0,hs0]
    ring
  have tooLarge : U < (U+1/256)*(509/512)*(2559/2560) := by
    linarith only [hU1]
  have hsmall : ((U+1/256)*(509/512)*(2559/2560))*scale   ≤   U*scale := by
    rw [hUeq]
    convert hL using 1
    unfold scale
    ring
  exact (not_lt_of_ge hsmall) (mul_lt_mul_of_pos_right tooLarge hscale)

/-- Omitting 3 requires uniform reciprocal mass outside every selected
pair of repeated bases. -/
theorem mass_outside_pair_of_three_not_dvd {n r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3∣n) (hr : r∈repeated n) (hs : s∈repeated n) (hne : r≠s) :
    (1:ℚ)/512 < ∑ q ∈ repeated n \ {r,s}, 1/(q:ℚ) := by
  have hbound {r s : ℕ} (hr : r∈repeated n) (hs : s∈repeated n) (hrs : r<s) :
      (1:ℚ)/512 < ∑ q ∈ repeated n \ {r,s}, 1/(q:ℚ) := by
    apply tail_mass_from_margin hn hthree hr hs hrs
    intro hr20 hs512 hm
    exact Erdos1052RobustPairMargin.pairHead_product_margin_512 (repeated_prime hn hr)
      (repeated_prime hn hs) (repeated_ge_five hn hthree hr) hrs hr20 hs512 hm
  rcases lt_or_gt_of_ne hne with hrs|hrs
  · exact hbound hr hs hrs
  · simpa only [pair_comm r s] using hbound hs hr hrs

/-- A bound on repeated-base count yields bounds on three distinct bases. -/
theorem exists_three_small_repeated_of_three_not_dvd {n K : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3∣n) (hK : (repeated n).card  ≤  K) :
    ∃ p∈repeated n, ∃ q∈repeated n, ∃ r∈repeated n,
      p≠q ∧ r≠p ∧ r≠q ∧ p<10*K ∧ q<256*(K-1) ∧ r<512*(K-2) := by
  obtain ⟨p,hp,q,hq,hneq,hp20,hqB⟩ := exists_two_small_repeated_of_three_not_dvd hn hthree hK
  have hsub : ({p,q}:Finset ℕ) ⊆ repeated n := insert_subset hp (singleton_subset_iff.mpr hq)
  have hCard : (repeated n \ {p,q}).card  ≤  K-2 := by
    rw [card_sdiff_of_subset hsub,card_pair hneq]
    omega
  obtain ⟨r,hr,hB⟩ := exists_lt_mul_of_reciprocal_mass (by decide)
    (mass_outside_pair_of_three_not_dvd hn hthree hp hq hneq) hCard
  obtain ⟨hrR,hnPair⟩ := mem_sdiff.mp hr
  simp only [mem_insert,mem_singleton,not_or] at hnPair
  exact ⟨p,hp,q,hq,r,hrR,hneq,hnPair.1,hnPair.2,hp20,hqB,hB⟩

/-- The three-base case admits a finite search of the bases, regardless
of their exponents and the binary exponent. -/
theorem bounds_of_exactly_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3∣n) (hcard : (repeated n).card=3) :
    (∀ q∈repeated n, q<512) ∧ ∃ p∈repeated n, p<30 := by
  obtain ⟨p,hp,q,hq,r,hr,hpq,hrp,hrq,hp30,hq512,hr512⟩ :=
    exists_three_small_repeated_of_three_not_dvd (K:=3) hn hthree hcard.le
  have hsub : ({p,q,r}:Finset ℕ) ⊆ repeated n :=
    insert_subset hp (insert_subset hq (singleton_subset_iff.mpr hr))
  have hpair : p∉({q,r}:Finset ℕ) := by simp [hpq,Ne.symm hrp]
  have heq : ({p,q,r}:Finset ℕ) = repeated n := by
    apply eq_of_subset_of_card_le hsub
    rw [card_insert_of_notMem hpair,card_pair (Ne.symm hrq),hcard]
  refine ⟨?_,p,hp,by omega⟩
  intro t h
  rw [← heq] at h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> omega

#print axioms mass_outside_pair_of_three_not_dvd
#print axioms exists_three_small_repeated_of_three_not_dvd
#print axioms bounds_of_exactly_three

end Erdos1052Local.ThirdRepeatMass
