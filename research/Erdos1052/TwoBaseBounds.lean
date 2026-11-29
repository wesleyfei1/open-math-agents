import AdditionalRepeatMass

/-! Smooth terminal bounds for a pair of repeated bases, independent of the
finite sieve used below the exponent cutoffs. -/
namespace Erdos1052LeafWeights

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_none)

theorem shape_of_terminal_with_two_anchors {n p r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3 ∣ n) (hrs : r < s) (hr : r ∈ repeated n) (hs : s ∈ repeated n)
    (hp : p ∈ terminals n) (hsub : (p+1).primeFactors ⊆ insert 2 ({r,s}:Finset ℕ)) :
    p.Prime ∧ p%3 = 1 ∧ p≠r ∧ p≠s ∧
      ∃ i j k : ℕ, p+1 = 2^(i+1)*r^j*s^k := by
  obtain ⟨hpr, hp2, _⟩ := terminal_member_facts hp
  obtain ⟨hpf, _, he⟩ := mem_ordinary.mp (mem_filter.mp hp).1
  have hr2 := ((mem_repeated hn.2.ne').mp hr).2.1
  have hs2 := ((mem_repeated hn.2.ne').mp hs).2.1
  have hnot (q : ℕ) (hq : q ∈ repeated n) : p ≠ q := by
    intro eq
    have hdiv := ((mem_repeated hn.2.ne').mp hq).2.2
    rw [← eq] at hdiv
    have hlo := (hpr.pow_dvd_iff_le_factorization hn.2.ne').mp hdiv
    omega
  have hclass := branch_none hn (fun q => mem_repeated (p := q) hn.2.ne') hthree
  have hmod := hclass.2.2.1 p hpf hp2 he
  refine ⟨hpr,hmod,hnot r hr,hnot s hs,?_⟩
  let M := p+1
  let e := M.factorization 2
  let j := M.factorization r
  let k := M.factorization s
  have hM0 : M ≠ 0 := by dsimp [M]; omega
  have hpos : 1 ≤ e := Nat.prime_two.factorization_pos_of_dvd hM0
    (even_iff_two_dvd.mp (hpr.odd_of_ne_two hp2).add_one)
  have hsub' : M.primeFactors ⊆ insert 2 ({r,s}:Finset ℕ) := hsub
  have hprod : (∏ q ∈ insert 2 ({r,s}:Finset ℕ), q^M.factorization q) = M := by
    rw [← prod_subset hsub' (f := fun q => q^M.factorization q)
      (fun q _ hq => by
        have hz : M.factorization q = 0 := Finsupp.notMem_support_iff.mp
          (by simpa [Nat.support_factorization] using hq)
        simp [hz])]
    exact prod_primeFactors_pow_self hM0
  rw [prod_insert (by simp [Ne.symm hr2, Ne.symm hs2]), prod_pair hrs.ne] at hprod
  change 2^e*(r^j*s^k) = M at hprod
  refine ⟨e-1,j,k,?_⟩
  rw [Nat.sub_add_cancel hpos, mul_assoc, hprod]

private theorem sum_three_cover (U A B C : Finset ℕ) (f : ℕ → ℚ)
    (hn : ∀ p, 0 ≤ f p) (hcov : U ⊆ A ∪ B ∪ C) :
    (∑ p ∈ U, f p) ≤ (∑ p ∈ A, f p) + (∑ p ∈ B, f p) + ∑ p ∈ C, f p := by
  have hu := sum_mono_set_of_nonneg hn hcov
  have hAB := sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hABC := sum_union_inter (s₁ := A ∪ B) (s₂ := C) (f := f)
  have hz₁ := sum_nonneg (s := A ∩ B) (fun p _ => hn p)
  have hz₂ := sum_nonneg (s := (A ∪ B) ∩ C) (fun p _ => hn p)
  linarith

/-- Bound the terminal reciprocal product by a head computed with finite
coordinate ranges and a tail from three geometric estimates. -/
theorem terminal_product_ge_of_pair_head (r s : ℕ) (hr : r.Prime) (hs : s.Prime)
    (h5 : 5 ≤ r) (hrs : r < s) (L H : Finset ℕ)
    (hL : ∀ p ∈ L, 1 ≤ p ∧ (p+1).primeFactors ⊆ insert 2 ({r,s}:Finset ℕ) ∧
      ∃ i j k : ℕ, p+1 = 2^(i+1)*r^j*s^k)
    (hH : ∀ p ∈ H, 1 ≤ p)
    (hhead : ∀ p ∈ L, ∀ i j k : ℕ, i<8 → j<4 → k<4 →
      p+1 = 2^(i+1)*r^j*s^k → p ∈ H) :
    (∏ p ∈ H, terminalFactor p) *
      (1 - (2/(2:ℚ)^8 + 2/(r:ℚ)^4 + 2/(s:ℚ)^4) *
        ((r:ℚ)/((r:ℚ)-1)) * ((s:ℚ)/((s:ℚ)-1))) ≤
      ∏ p ∈ L, terminalFactor p := by
  classical
  let U := L \ H
  let B := insert 2 ({r,s}:Finset ℕ)
  let d₂ := (2:ℕ)^9
  let dᵣ := 2*r^4
  let dₛ := 2*s^4
  let A := U.filter (fun p => d₂ ∣ p+1)
  let D := U.filter (fun p => dᵣ ∣ p+1)
  let E := U.filter (fun p => dₛ ∣ p+1)
  let z (p : ℕ) := 2/((p:ℚ)+1)
  have hB (p : ℕ) (hp : p ∈ B) : p.Prime := by
    simp only [B,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact Nat.prime_two
    · exact hr
    · exact hs
  have hcov : U ⊆ A ∪ D ∪ E := by
    intro p hp
    obtain ⟨hpL,hpH⟩ := mem_sdiff.mp hp
    obtain ⟨i,j,k,he⟩ := (hL p hpL).2.2
    by_cases hi : 8 ≤ i
    · apply mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,?_⟩))
      rw [he]
      exact (pow_dvd_pow 2 (by omega : 9 ≤ i+1)).trans
        ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
    by_cases hj : 4 ≤ j
    · apply mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,?_⟩))
      rw [he]
      exact (Nat.mul_dvd_mul (dvd_pow_self 2 (by omega : i+1 ≠ 0))
        (pow_dvd_pow r hj)).trans (dvd_mul_right _ _)
    by_cases hk : 4 ≤ k
    · apply mem_union_right _ (mem_filter.mpr ⟨hp,?_⟩)
      rw [he, mul_assoc, mul_comm (r^j) (s^k), ← mul_assoc]
      exact (Nat.mul_dvd_mul (dvd_pow_self 2 (by omega : i+1 ≠ 0))
        (pow_dvd_pow s hk)).trans (dvd_mul_right _ _)
    exact (hpH (hhead p hpL i j k (by omega) (by omega) (by omega) he)).elim
  have bound (d : ℕ) (hd : 0 < d) :
      (∑ p ∈ U.filter (fun p => d ∣ p+1), z p) ≤
        (2/(d:ℚ)) * ∏ q ∈ B, (q:ℚ)/((q:ℚ)-1) :=
    smooth_terminal_loss_of_divisibility B _ d hd hB (fun p hp => by
      obtain ⟨hpu,hdiv⟩ := mem_filter.mp hp
      exact ⟨hdiv, (hL p (mem_sdiff.mp hpu).1).2.1⟩)
  have hA := bound d₂ (by dsimp [d₂]; decide)
  have hD := bound dᵣ (by dsimp [dᵣ]; have := hr.pos; positivity)
  have hE := bound dₛ (by dsimp [dₛ]; have := hs.pos; positivity)
  have hsum := sum_three_cover U A D E z (fun p => by dsimp [z]; positivity) hcov
  have htail₀ : (∑ p ∈ U, z p) ≤
      (2/(d₂:ℚ)+2/(dᵣ:ℚ)+2/(dₛ:ℚ)) * ∏ q ∈ B, (q:ℚ)/((q:ℚ)-1) := by
    rw [add_mul, add_mul]
    exact hsum.trans (add_le_add (add_le_add hA hD) hE)
  have hBproduct : (∏ q ∈ B, (q:ℚ)/((q:ℚ)-1)) =
      2*((r:ℚ)/((r:ℚ)-1))*((s:ℚ)/((s:ℚ)-1)) := by
    have hr2 : r≠2 := by omega
    have hs2 : s≠2 := by omega
    rw [show B = insert 2 ({r,s}:Finset ℕ) from rfl,
      prod_insert (by simp [Ne.symm hr2,Ne.symm hs2]), prod_pair hrs.ne]
    norm_num
    ring
  have hrq : (r:ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have hsq : (s:ℚ) ≠ 0 := by exact_mod_cast hs.ne_zero
  have hcoeff : (2/(d₂:ℚ)+2/(dᵣ:ℚ)+2/(dₛ:ℚ))*2 =
      2/(2:ℚ)^8 + 2/(r:ℚ)^4 + 2/(s:ℚ)^4 := by
    dsimp [d₂,dᵣ,dₛ]
    push_cast
    norm_num
    field_simp
    ring
  rw [hBproduct, ← mul_assoc, ← mul_assoc, hcoeff] at htail₀
  have hU : (1 - (2/(2:ℚ)^8 + 2/(r:ℚ)^4 + 2/(s:ℚ)^4) *
        ((r:ℚ)/((r:ℚ)-1)) * ((s:ℚ)/((s:ℚ)-1))) ≤ ∏ p ∈ U, terminalFactor p := by
    refine le_trans ?_ (terminal_deficit U (fun p hp => (hL p (mem_sdiff.mp hp).1).1))
    change _ ≤ 1 - ∑ p ∈ U, z p
    linarith
  have pnonneg (p : ℕ) (hp : 1 ≤ p) : 0 ≤ terminalFactor p := by
    have hq : (1:ℚ) ≤ p := by exact_mod_cast hp
    unfold terminalFactor
    positivity
  have hpH := prod_nonneg (s := H) (fun p hp => pnonneg p (hH p hp))
  have hpU := prod_nonneg (s := U) (fun p hp => pnonneg p (hL p (mem_sdiff.mp hp).1).1)
  have hHeadProd : (∏ p ∈ H, terminalFactor p) ≤ ∏ p ∈ L ∩ H, terminalFactor p := by
    apply prod_le_prod_of_subset_of_le_one inter_subset_right
    · intro p hp
      exact pnonneg p (hH p hp)
    · intro p hp _
      unfold terminalFactor
      exact (div_le_one (by positivity)).mpr (by linarith)
  calc
    _ ≤ (∏ p ∈ H, terminalFactor p) * ∏ p ∈ U, terminalFactor p :=
      mul_le_mul_of_nonneg_left hU hpH
    _ ≤ (∏ p ∈ L ∩ H, terminalFactor p) * ∏ p ∈ U, terminalFactor p :=
      mul_le_mul_of_nonneg_right hHeadProd hpU
    _ = _ := by
      have hd : Disjoint (L ∩ H) U := disjoint_left.mpr (fun p hp hq =>
        (mem_sdiff.mp hq).2 (mem_inter.mp hp).2)
      rw [← prod_union hd, union_comm, sdiff_union_inter]

theorem pair_prescription_of_card_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3 ∣ n) (hcard : (repeated n).card = 2) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r<s ∧ r<20 ∧ s<256 ∧
      (1:ℚ)/10 < 1/(r:ℚ)+1/(s:ℚ) ∧ repeated n = {r,s} := by
  obtain ⟨p,hp,q,hq,hnpq,hps,hqs⟩ := exists_two_small_repeated_of_three_not_dvd
    (K := 2) hn hthree (by omega)
  have hpq : ({p,q}:Finset ℕ) = repeated n := by
    apply eq_of_subset_of_card_le
    · intro r hr
      rcases mem_insert.mp hr with rfl|hr
      · exact hp
      · simpa only [mem_singleton.mp hr] using hq
    · rw [hcard, card_pair hnpq]
  have hchoose {r s : ℕ} (hrs : r<s) (hr20 : r<20) (hs256 : s<256)
      (hR : repeated n = {r,s}) :
      ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r<s ∧ r<20 ∧ s<256 ∧
      (1:ℚ)/10 < 1/(r:ℚ)+1/(s:ℚ) ∧ repeated n = {r,s} := by
    have hr : r ∈ repeated n := by simp [hR]
    have hs : s ∈ repeated n := by simp [hR]
    obtain ⟨hrp, hr2, hdr⟩ := (mem_repeated hn.2.ne').mp hr
    have hsp := ((mem_repeated hn.2.ne').mp hs).1
    have hr3 : r ≠ 3 := by
      intro eq
      subst r
      exact hthree ((dvd_pow_self 3 (by decide : 2 ≠ 0)).trans hdr)
    have hr4 : r ≠ 4 := by intro he; subst r; norm_num at hrp
    have h5 : 5 ≤ r := by have := hrp.two_le; omega
    have ht := repeated_mass_gt_one_div_ten_of_three_not_dvd_unconditional hn hthree
    rw [hR, sum_pair hrs.ne] at ht
    exact ⟨r,s,hrp,hsp,h5,hrs,hr20,hs256,ht,hR⟩
  rcases lt_or_gt_of_ne hnpq with h|h
  · exact hchoose h (by omega) (by omega) hpq.symm
  · exact hchoose h (by omega) (by omega) (hpq.symm.trans (pair_comm p q))

def squareInverse (r : ℕ) : ℚ := (r:ℚ)^2/(1+(r:ℚ)^2)

theorem square_inverse_le {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h : r ∈ repeated n) : squareInverse r ≤ invFactor n r := by
  obtain ⟨hp,_,hd⟩ := (mem_repeated hn.2.ne').mp h
  have hle := (hp.pow_dvd_iff_le_factorization hn.2.ne').mp hd
  have hpow : (r:ℚ)^2 ≤ (r:ℚ)^n.factorization r := by
    exact_mod_cast Nat.pow_le_pow_right hp.pos hle
  unfold squareInverse invFactor
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hpow]

theorem terminal_product_le_of_pair {n r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3 ∣ n) (hrs : r<s) (hR : repeated n = {r,s}) :
    (∏ p ∈ terminals n, terminalFactor p) ≤
      (65/128:ℚ) * (1+1/(r:ℚ)^2) * (1+1/(s:ℚ)^2) := by
  have hr : r ∈ repeated n := by simp [hR]
  have hs : s ∈ repeated n := by simp [hR]
  have hrpos : (0:ℚ) < r := by exact_mod_cast ((mem_repeated hn.2.ne').mp hr).1.pos
  have hspos : (0:ℚ) < s := by exact_mod_cast ((mem_repeated hn.2.ne').mp hs).1.pos
  have hsqR := square_inverse_le hn hr
  have hsqS := square_inverse_le hn hs
  have hpR : 0 < squareInverse r := by unfold squareInverse; positivity
  have hpS : 0 < squareInverse s := by unfold squareInverse; positivity
  have hRep := mul_le_mul hsqR hsqS hpS.le (hpR.le.trans hsqR)
  have hd2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd2,hn.2.ne'⟩
  have hb := inverse_binary_ge (binary_six_le_of_three_not_dvd hn hthree)
  norm_num at hb
  have ho := inverse_ordinary_ge_terminal_product hn
  have hT : 0 ≤ ∏ p ∈ terminals n, terminalFactor p := by
    apply prod_nonneg
    intro p hp
    have hpos : (1:ℚ) ≤ p := by exact_mod_cast (terminal_member_facts hp).1.one_lt.le
    unfold terminalFactor
    positivity
  have hb0 : 0 ≤ invFactor n 2 := le_trans (by norm_num) hb
  have hh := mul_le_mul (mul_le_mul hb ho hT hb0) hRep
    (mul_nonneg hpR.le hpS.le) (mul_nonneg hb0 (hT.trans ho))
  have htotal := inverse_eq_binary_ordinary_repeated hn h2
  rw [hR, prod_pair hrs.ne] at htotal
  rw [htotal] at hh
  let c := ((64:ℚ)/65)*(squareInverse r*squareInverse s)
  have hc : 0 < c := by unfold c; positivity
  have hu : (∏ p ∈ terminals n, terminalFactor p) ≤ (1:ℚ)/2/c := by
    apply (le_div_iff₀ hc).mpr
    calc
      _ = ((64:ℚ)/65 * ∏ p ∈ terminals n, terminalFactor p) *
          (squareInverse r*squareInverse s) := by unfold c; ring
      _ ≤ _ := hh
  refine hu.trans_eq ?_
  unfold c squareInverse
  field_simp
  ring

theorem terminal_shape_and_support_of_pair {n p r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3 ∣ n) (hrs : r<s) (hR : repeated n = {r,s}) (hp : p ∈ terminals n) :
    p.Prime ∧ p%3=1 ∧ p≠r ∧ p≠s ∧
      (p+1).primeFactors ⊆ insert 2 ({r,s}:Finset ℕ) ∧
      ∃ i j k : ℕ, p+1=2^(i+1)*r^j*s^k := by
  have hsub : (p+1).primeFactors ⊆ insert 2 ({r,s}:Finset ℕ) :=
    hR ▸ (terminal_member_facts hp).2.2
  obtain ⟨hpr,hmod,hr,hs,hshape⟩ := shape_of_terminal_with_two_anchors hn hthree hrs
    (by simp [hR]) (by simp [hR]) hp hsub
  exact ⟨hpr,hmod,hr,hs,hsub,hshape⟩

#print axioms terminal_product_ge_of_pair_head
#print axioms pair_prescription_of_card_two
#print axioms terminal_product_le_of_pair

end Erdos1052LeafWeights
