import OmitThree
import SingleLeaf

/-! A marked repeated prime in a terminal shift permits a reciprocal bound
linear in the mass of the marked primes, rather than in the full support. -/
namespace Erdos1052LeafWeights

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  (smooth_recip)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_none)

/-- Dividing a family of shifted values by a fixed divisor preserves
injectivity and allows a finite smooth-number reciprocal estimate. -/
theorem smooth_terminal_loss_of_divisibility (B L : Finset ℕ) (d : ℕ)
    (hd0 : 0 < d) (hB : ∀ q ∈ B, q.Prime)
    (hL : ∀ p ∈ L, d ∣ p+1 ∧ (p+1).primeFactors ⊆ B) :
    (∑ p ∈ L, 2 / ((p:ℚ)+1)) ≤ (2/(d:ℚ)) * ∏ q ∈ B, (q:ℚ)/((q:ℚ)-1) := by
  let f (p : ℕ) := (p+1)/d
  have hmul (p : ℕ) (hp : p ∈ L) : d*f p = p+1 := Nat.mul_div_cancel' (hL p hp).1
  have hinj : Set.InjOn f ↑L := by
    intro p hp q hq he
    have hh := hmul p hp
    rw [he, hmul q hq] at hh
    omega
  have fpos (p : ℕ) (hp : p ∈ L) : 0 < f p := by
    by_contra! h
    have hz : f p = 0 := by omega
    have hm := hmul p hp
    simp [hz] at hm
  have hU : ∀ u ∈ L.image f, u ≠ 0 ∧ ∀ q : ℕ, q.Prime → q ∣ u → q ∈ B := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    refine ⟨(fpos p hp).ne', ?_⟩
    intro q hq hdq
    have hdiv : f p ∣ p+1 := by
      rw [← hmul p hp]
      exact dvd_mul_left _ _
    exact (hL p hp).2 (Nat.mem_primeFactors.mpr ⟨hq,hdq.trans hdiv,by omega⟩)
  have hsum := smooth_recip B hB (L.image f) hU
  calc
    _ = (2/(d:ℚ)) * ∑ u ∈ L.image f, (1:ℚ)/u := by
      rw [sum_image hinj, mul_sum]
      apply sum_congr rfl
      intro p hp
      have hm : (d:ℚ)*(f p : ℚ) = (p:ℚ)+1 := by exact_mod_cast hmul p hp
      rw [← hm]
      field_simp [show (d:ℚ) ≠ 0 by exact_mod_cast hd0.ne',
        show (f p : ℚ) ≠ 0 by exact_mod_cast (fpos p hp).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

private theorem divisor_terminal_loss (B L : Finset ℕ) (r : ℕ)
    (hB : ∀ q ∈ B, q.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (hL : ∀ p ∈ L, Odd p ∧ r ∣ p+1 ∧ (p+1).primeFactors ⊆ B) :
    (∑ p ∈ L, 2 / ((p:ℚ)+1)) ≤ (1/(r:ℚ)) * ∏ q ∈ B, (q:ℚ)/((q:ℚ)-1) := by
  have hc : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun hd => hr2 (((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hd).symm))
  have h := smooth_terminal_loss_of_divisibility B L (2*r) (by have := hr.pos; positivity) hB
    (fun p hp => ⟨hc.mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp (hL p hp).1.add_one) (hL p hp).2.1, (hL p hp).2.2⟩)
  push_cast at h
  convert h using 1
  have hr0 : (r:ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
  field_simp

/-- Count an ordinary terminal against every marked prime dividing its
shift, then apply the finite smooth reciprocal bound after division. -/
theorem marked_terminal_loss_le (B R L : Finset ℕ)
    (hB : ∀ q ∈ B, q.Prime) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2)
    (hL : ∀ p ∈ L, Odd p ∧ (p+1).primeFactors ⊆ B ∧ ∃ r ∈ R, r ∣ p+1) :
    (∑ p ∈ L, 2 / ((p:ℚ)+1)) ≤
      (∑ r ∈ R, (1:ℚ)/r) * ∏ q ∈ B, (q:ℚ)/((q:ℚ)-1) := by
  classical
  let z (p : ℕ) := (2:ℚ)/((p:ℚ)+1)
  have hnonneg (p : ℕ) : 0 ≤ z p := by dsimp [z]; positivity
  calc
    _ ≤ ∑ p ∈ L, ∑ r ∈ R, if r ∣ p+1 then z p else 0 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨r, hr, hd⟩ := (hL p hp).2.2
      have hm := single_le_sum (s := R) (f := fun r => if r ∣ p+1 then z p else 0)
        (fun q _ => by split <;> simp [hnonneg]) hr
      simpa only [if_pos hd] using hm
    _ = ∑ r ∈ R, ∑ p ∈ L.filter (fun p => r ∣ p+1), z p := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ r ∈ R, (1/(r:ℚ)) * ∏ q ∈ B, (q:ℚ)/((q:ℚ)-1) := by
      apply sum_le_sum
      intro r hr
      apply divisor_terminal_loss B _ r hB (hR r hr).1 (hR r hr).2
      intro p hp
      obtain ⟨hp', hd⟩ := mem_filter.mp hp
      exact ⟨(hL p hp').1, hd, (hL p hp').2.1⟩
    _ = _ := by rw [sum_mul]

#print axioms marked_terminal_loss_le

private theorem euler_product_le (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    {b : ℚ} (hb : (∑ q ∈ S, (1:ℚ)/q) ≤ b) (hb1 : b < 1) :
    (∏ q ∈ S, (q:ℚ)/((q:ℚ)-1)) ≤ 1/(1-b) := by
  have hd := deficit_ge S (fun q => (1:ℚ)/q)
    (fun q _ => by positivity) (fun q hq => by
      have hp : (2:ℚ) ≤ q := by exact_mod_cast (hS q hq).two_le
      exact (div_le_one (by linarith)).mpr (by linarith))
  have dlo : 1-b ≤ ∏ q ∈ S, (1-(1:ℚ)/q) := by linarith
  have heq : (∏ q ∈ S, (q:ℚ)/((q:ℚ)-1)) = 1/(∏ q ∈ S, (1-(1:ℚ)/q)) := by
    rw [one_div, ← prod_inv_distrib]
    apply prod_congr rfl
    intro q hq
    have hge : (2:ℚ) ≤ q := by exact_mod_cast (hS q hq).two_le
    have hq0 : (q:ℚ) ≠ 0 := by linarith
    have hq1 : (q:ℚ)-1 ≠ 0 := by linarith
    rw [← one_div]
    field_simp
  rw [heq]
  exact one_div_le_one_div_of_le (sub_pos.mpr hb1) dlo

private theorem shape_for_unmarked_terminal {n r p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬ 3 ∣ n) (hr : r ∈ repeated n) (hp : p ∈ terminals n)
    (hFar : ¬ ∃ q ∈ (repeated n).erase r, q ∣ p+1) :
    p.Prime ∧ p%3=1 ∧ p≠r ∧ ∃ i j : ℕ, p+1 = 2^(i+1)*r^j := by
  obtain ⟨hpr, hp2, hsub⟩ := terminal_member_facts hp
  obtain ⟨hpf, _, he⟩ := mem_ordinary.mp (mem_filter.mp hp).1
  have hclass := branch_none hn (fun p => mem_repeated (p := p) hn.2.ne') hthree
  have hmod := hclass.2.2.1 p hpf hp2 he
  have hne : p ≠ r := by
    intro eq
    have hpow := ((mem_repeated hn.2.ne').mp hr).2.2
    rw [← eq] at hpow
    have hlo := (hpr.pow_dvd_iff_le_factorization hn.2.ne').mp hpow
    omega
  obtain ⟨s,j,hs⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_mul_pow_of_odd_primes_eq
      (M := p+1) (z := r) (by omega) (fun q hq hq2 hd => by
        have hm := hsub (Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩)
        have hR := (mem_insert.mp hm).resolve_left hq2
        by_contra hqr
        exact hFar ⟨q, mem_erase.mpr ⟨hqr,hR⟩, hd⟩)
  have hs0 : s ≠ 0 := by
    intro eq
    have htwo := even_iff_two_dvd.mp (hpr.odd_of_ne_two hp2).add_one
    rw [hs, eq, pow_zero, one_mul] at htwo
    have hr' := (mem_repeated hn.2.ne').mp hr
    obtain ⟨k, hk⟩ := (hr'.1.odd_of_ne_two hr'.2.1).pow (n := j)
    omega
  exact ⟨hpr,hmod,hne,s-1,j,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)]⟩

/-- Even if one repeated base is discarded, a unitary perfect number
omitting 3 needs a uniformly positive reciprocal mass among the others. -/
theorem repeated_erase_mass_gt_one_div_two_fifty_six_of_three_not_dvd {n r : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hthree : ¬3 ∣ n) :
    (1:ℚ)/256 < ∑ q ∈ (repeated n).erase r, 1/(q:ℚ) := by
  classical
  by_contra! ht
  let R := repeated n
  let T := R.erase r
  let t := ∑ q ∈ T, (1:ℚ)/q
  change t ≤ 1/256 at ht
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n :=
    (mem_repeated hn.2.ne').mp hp
  have hFull := repeated_mass_gt_one_div_ten_of_three_not_dvd_unconditional hn hthree
  have hr : r ∈ R := by
    by_contra h
    have he : T = R := erase_eq_of_notMem h
    dsimp [t] at ht
    rw [he] at ht
    change (1:ℚ)/10 < ∑ q ∈ R, (1:ℚ)/q at hFull
    linarith
  have hsum : t + 1/(r:ℚ) = ∑ q ∈ R, (1:ℚ)/q := sum_erase_add _ _ hr
  have hrPos : 0 < r := (hR r hr).1.pos
  have hrle : r < 11 := by
    by_contra! h
    have hq : (11:ℚ) ≤ r := by exact_mod_cast h
    have hinv : 1/(r:ℚ) ≤ 1/11 :=
      one_div_le_one_div_of_le (by norm_num) hq
    change (1:ℚ)/10 < ∑ q ∈ R, (1:ℚ)/q at hFull
    linarith
  have h57 : r = 5 ∨ r = 7 := by
    obtain ⟨hp,hp2,hd⟩ := hR r hr
    have hp3 : r ≠ 3 := by
      intro eq
      subst r
      exact hthree ((dvd_pow_self 3 (by decide : 2 ≠ 0)).trans hd)
    have hlo := hp.two_le
    interval_cases r <;> norm_num at *

  let near := (terminals n).filter (fun p => ¬∃ q ∈ T, q ∣ p+1)
  let far := (terminals n).filter (fun p => ∃ q ∈ T, q ∣ p+1)
  have hNear := Erdos1052SingleLeaf.terminal_product_ge_sixty_seven_div_one_twenty_five
    r h57 near (fun p hp => shape_for_unmarked_terminal hn hthree hr
      (mem_filter.mp hp).1 (mem_filter.mp hp).2)
  have hodd2 : 2 ∉ R := fun h => (hR 2 h).2.1 rfl
  have hSh : (∏ q ∈ insert 2 R, (q:ℚ)/((q:ℚ)-1)) ≤ 2*(5/4)*(256/255) := by
    rw [prod_insert hodd2, ← prod_erase_mul R (fun q : ℕ => (q:ℚ)/((q:ℚ)-1)) hr]
    change ((2:ℚ)/((2:ℚ)-1)) * ((∏ q ∈ T, (q:ℚ)/((q:ℚ)-1)) * ((r:ℚ)/((r:ℚ)-1))) ≤ _
    have htprod := euler_product_le T (fun q hq => (hR q (mem_erase.mp hq).2).1)
      (b := (1:ℚ)/256) ht (by norm_num)
    have hbase : (r:ℚ)/((r:ℚ)-1) ≤ 5/4 := by rcases h57 with rfl|rfl <;> norm_num
    have hbase0 : 0 ≤ (r:ℚ)/((r:ℚ)-1) := by rcases h57 with rfl|rfl <;> norm_num
    have h := mul_le_mul htprod hbase hbase0 (by norm_num)
    norm_num at h ⊢
    linarith
  have hFar := marked_terminal_loss_le (insert 2 R) T far
    (fun q hq => by rcases mem_insert.mp hq with rfl|h; decide; exact (hR q h).1)
    (fun q hq => ⟨(hR q (mem_erase.mp hq).2).1,(hR q (mem_erase.mp hq).2).2.1⟩)
    (fun p hp => by
      obtain ⟨hp', hm⟩ := mem_filter.mp hp
      obtain ⟨hpr,hp2,hsub⟩ := terminal_member_facts hp'
      exact ⟨hpr.odd_of_ne_two hp2,hsub,hm⟩)
  have hSh0 : 0 ≤ ∏ q ∈ insert 2 R, (q:ℚ)/((q:ℚ)-1) := by
    apply prod_nonneg
    intro q hq
    have hge : (2:ℚ) ≤ q := by
      rcases mem_insert.mp hq with rfl|h
      · norm_num
      · exact_mod_cast (hR q h).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  have hFarBound : (∑ p ∈ far, 2/((p:ℚ)+1)) ≤ 1/102 :=
    hFar.trans ((mul_le_mul ht hSh hSh0 (by norm_num)).trans (by norm_num))
  have hDef := terminal_deficit far (fun p hp =>
    (terminal_member_facts (mem_filter.mp hp).1).1.one_lt.le)
  unfold terminalLoss at hDef
  have hFarProd : (101:ℚ)/102 ≤ ∏ p ∈ far, terminalFactor p := by linarith
  have hOrd : (67:ℚ)/125 * (101/102) ≤ ∏ p ∈ ordinary n, (p:ℚ)/((p:ℚ)+1) := by
    rw [mul_comm]
    have hsplit := prod_filter_mul_prod_filter_not (terminals n)
      (fun p => ∃ q ∈ T, q ∣ p+1) terminalFactor
    change (∏ p ∈ far, terminalFactor p) * (∏ p ∈ near, terminalFactor p) =
      ∏ p ∈ terminals n, terminalFactor p at hsplit
    calc
      _ ≤ (∏ p ∈ far, terminalFactor p) * (∏ p ∈ near, terminalFactor p) :=
        mul_le_mul hFarProd hNear (by norm_num) (by linarith)
      _ = _ := hsplit
      _ ≤ _ := inverse_ordinary_ge_terminal_product hn

  have hRepT : (1279:ℚ)/1280 ≤ ∏ q ∈ T, invFactor n q := by
    have h := repeated_subset_inverse_ge hn hthree T (fun _ hq => (mem_erase.mp hq).2)
    change 1-t/5 ≤ _ at h
    linarith
  have hRepR : (25:ℚ)/26 ≤ invFactor n r := by
    have hpr := (hR r hr).1
    have he := (hpr.pow_dvd_iff_le_factorization hn.2.ne').mp (hR r hr).2.2
    have h5 : 5 ≤ r := by rcases h57 with rfl|rfl <;> decide
    have hsq : (25:ℚ) ≤ (r:ℚ)^2 := by
      exact_mod_cast (Nat.pow_le_pow_left h5 2)
    have hPow : (r:ℚ)^2 ≤ (r:ℚ)^n.factorization r := by
      exact_mod_cast (Nat.pow_le_pow_right hrPos he)
    unfold invFactor
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
    linarith
  have hRep : (1279:ℚ)/1280 * (25/26) ≤ ∏ q ∈ R, invFactor n q := by
    rw [← prod_erase_mul R (invFactor n) hr]
    exact mul_le_mul hRepT hRepR (by norm_num) (by linarith)
  have hBin := inverse_binary_ge (binary_six_le_of_three_not_dvd hn hthree)
  norm_num at hBin
  have hBin0 : 0 ≤ invFactor n 2 := le_trans (by norm_num) hBin
  have h := mul_le_mul (mul_le_mul hBin hOrd (by norm_num) hBin0) hRep
    (by norm_num) (mul_nonneg hBin0 (le_trans (by norm_num) hOrd))
  have hd2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd2,hn.2.ne'⟩
  change _ ≤ invFactor n 2 * (∏ p ∈ ordinary n, (p:ℚ)/((p:ℚ)+1)) *
    (∏ q ∈ repeated n, invFactor n q) at h
  rw [inverse_eq_binary_ordinary_repeated hn h2] at h
  norm_num at h

#print axioms repeated_erase_mass_gt_one_div_two_fifty_six_of_three_not_dvd

/-- Under a bound on the number of repeated bases, both the first and a
distinct second repeated base occur below uniform cutoffs. -/
theorem exists_two_small_repeated_of_three_not_dvd {n K : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hthree : ¬3 ∣ n)
    (hK : (repeated n).card ≤ K) :
    ∃ p ∈ repeated n, ∃ q ∈ repeated n, p ≠ q ∧ p < 10*K ∧ q < 256*(K-1) := by
  obtain ⟨p, hp, hpSmall⟩ := exists_repeated_lt_ten_mul_of_three_not_dvd hn hthree
    (binary_six_le_of_three_not_dvd hn hthree) hK
  have hE : ((repeated n).erase p).card ≤ K-1 := by
    rw [card_erase_of_mem hp]
    omega
  obtain ⟨q,hq,hqSmall⟩ := exists_lt_mul_of_reciprocal_mass (by decide)
    (repeated_erase_mass_gt_one_div_two_fifty_six_of_three_not_dvd (r := p) hn hthree) hE
  exact ⟨p,hp,q,(mem_erase.mp hq).2,(mem_erase.mp hq).1.symm,hpSmall,hqSmall⟩

#print axioms exists_two_small_repeated_of_three_not_dvd

end Erdos1052LeafWeights
