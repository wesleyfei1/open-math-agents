import OmitThreeThreeRepeats
import ThreeBaseBounds
import TripleHead

/-! The improved leaf cost at 7 excludes exactly three repeated odd primes
when 3 is omitted. A large third base contributes only a marked tail. -/
namespace Erdos1052LeafWeights

open Finset Erdos1052PairHead Erdos1052TripleHead
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_none)

private theorem ordinary_not_repeated {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ ordinary n) (hq : q ∈ repeated n) : p≠q := by
  intro eq
  have hd := ((mem_repeated hn.2.ne').mp hq).2.2
  rw [← eq] at hd
  have hpr := Nat.prime_of_mem_primeFactors (mem_ordinary.mp hp).1
  have hh := (hpr.pow_dvd_iff_le_factorization hn.2.ne').mp hd
  have he := (mem_ordinary.mp hp).2.2
  omega

private theorem eulerFactor_le_five_four {p : ℕ} (hp : 5 ≤ p) :
    eulerFactor p ≤ 5/4 := by
  have h : (5:ℚ) ≤ p := by exact_mod_cast hp
  unfold eulerFactor
  apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
  linarith

private theorem large_third_contradiction {n r s t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3 ∣ n) (hpr : r.Prime) (hps : s.Prime) (hpt : t.Prime)
    (h5 : 5 ≤ r) (hrs : r<s) (hst : s<t) (hr30 : r<30) (ht512 : t<512)
    (hmass : (1:ℚ)/10<1/(r:ℚ)+1/(s:ℚ)+1/(t:ℚ)) (ht43 : 43 ≤ t)
    (hR : repeated n = {r,s,t}) : False := by
  let B := max 43 (s+1)
  have hB43 : 43 ≤ B := le_max_left .. 
  have hBt : B ≤ t := max_le ht43 (by omega)
  have hBq : (43:ℚ) ≤ B := by exact_mod_cast hB43
  have hBtq : (B:ℚ) ≤ t := by exact_mod_cast hBt
  have hBr : (0:ℚ) < B := by linarith
  have htq : (0:ℚ) < t := by exact_mod_cast hpt.pos
  have hrq : (5:ℚ) ≤ r := by exact_mod_cast h5
  have hsq : (5:ℚ) ≤ s := by exact_mod_cast (by omega : 5 ≤ s)
  let X := (∏ p ∈ pairHead r s, improvedTerminalFactor p)*(1-pairTailBound r s)
  let Y := 1 - 2*eulerFactor r*eulerFactor s/((B:ℚ)-1)
  let A := (65/128:ℚ)*(1+1/(r:ℚ)^2)*(1+1/(s:ℚ)^2)
  have hAb : (1:ℚ)/10<1/(r:ℚ)+1/(s:ℚ)+1/(B:ℚ) :=
    lt_of_lt_of_le hmass (add_le_add_right (one_div_le_one_div_of_le hBr hBtq) _)
  have hN : A < X*Y*squareInverse B := by
    exact large_third_pairHead_product_gt hpr hps h5 hrs hr30 (by omega : s<512) hAb
  have hA0 : 0<A := by dsimp [A]; positivity
  have hE₁ : 0 ≤ eulerFactor r := by unfold eulerFactor; exact div_nonneg (by linarith) (by linarith)
  have hE₂ : 0 ≤ eulerFactor s := by unfold eulerFactor; exact div_nonneg (by linarith) (by linarith)
  have hY0 : 0 ≤ Y := by
    have h : eulerFactor r * eulerFactor s ≤ (5/4:ℚ)*(5/4) :=
      mul_le_mul (eulerFactor_le_five_four h5) (eulerFactor_le_five_four (by omega)) hE₂ (by norm_num)
    have hY := (div_le_one (by linarith : 0<(B:ℚ)-1)).mpr
      (by nlinarith : 2*eulerFactor r*eulerFactor s ≤ (B:ℚ)-1)
    unfold Y
    linarith
  have hSq0 : 0 < squareInverse B := by unfold squareInverse; positivity
  have hX0 : 0 ≤ X := by
    by_contra! hx
    have hXY := mul_nonpos_of_nonpos_of_nonneg hx.le hY0
    have h := mul_nonpos_of_nonpos_of_nonneg hXY hSq0.le
    linarith

  let near := (terminals n).filter (fun p => ¬t∣p+1)
  let far := (terminals n).filter (fun p => t∣p+1)
  let Q : Finset ℕ := {r,s}
  have hnr (p : ℕ) (hp : p ∈ near) : (p+1).primeFactors ⊆ insert 2 Q := by
    intro q hq
    have h := (terminal_member_facts (mem_filter.mp hp).1).2.2 hq
    rw [hR] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact mem_insert_self ..
    · simp [Q]
    · simp [Q]
    · exact ((mem_filter.mp hp).2 (Nat.dvd_of_mem_primeFactors hq)).elim
  have hnrBox := improved_product_ge_of_box Q near (pairHead r s)
    (fun q hq => by
      simp only [Q,mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl
      · exact ⟨hpr,h5⟩
      · exact ⟨hps,by omega⟩)
    (fun p hp => by
      obtain ⟨hpP,hp2,_⟩ := terminal_member_facts (mem_filter.mp hp).1
      exact ⟨hpP.one_lt.le,hpP.odd_of_ne_two hp2,hnr p hp⟩)
    (fun p hp => (one_lt_of_mem_pairHead hp).le)
    (fun p hp hBin hOthers => by
      let m := p+1
      let i := m.factorization 2
      let j := m.factorization r
      let k := m.factorization s
      have hPow := shift_factorization_of_supported Q (by simp [Q]; omega) (hnr p hp)
      rw [show Q = {r,s} from rfl,prod_pair hrs.ne] at hPow
      change m = 2^i*(r^j*s^k) at hPow
      have hpTerm := (mem_filter.mp hp).1
      have hpOrd := (mem_filter.mp hpTerm).1
      obtain ⟨hpP,hp2,_⟩ := terminal_member_facts hpTerm
      obtain ⟨hpf,_,he⟩ := mem_ordinary.mp hpOrd
      have hclass := branch_none hn (fun p => mem_repeated (p := p) hn.2.ne') hthree
      have hmod := hclass.2.2.1 p hpf hp2 he
      have hrR : r ∈ repeated n := by simp [hR]
      have hsR : s ∈ repeated n := by simp [hR]
      have negR := ordinary_not_repeated hn hpOrd hrR
      have negS := ordinary_not_repeated hn hpOrd hsR
      have hi : 1 ≤ i := Nat.prime_two.factorization_pos_of_dvd (by dsimp [m]; omega)
        (even_iff_two_dvd.mp (hpP.odd_of_ne_two hp2).add_one)
      have hi' : i ≤ 8 := hBin
      have hj : j ≤ 3 := hOthers r (by simp [Q])
      have hk : k ≤ 3 := hOthers s (by simp [Q])
      exact mem_pairHead_of_exponents hpP hmod negR negS
        (show i-1<8 by omega) (show j<4 by omega) (show k<4 by omega)
        (by rw [Nat.sub_add_cancel hi,mul_assoc]; exact hPow))
  have hNear : X ≤ ∏ p ∈ near, improvedTerminalFactor p := by
    have he : boxTail Q = pairTailBound r s := by
      unfold boxTail pairTailBound eulerFactor
      rw [show Q = {r,s} from rfl,sum_pair hrs.ne,prod_pair hrs.ne]
      ring
    rw [he] at hnrBox
    exact hnrBox
  have hFarLoss : (∑ p ∈ far, 2/((p:ℚ)+1)) ≤ 2*eulerFactor r*eulerFactor s/((B:ℚ)-1) := by
    have ht2 : t≠2 := by omega
    have hc : Nat.Coprime 2 t := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h =>
      ht2 (((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpt).mp h).symm))
    have hb (q : ℕ) (hq : q ∈ insert 2 ({r,s,t}:Finset ℕ)) : q.Prime := by
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl
      · exact Nat.prime_two
      · exact hpr
      · exact hps
      · exact hpt
    have h := smooth_terminal_loss_of_divisibility (insert 2 ({r,s,t}:Finset ℕ))
      far (2*t) (by positivity) hb (fun p hp => by
        obtain ⟨hp',hd⟩ := mem_filter.mp hp
        obtain ⟨hpr,hne,hsub⟩ := terminal_member_facts hp'
        exact ⟨hc.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp (hpr.odd_of_ne_two hne).add_one) hd,
          hR ▸ hsub⟩)
    have hr2 : r≠2 := by omega
    have hs2 : s≠2 := by omega
    rw [prod_insert (by simp [Ne.symm hr2,Ne.symm hs2,Ne.symm ht2]),
      prod_insert (by simp [hrs.ne,(hrs.trans hst).ne]),prod_pair hst.ne] at h
    have he : (2/((2*t:ℕ):ℚ)) *
        (eulerFactor 2*(eulerFactor r*(eulerFactor s*eulerFactor t))) =
          2*eulerFactor r*eulerFactor s/((t:ℚ)-1) := by
      unfold eulerFactor
      push_cast
      norm_num
      field_simp
    change _ ≤ (2/((2*t:ℕ):ℚ)) *
        (eulerFactor 2*(eulerFactor r*(eulerFactor s*eulerFactor t))) at h
    rw [he] at h
    exact h.trans (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hE₁) hE₂)
      (by linarith) (by linarith))
  have hFar : Y ≤ ∏ p ∈ far, improvedTerminalFactor p := by
    have h := improved_product_ge_from_outside_loss far ∅
      (2*eulerFactor r*eulerFactor s/((B:ℚ)-1))
      (fun p hp => (terminal_member_facts (mem_filter.mp hp).1).1.one_lt.le)
      (by simp) (by simpa using hFarLoss)
    simpa [Y] using h
  have hprod : X*Y ≤ ∏ p ∈ terminals n, improvedTerminalFactor p := by
    have hpair := prod_filter_mul_prod_filter_not (terminals n) (fun p => t∣p+1) improvedTerminalFactor
    change (∏ p ∈ far, improvedTerminalFactor p)*(∏ p ∈ near, improvedTerminalFactor p) =
      ∏ p ∈ terminals n, improvedTerminalFactor p at hpair
    rw [← hpair,mul_comm X Y]
    exact mul_le_mul hFar hNear hX0 (hY0.trans hFar)
  have hUpper := improved_terminal_product_cap hn hthree
  rw [hR,prod_insert (by simp [hrs.ne,(hrs.trans hst).ne]),prod_pair hst.ne] at hUpper
  have hUpper' : (∏ p ∈ terminals n, improvedTerminalFactor p) ≤ A*(1+1/(t:ℚ)^2) := by
    simpa only [A,mul_assoc] using hUpper
  have ha : 1+1/(t:ℚ)^2 ≤ 1+1/(B:ℚ)^2 := by
    have hsquare : (B:ℚ)^2 ≤ (t:ℚ)^2 := by nlinarith [mul_nonneg hBr.le (sub_nonneg.mpr hBtq)]
    linarith [one_div_le_one_div_of_le (by positivity : 0<(B:ℚ)^2) hsquare]
  have hTot := mul_le_mul_of_nonneg_right
    (hprod.trans (hUpper'.trans (mul_le_mul_of_nonneg_left ha hA0.le))) hSq0.le
  have heq : (A*(1+1/(B:ℚ)^2))*squareInverse B = A := by
    unfold squareInverse
    field_simp
    ring
  rw [heq] at hTot
  exact (not_lt_of_ge hTot) hN

private theorem small_third_contradiction {n r s t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3 ∣ n) (hpr : r.Prime) (hps : s.Prime) (hpt : t.Prime)
    (h5 : 5 ≤ r) (hrs : r<s) (hst : s<t) (ht43 : t<43)
    (hmass : (1:ℚ)/10<1/(r:ℚ)+1/(s:ℚ)+1/(t:ℚ)) (hR : repeated n = {r,s,t}) : False := by
  let Q : Finset ℕ := {r,s,t}
  have hrR : r ∈ repeated n := by simp [hR]
  have hsR : s ∈ repeated n := by simp [hR]
  have htR : t ∈ repeated n := by simp [hR]
  have hsub (p : ℕ) (hp : p ∈ terminals n) : (p+1).primeFactors ⊆ insert 2 Q := by
    change (p+1).primeFactors ⊆ insert 2 ({r,s,t}:Finset ℕ)
    rw [← hR]
    exact (terminal_member_facts hp).2.2
  have hlo := improved_product_ge_of_box Q (terminals n) (tripleHead r s t)
    (fun q hq => by
      simp only [Q,mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl <;> exact ⟨by assumption, by omega⟩)
    (fun p hp => by
      obtain ⟨hpr,hp2,_⟩ := terminal_member_facts hp
      exact ⟨hpr.one_lt.le,hpr.odd_of_ne_two hp2,hsub p hp⟩)
    (fun p hp => (one_lt_of_mem_tripleHead hp).le)
    (fun p hp he2 heOdd => by
      let m := p+1
      let i := m.factorization 2
      let j := m.factorization r
      let k := m.factorization s
      let l := m.factorization t
      have hpOrd := (mem_filter.mp hp).1
      obtain ⟨hprime,hp2,_⟩ := terminal_member_facts hp
      have hQ2 : 2 ∉ Q := by simp [Q]; omega
      have hPow := shift_factorization_of_supported Q hQ2 (hsub p hp)
      rw [show Q = {r,s,t} from rfl,prod_insert (by simp [hrs.ne,(hrs.trans hst).ne]),prod_pair hst.ne] at hPow
      change m = 2^i*(r^j*(s^k*t^l)) at hPow
      have hi : 1 ≤ i := Nat.prime_two.factorization_pos_of_dvd (by dsimp [m]; omega)
        (even_iff_two_dvd.mp (hprime.odd_of_ne_two hp2).add_one)
      have hi' : i ≤ 8 := he2
      have hj : j ≤ 3 := heOdd r (by simp [Q])
      have hk : k ≤ 3 := heOdd s (by simp [Q])
      have hl : l ≤ 3 := heOdd t (by simp [Q])
      obtain ⟨hpf,_,he⟩ := mem_ordinary.mp hpOrd
      have hclass := branch_none hn (fun p => mem_repeated (p := p) hn.2.ne') hthree
      have hmod := hclass.2.2.1 p hpf hp2 he
      exact mem_tripleHead_of_exponents hprime hmod
        (ordinary_not_repeated hn hpOrd hrR) (ordinary_not_repeated hn hpOrd hsR)
        (ordinary_not_repeated hn hpOrd htR) (show i-1<8 by omega)
        (show j<4 by omega) (show k<4 by omega) (show l<4 by omega)
        (by rw [Nat.sub_add_cancel hi,mul_assoc,mul_assoc]; exact hPow))
  have htail : boxTail Q = tripleTailBound r s t := by
    unfold boxTail tripleTailBound eulerFactor
    rw [show Q = {r,s,t} from rfl,
      sum_insert (by simp [hrs.ne,(hrs.trans hst).ne]),sum_pair hst.ne,
      prod_insert (by simp [hrs.ne,(hrs.trans hst).ne]),prod_pair hst.ne]
    ring
  rw [htail] at hlo
  have hNum := tripleHead_product_gt hpr hps hpt h5 hrs hst ht43 hmass
  have hUpper := improved_terminal_product_cap hn hthree
  rw [hR,prod_insert (by simp [hrs.ne,(hrs.trans hst).ne]),prod_pair hst.ne] at hUpper
  have heq : (65/128:ℚ) * ((1+1/(r:ℚ)^2)*((1+1/(s:ℚ)^2)*(1+1/(t:ℚ)^2))) =
      (65/128:ℚ)*(1+1/(r:ℚ)^2)*(1+1/(s:ℚ)^2)*(1+1/(t:ℚ)^2) := by ring
  rw [heq] at hUpper
  exact (not_lt_of_ge hUpper) (hNum.trans_le hlo)

/-- Every unitary perfect number omitting 3 has at least four repeated
odd prime bases. -/
theorem four_le_repeated_card_of_three_not_dvd {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hthree : ¬3 ∣ n) :
    4 ≤ (repeated n).card := by
  by_contra! h
  have h₃ := three_le_repeated_card_of_three_not_dvd hn hthree
  obtain ⟨r,s,t,hr,hs,ht,h5,hrs,hst,hr30,ht512,hmass,hR⟩ :=
    triple_prescription_of_card_three hn hthree (by omega)
  by_cases h43 : t<43
  · exact small_third_contradiction hn hthree hr hs ht h5 hrs hst h43 hmass hR
  · exact large_third_contradiction hn hthree hr hs ht h5 hrs hst hr30 ht512 hmass (by omega) hR

#print axioms four_le_repeated_card_of_three_not_dvd

end Erdos1052LeafWeights
