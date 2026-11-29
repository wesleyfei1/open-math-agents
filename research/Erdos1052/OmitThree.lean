import LeafWeights
import SmoothLeafLoss
import OMAReductions.R_Erdos1052_erdos_1052_R1
import OMAReductions.R_Erdos1052_erdos_1052_R2
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-! The ordinary forest and the mixed-leaf estimate force reciprocal mass
among repeated bases of a unitary perfect number omitting 3. -/
namespace Erdos1052LeafWeights

open Finset
open OMA.R_Erdos1052_erdos_1052_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_none fact2_eq)

def invFactor (n p : ℕ) : ℚ :=
  (p : ℚ)^n.factorization p / (1 + (p : ℚ)^n.factorization p)

private theorem invFactor_eq (n p : ℕ) :
    invFactor n p = 1 - 1 / (1 + (p : ℚ)^n.factorization p) := by
  unfold invFactor
  field_simp
  ring

theorem deficit_ge (S : Finset ℕ) (z : ℕ → ℚ)
    (h0 : ∀ p ∈ S, 0 ≤ z p) (h1 : ∀ p ∈ S, z p ≤ 1) :
    1 - ∑ p ∈ S, z p ≤ ∏ p ∈ S, (1 - z p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    rw [sum_insert hq, prod_insert hq]
    have hs := sum_nonneg (s := S) (fun i hi => h0 i (mem_insert_of_mem hi))
    have hh := ih (fun i hi => h0 i (mem_insert_of_mem hi))
      (fun i hi => h1 i (mem_insert_of_mem hi))
    have hq0 := h0 q (mem_insert_self ..)
    have hq1 := h1 q (mem_insert_self ..)
    nlinarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hq1), mul_nonneg hq0 hs]

private theorem inv_factorization_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, invFactor n p) = 1/2 := by
  have den : (∏ p ∈ n.primeFactors, (1 + (p : ℚ)^n.factorization p)) = 2*n := by
    exact_mod_cast prod_eq_two_mul hn
  have hpos : 0 < (n : ℚ) := by exact_mod_cast hn.2
  unfold invFactor
  rw [prod_div_distrib, den]
  have num : (∏ p ∈ n.primeFactors, (p : ℚ)^n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  rw [num]
  field_simp

private theorem binary_exponent_ge_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3 ∣ n) (h2 : 2 ∈ n.primeFactors) : 2 ≤ n.factorization 2 := by
  have hp : 1 ≤ n.factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors h2)
  by_contra! h
  have he : n.factorization 2 = 1 := by omega
  have h3 : 3 ∣ 1 + 2^n.factorization 2 := by norm_num [he]
  have h3' := h3.trans (Finset.dvd_prod_of_mem (fun p => 1 + p^n.factorization p) h2)
  rw [prod_eq_two_mul hn] at h3'
  exact hthree ((Nat.prime_three.dvd_mul.mp h3').resolve_left (by decide))

theorem repeated_subset_inverse_ge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3 ∣ n) (T : Finset ℕ) (hT : T ⊆ repeated n) :
    1 - (∑ p ∈ T, (1:ℚ)/p)/5 ≤ ∏ p ∈ T, invFactor n p := by
  let z (p : ℕ) := (1 : ℚ)/(1 + (p : ℚ)^n.factorization p)
  have h0 (p : ℕ) (hp : p ∈ T) : 0 ≤ z p := by dsimp [z]; positivity
  have h1 (p : ℕ) (hp : p ∈ T) : z p ≤ 1 := by
    unfold z
    apply (div_le_one (by positivity)).mpr
    linarith [show 0 ≤ (p : ℚ)^n.factorization p by positivity]
  have hpoint (p : ℕ) (hp : p ∈ T) : z p ≤ (1/(p:ℚ))/5 := by
    obtain ⟨hpr, hp2, hd⟩ := (mem_repeated hn.2.ne').mp (hT hp)
    have hp3 : p ≠ 3 := by
      intro he
      subst p
      exact hthree ((dvd_pow_self 3 (by decide : 2 ≠ 0)).trans hd)
    have hp4 : p ≠ 4 := by intro he; subst p; norm_num at hpr
    have h5 : 5 ≤ p := by have := hpr.two_le; omega
    have h5q : (5:ℚ) ≤ p := by exact_mod_cast h5
    have hpos : (0:ℚ) < p := by positivity
    have he := (hpr.pow_dvd_iff_le_factorization hn.2.ne').mp hd
    have hpow : ((p:ℚ)^2) ≤ (p:ℚ)^n.factorization p := by
      exact_mod_cast Nat.pow_le_pow_right hpr.pos he
    dsimp [z]
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [hpow, mul_nonneg hpos.le (sub_nonneg.mpr h5q)]
  have hs := sum_le_sum (s := T) hpoint
  rw [← sum_div] at hs
  calc
    _ ≤ 1 - ∑ p ∈ T, z p := by linarith
    _ ≤ ∏ p ∈ T, (1 - z p) := deficit_ge _ z h0 h1
    _ = _ := by simp only [z, invFactor_eq]

theorem inverse_eq_binary_ordinary_repeated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors) :
    invFactor n 2 * (∏ p ∈ ordinary n, (p : ℚ) / ((p : ℚ) + 1)) *
      (∏ p ∈ repeated n, invFactor n p) = 1/2 := by
  have hdis : Disjoint (ordinary n) (repeated n) := by
    apply disjoint_left.mpr
    intro p ho hr
    have he := (mem_ordinary.mp ho).2.2
    have hp := (mem_repeated hn.2.ne').mp hr
    have hge := (hp.1.pow_dvd_iff_le_factorization hn.2.ne').mp hp.2.2
    omega
  have hu : ordinary n ∪ repeated n = n.primeFactors.erase 2 := by
    ext p
    constructor
    · intro hm
      rcases mem_union.mp hm with hm|hm
      · exact mem_erase.mpr ⟨(mem_ordinary.mp hm).2.1, (mem_ordinary.mp hm).1⟩
      · exact (mem_filter.mp hm).1
    · intro hm
      obtain ⟨hne, hpf⟩ := mem_erase.mp hm
      have hp := Nat.prime_of_mem_primeFactors hpf
      have he := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpf)
      by_cases h : n.factorization p = 1
      · exact mem_union_left _ (mem_ordinary.mpr ⟨hpf, hne, h⟩)
      · exact mem_union_right _ ((mem_repeated hn.2.ne').mpr
          ⟨hp,hne,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have hf : (∏ p ∈ ordinary n, (p : ℚ) / ((p : ℚ) + 1)) =
      ∏ p ∈ ordinary n, invFactor n p := by
    apply prod_congr rfl
    intro p hp
    simp [invFactor, (mem_ordinary.mp hp).2.2, add_comm]
  rw [hf, mul_assoc, ← prod_union hdis, hu, mul_comm]
  exact (prod_erase_mul _ (invFactor n) h2).trans (inv_factorization_product hn)

theorem terminal_member_facts {n p : ℕ} (hp : p ∈ terminals n) :
    p.Prime ∧ p ≠ 2 ∧ (p+1).primeFactors ⊆ insert 2 (repeated n) := by
  obtain ⟨ho, hs⟩ := mem_filter.mp hp
  exact ⟨Nat.prime_of_mem_primeFactors (mem_ordinary.mp ho).1, (mem_ordinary.mp ho).2.1, hs⟩

private theorem pure_of_unmixed {n p : ℕ} (hp : p ∈ terminals n)
    (h : ¬∃ r ∈ repeated n, r ∣ p+1) : ∃ a : ℕ, p+1 = 2^a := by
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime
  intro r hr hne hd
  have hm := (terminal_member_facts hp).2.2 (Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩)
  exact h ⟨r, (mem_insert.mp hm).resolve_left hne, hd⟩

private noncomputable def pureTerminals (n : ℕ) : Finset ℕ := by
  classical
  exact (terminals n).filter (fun p => ¬∃ r ∈ repeated n, r ∣ p+1)

private theorem pure_product_ge {n : ℕ} (hthree : ¬3 ∣ n) :
    (11:ℚ)/16 ≤ ∏ p ∈ pureTerminals n, terminalFactor p := by
  unfold pureTerminals
  exact pure_mersenne_product_ge _
    (fun p hp => (terminal_member_facts (mem_filter.mp hp).1).1)
    (fun hp => hthree (Nat.dvd_of_mem_primeFactors
      (mem_ordinary.mp (mem_filter.mp (mem_filter.mp hp).1).1).1))
    (fun p hp => pure_of_unmixed (mem_filter.mp hp).1 (mem_filter.mp hp).2)

theorem inverse_binary_ge {n a : ℕ} (he : a ≤ n.factorization 2) :
    (2 : ℚ)^a / (1 + (2 : ℚ)^a) ≤ invFactor n 2 := by
  have hpow : (2:ℚ)^a ≤ (2:ℚ)^n.factorization 2 := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  change _ ≤ (2:ℚ)^n.factorization 2 / (1 + (2:ℚ)^n.factorization 2)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hpow]

private theorem mass_contradiction {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3 ∣ n) {b B C : ℚ} (hb : (∑ p ∈ repeated n, (1:ℚ)/p) ≤ b)
    (hb' : b ≤ 1/10) (hB0 : 0 ≤ B) (hBin : B ≤ invFactor n 2)
    (hC0 : 0 ≤ C) (hpure : C ≤ ∏ p ∈ pureTerminals n, terminalFactor p)
    (hnumeric : 1/2 < B * (C * (1 - 2*b/(1-b))) * (1 - b/5)) : False := by
  classical
  let t := ∑ p ∈ repeated n, (1:ℚ)/p
  change t ≤ b at hb
  have ht1 : t < 1 := by linarith
  have hb1 : b < 1 := by linarith
  have hmix0 : 0 ≤ 1 - 2*b/(1-b) := by
    have h := (div_le_one (sub_pos.mpr hb1)).mpr (by linarith : 2*b ≤ 1-b)
    linarith
  let mixed := (terminals n).filter (fun p => ∃ r ∈ repeated n, r ∣ p+1)
  have hmixed := Erdos1052Leaf.smooth_leaf_loss_le (repeated n) mixed
    (fun p hp => ⟨((mem_repeated hn.2.ne').mp hp).1, ((mem_repeated hn.2.ne').mp hp).2.1⟩)
    (fun p hp => by
      obtain ⟨hp', he⟩ := mem_filter.mp hp
      obtain ⟨hpr,hne,hsub⟩ := terminal_member_facts hp'
      exact ⟨hpr.odd_of_ne_two hne,hsub,he⟩) ht1
  have hmon : 2*t/(1-t) ≤ 2*b/(1-b) := by
    apply (div_le_div_iff₀ (sub_pos.mpr ht1) (sub_pos.mpr hb1)).mpr
    nlinarith only [hb]
  have hM := terminal_deficit mixed (fun p hp =>
    (terminal_member_facts (mem_filter.mp hp).1).1.one_lt.le)
  unfold terminalLoss at hM
  have hMixedProd : 1 - 2*b/(1-b) ≤ ∏ p ∈ mixed, terminalFactor p := by
    linarith only [hM,hmixed,hmon]
  have hs := prod_filter_mul_prod_filter_not (terminals n)
    (fun p => ∃ r ∈ repeated n, r ∣ p+1) terminalFactor
  change (∏ p ∈ mixed, terminalFactor p) * (∏ p ∈ pureTerminals n, terminalFactor p) =
    ∏ p ∈ terminals n, terminalFactor p at hs
  have hOrd : C * (1 - 2*b/(1-b)) ≤ ∏ p ∈ ordinary n, (p:ℚ)/((p:ℚ)+1) := by
    rw [mul_comm]
    calc
      _ ≤ (∏ p ∈ mixed, terminalFactor p) * (∏ p ∈ pureTerminals n, terminalFactor p) :=
        mul_le_mul hMixedProd hpure hC0 (by linarith)
      _ = _ := hs
      _ ≤ _ := inverse_ordinary_ge_terminal_product hn
  have hRep : 1-b/5 ≤ ∏ p ∈ repeated n, invFactor n p := by
    have hh := repeated_subset_inverse_ge hn hthree (repeated n) (Subset.refl _)
    change 1-t/5 ≤ _ at hh
    linarith
  have hd2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd2,hn.2.ne'⟩
  have hOrd0 : 0 ≤ C * (1 - 2*b/(1-b)) := mul_nonneg hC0 hmix0
  have hl := mul_le_mul hBin hOrd hOrd0 (hB0.trans hBin)
  have hprod := mul_le_mul hl hRep (by linarith)
    (show 0 ≤ invFactor n 2 * (∏ p ∈ ordinary n, (p:ℚ)/((p:ℚ)+1)) from
      mul_nonneg (hB0.trans hBin) (hOrd0.trans hOrd))
  rw [inverse_eq_binary_ordinary_repeated hn h2] at hprod
  exact (not_lt_of_ge hprod) hnumeric

/-- Omitting 3 forces reciprocal mass among the repeated odd bases,
independently of their number. -/
theorem repeated_mass_gt_one_div_thirty_two_of_three_not_dvd {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hthree : ¬3 ∣ n) :
    (1:ℚ)/32 < ∑ p ∈ repeated n, 1/(p:ℚ) := by
  by_contra! ht
  have hd2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd2,hn.2.ne'⟩
  have hBin : (4:ℚ)/5 ≤ invFactor n 2 := by
    have h := inverse_binary_ge (binary_exponent_ge_two hn hthree h2)
    norm_num at h
    exact h
  exact mass_contradiction hn hthree ht (by norm_num) (by norm_num) hBin (by norm_num)
    (pure_product_ge hthree) (by norm_num)

theorem repeated_mass_gt_one_div_sixty_four_of_three_not_dvd {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hthree : ¬3 ∣ n) :
    (1:ℚ)/64 < ∑ p ∈ repeated n, 1/(p:ℚ) :=
  (by norm_num : (1:ℚ)/64 ≤ 1/32).trans_lt
    (repeated_mass_gt_one_div_thirty_two_of_three_not_dvd hn hthree)

theorem repeated_mass_gt_one_div_ten_of_three_not_dvd {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hthree : ¬3 ∣ n) (ha : 6 ≤ n.factorization 2) :
    (1:ℚ)/10 < ∑ p ∈ repeated n, 1/(p:ℚ) := by
  by_contra! ht
  have hBin : (64:ℚ)/65 ≤ invFactor n 2 := by
    have h := inverse_binary_ge ha
    norm_num at h
    exact h
  exact mass_contradiction hn hthree ht le_rfl (by norm_num) hBin (by norm_num)
    (pure_product_ge hthree) (by norm_num)

/-- A reciprocal mass lower bound on a bounded finite set gives a small member. -/
theorem exists_lt_mul_of_reciprocal_mass {T : Finset ℕ} {m K : ℕ} (hm : 0 < m)
    (hmass : (1:ℚ)/m < ∑ p ∈ T, 1/(p:ℚ)) (hK : T.card ≤ K) :
    ∃ p ∈ T, p < m*K := by
  have hmq : (0:ℚ) < m := by exact_mod_cast hm
  have hKpos : 0 < K := by
    by_contra! h
    have he : T = ∅ := card_eq_zero.mp (by omega)
    rw [he, sum_empty] at hmass
    have hp : (0:ℚ) < 1/(m:ℚ) := by positivity
    linarith
  by_contra! h
  have hKq : (0:ℚ) < K := by exact_mod_cast hKpos
  have hbound : (∑ p ∈ T, (1:ℚ)/p) ≤ 1/(m:ℚ) := by
    calc
      _ ≤ ∑ _ ∈ T, (1:ℚ)/(m*K) := by
        apply sum_le_sum
        intro p hp
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast h p hp
      _ = (T.card:ℚ) / (m*K) := by simp [div_eq_mul_inv]
      _ ≤ (K:ℚ)/(m*K) := div_le_div_of_nonneg_right (by exact_mod_cast hK) (by positivity)
      _ = 1/(m:ℚ) := by field_simp
  exact (not_lt_of_ge hbound) hmass

/-- For bounded repeated-base count, the full mass bound forces a small
repeated base even when the binary exponent has no bound. -/
theorem exists_repeated_lt_ten_mul_of_three_not_dvd {n K : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hthree : ¬3 ∣ n) (ha : 6 ≤ n.factorization 2)
    (hK : (repeated n).card ≤ K) : ∃ p ∈ repeated n, p < 10*K :=
  exists_lt_mul_of_reciprocal_mass (by decide)
    (repeated_mass_gt_one_div_ten_of_three_not_dvd hn hthree ha) hK

theorem binary_six_le_of_three_not_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3 ∣ n) : 6 ≤ n.factorization 2 := by
  have hs := branch_none hn (fun p => mem_repeated (p := p) hn.2.ne') hthree
  rw [← fact2_eq n] at hs
  by_contra! ha
  have he := hs.1
  have hlt : n.factorization 2 < 5 := by omega
  rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn hlt with rfl | rfl | rfl <;>
    norm_num at hthree

theorem repeated_mass_gt_one_div_ten_of_three_not_dvd_unconditional {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hthree : ¬3 ∣ n) :
    (1:ℚ)/10 < ∑ p ∈ repeated n, 1/(p:ℚ) :=
  repeated_mass_gt_one_div_ten_of_three_not_dvd hn hthree (binary_six_le_of_three_not_dvd hn hthree)

/-- The seed has a repeated divisor in the class 2 modulo 3. Together
with the mass bound this leaves only 5 as a possible singleton. -/
theorem repeated_eq_singleton_five_of_card_le_one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3 ∣ n) (hcard : (repeated n).card ≤ 1) : repeated n = {5} := by
  obtain ⟨p, hp, hsmall⟩ := exists_repeated_lt_ten_mul_of_three_not_dvd hn hthree
    (binary_six_le_of_three_not_dvd hn hthree) hcard
  have hs := branch_none hn (fun p => mem_repeated (p := p) hn.2.ne') hthree
  obtain ⟨r, hr, hmod, _⟩ := hs.2.2.2.2.1
  have hep := card_le_one_iff.mp hcard hp hr
  rw [← hep] at hmod
  have ⟨hprime, hne, _⟩ := (mem_repeated hn.2.ne').mp hp
  have h5 : p = 5 := by
    have hlo := hprime.two_le
    interval_cases p <;> norm_num at *
  have h5mem : 5 ∈ repeated n := h5 ▸ hp
  exact eq_singleton_iff_unique_mem.mpr ⟨h5mem, fun q hq => card_le_one_iff.mp hcard hq h5mem⟩

/-- When 5 is the only repeated base, each ordinary terminal has a prime
shift of the form 2^s 5^j and is 1 modulo 3. -/
theorem terminal_shape_of_singleton_five {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3 ∣ n) (hR : repeated n = {5}) (hp : p ∈ terminals n) :
    p.Prime ∧ p % 3 = 1 ∧ p ≠ 5 ∧ ∃ s j : ℕ, 1 ≤ s ∧ p+1 = 2^s * 5^j := by
  obtain ⟨hpr, hp2, hsub⟩ := terminal_member_facts hp
  obtain ⟨hpf, _, hval⟩ := mem_ordinary.mp (mem_filter.mp hp).1
  have hs := branch_none hn (fun p => mem_repeated (p := p) hn.2.ne') hthree
  have hmod := hs.2.2.1 p hpf hp2 hval
  refine ⟨hpr, hmod, by omega, ?_⟩
  obtain ⟨s, j, hshape⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_mul_pow_of_odd_primes_eq
      (M := p+1) (z := 5) (by omega) (fun q hq hq2 hd => by
        have hmem := hsub (Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩)
        exact mem_singleton.mp (hR ▸ (mem_insert.mp hmem).resolve_left hq2))
  refine ⟨s, j, ?_, hshape⟩
  by_contra! h
  have hs0 : s = 0 := by omega
  have htwo : 2 ∣ p+1 := even_iff_two_dvd.mp (hpr.odd_of_ne_two hp2).add_one
  rw [hshape, hs0, pow_zero, one_mul] at htwo
  have hodd : Odd ((5:ℕ)^j) := (by decide : Odd (5:ℕ)).pow
  obtain ⟨k, hk⟩ := hodd
  omega

theorem terminal_product_le_of_singleton_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3 ∣ n) (hR : repeated n = {5}) :
    (∏ p ∈ terminals n, terminalFactor p) ≤ (65/128:ℚ) * (1 + 1/(5:ℚ)^2) := by
  have hmem : 5 ∈ repeated n := by simp [hR]
  have h5 : (5:ℕ).Prime := by decide
  have he := (h5.pow_dvd_iff_le_factorization hn.2.ne').mp
    ((mem_repeated hn.2.ne').mp hmem).2.2
  have hpow : (25:ℚ) ≤ (5:ℚ)^n.factorization 5 := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 5) he)
  have hRep : (25:ℚ)/26 ≤ invFactor n 5 := by
    change _ ≤ (5:ℚ)^n.factorization 5 / (1+(5:ℚ)^n.factorization 5)
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
    linarith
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
  have hmul := mul_le_mul (mul_le_mul hb ho hT hb0) hRep (by norm_num)
    (mul_nonneg hb0 (hT.trans ho))
  have hd2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd2,hn.2.ne'⟩
  have htotal := inverse_eq_binary_ordinary_repeated hn h2
  rw [hR, prod_singleton] at htotal
  rw [htotal] at hmul
  norm_num at hmul ⊢
  linarith only [hmul]

#print axioms repeated_mass_gt_one_div_sixty_four_of_three_not_dvd
#print axioms repeated_mass_gt_one_div_thirty_two_of_three_not_dvd
#print axioms repeated_mass_gt_one_div_ten_of_three_not_dvd
#print axioms exists_repeated_lt_ten_mul_of_three_not_dvd
#print axioms repeated_mass_gt_one_div_ten_of_three_not_dvd_unconditional
#print axioms repeated_eq_singleton_five_of_card_le_one
#print axioms terminal_shape_of_singleton_five
#print axioms terminal_product_le_of_singleton_five

end Erdos1052LeafWeights
