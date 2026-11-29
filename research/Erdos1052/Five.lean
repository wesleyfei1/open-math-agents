import FourExclusion
import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! Abundance and valuation constraints with five simple odd prime factors. -/
namespace Erdos1052Five

open Finset Erdos1052Four
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private def core : Finset ℕ := {3, 5, 7}
private def smallPrimes : Finset ℕ := {3, 5, 7, 11, 13, 17, 19}

private theorem ordinary_mem {n p : ℕ} (hp : p ∈ ordinary n) :
    p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 := mem_filter.mp hp

private theorem ordinary_prime {n p : ℕ} (hp : p ∈ ordinary n) : p.Prime :=
  Nat.prime_of_mem_primeFactors (ordinary_mem hp).1

private theorem ordinary_shift_nonsquare {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {P : Finset ℕ} (hsub : P ⊆ ordinary n) :
    ∀ p ∈ P, ¬ p^2 ∣ ∏ q ∈ P, (q+1) := by
  intro p hp hd
  have hpf : P ⊆ n.primeFactors := fun q hq => (ordinary_mem (hsub hq)).1
  have hprod : (∏ q ∈ P, (q+1)) ∣ 2*n := by
    have h := prod_dvd_prod_of_subset P n.primeFactors (fun q => 1 + q^n.factorization q) hpf
    have heq : (∏ q ∈ P, (1 + q^n.factorization q)) = ∏ q ∈ P, (q+1) := by
      apply prod_congr rfl
      intro q hq
      rw [(ordinary_mem (hsub hq)).2.2, pow_one, Nat.add_comm]
    rwa [heq, prod_eq_two_mul hn] at h
  obtain ⟨_, hp2, he⟩ := ordinary_mem (hsub hp)
  have hprime := ordinary_prime (hsub hp)
  have hval := (hprime.pow_dvd_iff_le_factorization
    (Nat.mul_ne_zero (by decide : (2:ℕ) ≠ 0) hn.2.ne')).mp (hd.trans hprod)
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hp2, zero_add, he] at hval
  omega

private theorem small_core_certificate :
    ∀ P ∈ smallPrimes.powerset, P.card ≤ 5 →
      (∀ p ∈ P, ¬ p^2 ∣ ∏ q ∈ P, (q+1)) →
      2 ≤ (1+1/1024)*(1217/1000) * (∏ p ∈ P, correction p) *
        correction 23 ^ (5-P.card) →
      core ⊆ P := by
  decide +kernel

private theorem small_core_subset {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (hcard : (ordinary n).card ≤ 5) :
    core ⊆ ordinary n := by
  let S := ordinary n
  let P := S.filter (· ≤ 19)
  let Q := S.filter (19 < ·)
  change S.card ≤ 5 at hcard
  have hsub : P ⊆ S := filter_subset _ _
  have hP : P ∈ smallPrimes.powerset := by
    apply mem_powerset.mpr
    intro p hp
    obtain ⟨hm, hmax⟩ := mem_filter.mp hp
    have hpr := ordinary_prime hm
    have hne := (ordinary_mem hm).2.1
    interval_cases p <;> norm_num [smallPrimes] at *
  have hcount : P.card + Q.card = S.card := by
    simpa only [P, Q, not_le] using
      card_filter_add_card_filter_not (s := S) (p := fun p => p ≤ 19)
  have htail : (∏ p ∈ Q, correction p) ≤ correction 23 ^ (5-P.card) := by
    calc
      _ ≤ ∏ _ ∈ Q, correction 23 := prod_le_prod
        (fun p hp => (correction_pos (ordinary_prime (mem_filter.mp hp).1).pos).le)
        (fun p hp => by
          obtain ⟨hm, hmin⟩ := mem_filter.mp hp
          have hpr := ordinary_prime hm
          refine correction_antitone (by decide : 3 ≤ 23) ?_
          by_contra! hmax
          interval_cases p <;> norm_num at *)
      _ = correction 23 ^ Q.card := by simp
      _ ≤ _ := pow_le_pow_right₀ (by norm_num [correction]) (by omega)
  have hsplit : (∏ p ∈ P, correction p) * (∏ p ∈ Q, correction p) =
      ∏ p ∈ S, correction p := by
    simp only [P, Q, ← not_le, prod_filter_mul_prod_filter_not]
  have hpos : 0 ≤ (1+1/1024)*(1217/1000) * ∏ p ∈ P, correction p := by
    apply mul_nonneg (by norm_num)
    exact prod_nonneg (fun p hp => (correction_pos (ordinary_prime (hsub hp)).pos).le)
  have hab := ordinary_abundance_le hn ha
  change 2 ≤ (1+1/1024)*(1217/1000) * ∏ p ∈ S, correction p at hab
  rw [← hsplit, ← mul_assoc] at hab
  exact (small_core_certificate P hP (by omega) (ordinary_shift_nonsquare hn hsub)
    (hab.trans (mul_le_mul_of_nonneg_left htail hpos))).trans hsub

private theorem no_other_three_donor {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hcore : core ⊆ ordinary n) (hp : p ∈ ordinary n) (hne : p ≠ 5) :
    ¬ 3 ∣ p+1 := by
  intro hd
  obtain ⟨h5, _, e5⟩ := ordinary_mem (hcore (by decide : 5 ∈ core))
  obtain ⟨hpf, _, ep⟩ := ordinary_mem hp
  have e3 := (ordinary_mem (hcore (by decide : 3 ∈ core))).2.2
  exact hne (single_donor hn (by decide : Nat.Prime 3) (by decide) e3 hpf h5
    (by simpa [ep, Nat.add_comm] using hd) (by norm_num [e5]))

private theorem exists_two_extras {n : ℕ} (hcore : core ⊆ ordinary n)
    (hcard : (ordinary n).card = 5) :
    ∃ p q, p < q ∧ p ∉ core ∧ q ∉ core ∧ ordinary n = insert p (insert q core) := by
  have hc : (ordinary n \ core).card = 2 := by
    rw [card_sdiff_of_subset hcore, hcard]
    decide
  obtain ⟨p, q, hne, hpair⟩ := card_eq_two.mp hc
  have hfirst : p ∉ core := (mem_sdiff.mp (hpair.symm ▸ (mem_insert_self p {q}))).2
  have hsecond : q ∉ core :=
    (mem_sdiff.mp (hpair.symm ▸ (mem_insert_of_mem (mem_singleton_self q)))).2
  have heq : ordinary n = insert p (insert q core) := by
    rw [← sdiff_union_of_subset hcore, hpair]
    ext r
    simp
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨p, q, hlt, hfirst, hsecond, heq⟩
  · exact ⟨q, p, hlt, hsecond, hfirst, heq.trans (insert_comm p q core)⟩

private theorem thirteen_or_nineteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (hcard : (ordinary n).card = 5) :
    13 ∈ ordinary n ∨ 19 ∈ ordinary n := by
  by_contra! h
  obtain ⟨h13, h19⟩ := h
  have hcore := small_core_subset hn ha hcard.le
  obtain ⟨p, q, hpq, hpout, hqout, heq⟩ := exists_two_extras hcore hcard
  have hp : p ∈ ordinary n := heq.symm ▸ mem_insert_self p _
  have hq : q ∈ ordinary n := heq.symm ▸ mem_insert_of_mem (mem_insert_self q _)
  have hbound (r : ℕ) (hr : r ∈ ordinary n) (hrout : r ∉ core) : 31 ≤ r := by
    have hpr := ordinary_prime hr
    have hr2 := (ordinary_mem hr).2.1
    have hr13 : r ≠ 13 := fun e => h13 (e ▸ hr)
    have hr19 : r ≠ 19 := fun e => h19 (e ▸ hr)
    have hd := no_other_three_donor hn hcore hr
      (fun e => hrout (e ▸ (by decide : 5 ∈ core)))
    by_contra! hmax
    interval_cases r <;> norm_num [core] at *
  have hp31 := hbound p hp hpout
  have hq37 : 37 ≤ q := by
    have hq31 := hbound q hq hqout
    have hpr := ordinary_prime hq
    by_contra! hmax
    interval_cases q <;> (norm_num at *; try omega)
  have hab := ordinary_abundance_le hn ha
  rw [heq, prod_insert (show p ∉ insert q core by simp [hpq.ne, hpout]), prod_insert hqout] at hab
  have hpC := correction_antitone (by decide : 3 ≤ 31) hp31
  have hqC := correction_antitone (by decide : 3 ≤ 37) hq37
  have hprod := mul_le_mul hpC hqC (correction_pos (ordinary_prime hq).pos).le
    (by norm_num [correction] : 0 ≤ correction 31)
  rw [← mul_assoc, mul_comm ((1+1/1024)*(1217/1000) : ℚ), mul_assoc] at hab
  have hmul := mul_le_mul_of_nonneg_right hprod
    (show 0 ≤ ((1+1/1024)*(1217/1000):ℚ) * ∏ r ∈ core, correction r by
      norm_num [core, correction])
  have hcap : ((1+1/1024)*(1217/1000):ℚ) * (∏ r ∈ core, correction r) *
      (correction 31 * correction 37) < 2 := by decide +kernel
  nlinarith only [hab, hmul, hcap]

private theorem extra_of_core {n r : ℕ} (hcore : core ⊆ ordinary n)
    (hr : r ∈ ordinary n) (hrout : r ∉ core) (hcard : (ordinary n).card = 5) :
    ∃ q, q ∉ insert r core ∧ ordinary n = insert q (insert r core) := by
  have hsub : insert r core ⊆ ordinary n := insert_subset hr hcore
  have hc : (ordinary n \ insert r core).card = 1 := by
    rw [card_sdiff_of_subset hsub, card_insert_of_notMem hrout, hcard]
    decide
  obtain ⟨q, hq⟩ := card_eq_one.mp hc
  refine ⟨q, (mem_sdiff.mp (hq.symm ▸ mem_singleton_self q)).2, ?_⟩
  rw [← sdiff_union_of_subset hsub, hq]
  ext p
  simp only [mem_union, mem_insert, mem_singleton]

private def simpleAbundance (p : ℕ) : ℚ := 1 + 1/(p:ℚ)

private theorem abundance_one_le (n p : ℕ) : 1 ≤ abundance n p := by
  unfold abundance
  have h : (0:ℚ) ≤ 1/(p:ℚ)^n.factorization p := by positivity
  linarith

private theorem abundance_split {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) :
    abundance n 2 * (∏ p ∈ ordinary n, simpleAbundance p) *
      (∏ p ∈ n.primeFactors \ insert 2 (ordinary n), abundance n p) = 2 := by
  have hd2 := (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd2, hn.2.ne'⟩
  have hnot : 2 ∉ ordinary n := fun hp => (ordinary_mem hp).2.1 rfl
  have hsub : insert 2 (ordinary n) ⊆ n.primeFactors :=
    insert_subset h2 (fun _ hp => (ordinary_mem hp).1)
  have hprod := (prod_sdiff (f := abundance n) hsub).trans (abundance_product hn)
  have hsimple : (∏ p ∈ ordinary n, abundance n p) =
      ∏ p ∈ ordinary n, simpleAbundance p := by
    exact prod_congr rfl fun p hp => by
      simp [simpleAbundance, abundance, (ordinary_mem hp).2.2]
  rwa [prod_insert hnot, hsimple, mul_comm] at hprod

private theorem abundance_lt_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) :
    (∏ p ∈ ordinary n, simpleAbundance p) < 2 := by
  have hbinary : 1 < abundance n 2 := by
    unfold abundance
    have h : (0:ℚ) < 1/(2:ℚ)^n.factorization 2 := by positivity
    linarith
  have hodd : 0 < ∏ p ∈ ordinary n, simpleAbundance p :=
    prod_pos fun p hp => by
      have h : (0:ℚ) < p := by exact_mod_cast (ordinary_prime hp).pos
      unfold simpleAbundance
      positivity
  have hrep : 1 ≤ ∏ p ∈ n.primeFactors \ insert 2 (ordinary n), abundance n p :=
    one_le_prod fun p _ => abundance_one_le n p
  calc
    (∏ p ∈ ordinary n, simpleAbundance p) <
        abundance n 2 * (∏ p ∈ ordinary n, simpleAbundance p) := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hbinary hodd
    _ ≤ abundance n 2 * (∏ p ∈ ordinary n, simpleAbundance p) *
        (∏ p ∈ n.primeFactors \ insert 2 (ordinary n), abundance n p) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hrep (mul_nonneg (le_trans zero_le_one hbinary.le) hodd.le)
    _ = 2 := abundance_split hn ha

private theorem extra_ge_sixty_seven {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (hqout : q ∉ insert 13 core)
    (heq : ordinary n = insert q (insert 13 core)) : 67 ≤ q := by
  have hq : q ∈ ordinary n := heq.symm ▸ mem_insert_self q _
  have hpr := ordinary_prime hq
  have hp : (0:ℚ) < q := by exact_mod_cast hpr.pos
  have h := abundance_lt_two hn ha
  rw [heq, prod_insert hqout] at h
  have hfour : (∏ p ∈ insert 13 core, simpleAbundance p) = 128/65 := by decide +kernel
  rw [hfour] at h
  by_contra! hmax
  have hq64 : q ≤ 64 := by
    by_contra! hm
    interval_cases q <;> norm_num at *
  have hweight : (65/64:ℚ) ≤ simpleAbundance q := by
    unfold simpleAbundance
    have h' := one_div_le_one_div_of_le hp (by exact_mod_cast hq64 : (q:ℚ) ≤ 64)
    exact (by norm_num : (65/64:ℚ) = 1+1/64).le.trans (add_le_add_right h' 1)
  linarith only [h, hweight]

private def minimumExponent (p : ℕ) : ℕ :=
  if (1+p^2).Coprime 15 then 2 else if (1+p^3).Coprime 15 then 3 else 4

private def restrictedAbundance (minimum : ℕ → ℕ) (p : ℕ) : ℚ := 1 + 1/(p:ℚ)^minimum p

private def restrictedPrimes : Finset ℕ :=
  (Icc 11 499).filter (fun p => p.Prime ∧ p ≠ 19)

-- The candidate for the fifth simple prime may also be included in the repeated
-- baseline. Retaining it makes the numerical certificate uniform in that prime.
private theorem restricted_certificate :
    (1+1/1024)*(4/3)*(6/5)*(8/7)*(20/19)*(44/43)*
      ((∏ p ∈ restrictedPrimes, restrictedAbundance minimumExponent p)*(1000/999)) < (2:ℚ) := by
  decide +kernel

private theorem minimumExponent_le {p e : ℕ} (he : 2 ≤ e)
    (hc : (1+p^e).Coprime 15) : minimumExponent p ≤ e := by
  unfold minimumExponent
  split
  · exact he
  · rename_i htwo
    have hn : e ≠ 2 := fun eq => htwo (eq ▸ hc)
    split
    · omega
    · rename_i hthree
      have hm : e ≠ 3 := fun eq => hthree (eq ▸ hc)
      omega

private theorem restricted_cap {n : ℕ} (R : Finset ℕ) (minimum : ℕ → ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ 11 ≤ p ∧ p ≠ 19 ∧ 2 ≤ n.factorization p ∧
      minimum p ≤ n.factorization p) :
    (∏ p ∈ R, abundance n p) ≤
      (∏ p ∈ restrictedPrimes, restrictedAbundance minimum p)*(1000/999) := by
  let P := R.filter (· ≤ 499)
  let Q := R.filter (499 < ·)
  have hsmall : (∏ p ∈ P, abundance n p) ≤
      ∏ p ∈ restrictedPrimes, restrictedAbundance minimum p := by
    have hsub : P ⊆ restrictedPrimes := by
      intro p hp
      obtain ⟨hm, hu⟩ := mem_filter.mp hp
      obtain ⟨hpr, hl, hne, _, _⟩ := hR p hm
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, hu⟩, hpr, hne⟩
    calc
      _ ≤ ∏ p ∈ P, restrictedAbundance minimum p := prod_le_prod
        (fun p _ => (abundance_one_le n p).trans' zero_le_one) (fun p hp => by
          obtain ⟨hpr, _, _, _, he⟩ := hR p (mem_filter.mp hp).1
          exact abundance_le hpr.pos he)
      _ ≤ _ := prod_le_prod_of_subset_of_one_le hsub
        (fun p _ => by unfold restrictedAbundance; positivity) (fun p _ _ => by
          unfold restrictedAbundance
          have h : (0:ℚ) ≤ 1/(p:ℚ)^minimum p := by positivity
          linarith)
  have hlarge : (∏ p ∈ Q, abundance n p) ≤ 1000/999 := by
    calc
      _ ≤ ∏ p ∈ Q, (1 + ((p:ℚ)^2)⁻¹) := prod_le_prod
        (fun p _ => (abundance_one_le n p).trans' zero_le_one) (fun p hp => by
          obtain ⟨hpr, _, _, he, _⟩ := hR p (mem_filter.mp hp).1
          simpa only [one_div] using abundance_le hpr.pos he)
      _ ≤ 1 + (2*(501:ℚ)-3)⁻¹ := by
        apply OMA.R_Erdos1052_erdos_1052_R2.odd_square_tail Q 501 (by decide)
        intro p hp
        obtain ⟨hm, hmin⟩ := mem_filter.mp hp
        obtain ⟨i, hi⟩ := (hR p hm).1.odd_of_ne_two (by omega)
        exact ⟨by omega, ⟨i, hi⟩⟩
      _ = _ := by norm_num
  rw [← show (∏ p ∈ P, abundance n p) * (∏ p ∈ Q, abundance n p) =
      ∏ p ∈ R, abundance n p by
    simp only [P, Q, ← not_le, prod_filter_mul_prod_filter_not]]
  exact mul_le_mul hsmall hlarge
    (prod_nonneg fun p _ => (abundance_one_le n p).trans' zero_le_one)
    (prod_nonneg fun p _ => by unfold restrictedAbundance; positivity)

private theorem repeated_coprime_fifteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hcore : core ⊆ ordinary n) (h19 : 19 ∈ ordinary n) :
    ∀ p ∈ n.primeFactors \ insert 2 (ordinary n),
      p.Prime ∧ 11 ≤ p ∧ p ≠ 19 ∧ 2 ≤ n.factorization p ∧
      (1+p^n.factorization p).Coprime 15 := by
  intro p hp
  obtain ⟨hpf, hout⟩ := mem_sdiff.mp hp
  have hpr := Nat.prime_of_mem_primeFactors hpf
  have hp2 : p ≠ 2 := fun e => hout (mem_insert.mpr (Or.inl e))
  have hpS : p ∉ ordinary n := fun h => hout (mem_insert_of_mem h)
  have hpC : p ∉ core := fun hm => hpS (hcore hm)
  have hp11 : 11 ≤ p := by
    by_contra! h
    interval_cases p <;> norm_num [core] at *
  have hp19 : p ≠ 19 := fun e => hpS (e ▸ h19)
  have epos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpf)
  have he : 2 ≤ n.factorization p := by
    by_contra! h
    exact hpS (mem_filter.mpr ⟨hpf, hp2, by omega⟩)
  have exhausted (r t : ℕ) (hr : r ∈ ordinary n) (ht : t ∈ ordinary n)
      (hd : r ∣ t+1) : (1+p^n.factorization p).Coprime r := by
    apply ((ordinary_prime hr).coprime_iff_not_dvd.mpr ?_).symm
    intro h
    obtain ⟨htpf, _, et⟩ := ordinary_mem ht
    have e := single_donor hn (ordinary_prime hr) (ordinary_mem hr).2.1 (ordinary_mem hr).2.2
      hpf htpf h (by simpa [et, Nat.add_comm] using hd)
    exact hpS (e ▸ ht)
  exact ⟨hpr, hp11, hp19, he, Nat.coprime_mul_iff_right.mpr
    ⟨exhausted 3 5 (hcore (by decide)) (hcore (by decide)) (by decide),
      exhausted 5 19 (hcore (by decide)) h19 (by decide)⟩⟩

private theorem extra_near_nineteen {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (h13 : 13 ∉ ordinary n)
    (hqout : q ∉ insert 19 core)
    (heq : ordinary n = insert q (insert 19 core)) : q = 31 ∨ q = 37 := by
  have hcore : core ⊆ ordinary n := by
    rw [heq]
    exact (subset_insert 19 core).trans (subset_insert q _)
  have h19 : 19 ∈ ordinary n := heq.symm ▸ mem_insert_of_mem (mem_insert_self 19 _)
  have hq : q ∈ ordinary n := heq.symm ▸ mem_insert_self q _
  have hq5 : q ≠ 5 := fun e => hqout (e ▸ (by decide : 5 ∈ insert 19 core))
  have hq13 : q ≠ 13 := fun e => h13 (e ▸ hq)
  have hq3 := no_other_three_donor hn hcore hq hq5
  have hqprime := ordinary_prime hq
  have hq43 : q < 43 := by
    by_contra! h
    have hqcap : simpleAbundance q ≤ 44/43 := by
      unfold simpleAbundance
      have h' := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 43)
        (by exact_mod_cast h : (43:ℚ) ≤ q)
      calc
        _ ≤ 1+1/43 := add_le_add_right h' 1
        _ = _ := by norm_num
    have hab2 : abundance n 2 ≤ 1+1/1024 :=
      (abundance_le (by decide : 0 < 2) ha).trans (by norm_num)
    have hrep := restricted_cap _ minimumExponent (fun p hp => by
      obtain ⟨hpr, hmin, hne, he, hc⟩ := repeated_coprime_fifteen hn hcore h19 p hp
      exact ⟨hpr, hmin, hne, he, minimumExponent_le he hc⟩)
    have hsplit := abundance_split hn ha
    let headWeight : ℚ := (4/3)*(6/5)*(8/7)*(20/19)
    have hsimp : (∏ p ∈ ordinary n, simpleAbundance p) = simpleAbundance q * headWeight := by
      rw [heq, prod_insert hqout]
      congr 1
      decide +kernel
    rw [hsimp] at hsplit
    have hqnon : 0 ≤ simpleAbundance q * headWeight := by
      unfold simpleAbundance headWeight
      positivity
    have hh : 0 ≤ headWeight := by norm_num [headWeight]
    have hupper := mul_le_mul
      (mul_le_mul hab2 (mul_le_mul_of_nonneg_right hqcap hh) hqnon (by norm_num))
      hrep (prod_nonneg fun p _ => (abundance_one_le n p).trans' zero_le_one) (by norm_num)
    have hm : 2 ≤ (1+1/1024)*(4/3)*(6/5)*(8/7)*(20/19)*(44/43)*
        ((∏ p ∈ restrictedPrimes, restrictedAbundance minimumExponent p)*(1000/999)) := calc
      2 ≤ (1+1/1024)*((44/43)*headWeight)*
          ((∏ p ∈ restrictedPrimes, restrictedAbundance minimumExponent p)*(1000/999)) :=
        hsplit ▸ hupper
      _ = _ := by ring
    exact restricted_certificate.not_ge hm
  interval_cases q <;> norm_num [core] at *

private theorem ordinary_eq_five_aux {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (hcard : (ordinary n).card = 5) :
    (∃ q ≥ 67, ordinary n = {3,5,7,13,q}) ∨
      ordinary n = {3,5,7,19,31} ∨ ordinary n = {3,5,7,19,37} := by
  have hcore := small_core_subset hn ha hcard.le
  by_cases h13 : 13 ∈ ordinary n
  · obtain ⟨q, hqout, heq⟩ := extra_of_core hcore h13 (by decide) hcard
    refine Or.inl ⟨q, extra_ge_sixty_seven hn ha hqout heq, ?_⟩
    rw [heq]
    ext p
    simp only [core, mem_insert, mem_singleton]
    tauto
  · have h19 := (thirteen_or_nineteen hn ha hcard).resolve_left h13
    obtain ⟨q, hqout, heq⟩ := extra_of_core hcore h19 (by decide) hcard
    apply Or.inr
    rcases extra_near_nineteen hn ha h13 hqout heq with rfl | rfl
    · left
      rw [heq]
      decide
    · right
      rw [heq]
      decide

private theorem nineteen_support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (hcard : (ordinary n).card = 5) (h19 : 19 ∈ ordinary n) :
    ordinary n = {3,5,7,19,31} ∨ ordinary n = {3,5,7,19,37} := by
  rcases ordinary_eq_five_aux hn ha hcard with ⟨q, hq, heq⟩ | h
  · exfalso
    rw [heq] at h19
    simp at h19
    omega
  · exact h

private theorem dvd_pow_succ_iff_remainder {b p t k : ℕ}
    (hperiod : b^t ≡ 1 [MOD p]) : p ∣ b^k+1 ↔ p ∣ b^(k%t)+1 := by
  have hk : k = t*(k/t)+k%t := by
    rw [Nat.add_comm, Nat.mod_add_div]
  have hpow : b^k ≡ b^(k%t) [MOD p] := calc
    b^k = (b^t)^(k/t)*b^(k%t) := by conv_lhs => rw [hk, pow_add, pow_mul]
    _ ≡ 1^(k/t)*b^(k%t) [MOD p] := (hperiod.pow _).mul_right _
    _ ≡ b^(k%t) [MOD p] := by
      simp only [one_pow, one_mul]
      exact Nat.ModEq.refl _
  have h := hpow.add_right 1
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨h.symm.trans, h.trans⟩

private theorem four_dvd_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (hcore : core ⊆ ordinary n) (h19 : 19 ∈ ordinary n) :
    4 ∣ n.factorization 2 := by
  obtain ⟨h5pf, _, e5⟩ := ordinary_mem (hcore (by decide : 5 ∈ core))
  obtain ⟨h19pf, _, e19⟩ := ordinary_mem h19
  have e3 := (ordinary_mem (hcore (by decide : 3 ∈ core))).2.2
  have hd2 := (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd2, hn.2.ne'⟩
  have h3 : n.factorization 2 % 2 ≠ 1 := by
    intro hmod
    have hz : 3 ∣ 2 ^ n.factorization 2 + 1 :=
      (dvd_pow_succ_iff_remainder (by decide : (2:ℕ)^2 ≡ 1 [MOD 3])).mpr (by rw [hmod]; decide)
    exact (by decide : (2:ℕ) ≠ 5) (single_donor hn (by decide : Nat.Prime 3) (by decide)
      e3 h2 h5pf (by simpa [Nat.add_comm] using hz) (by norm_num [e5]))
  have h5 : n.factorization 2 % 4 ≠ 2 := by
    intro hmod
    have hz : 5 ∣ 2 ^ n.factorization 2 + 1 :=
      (dvd_pow_succ_iff_remainder (by decide : (2:ℕ)^4 ≡ 1 [MOD 5])).mpr (by rw [hmod]; decide)
    exact (by decide : (2:ℕ) ≠ 19) (single_donor hn (by decide : Nat.Prime 5) (by decide)
      e5 h2 h19pf (by simpa [Nat.add_comm] using hz) (by norm_num [e19]))
  omega

private def seedOffOrdinary : Finset ℕ := {3, 5, 7, 19, 31, 37}

private theorem no_seed_certificate :
    ∀ p ∈ seedOffOrdinary, ∃ t ∈ ({1, 3, 5, 9} : Finset ℕ),
      0 < t ∧ (16:ℕ)^t ≡ 1 [MOD p] ∧
      ∀ j ∈ range t, ¬ p ∣ (16:ℕ)^j+1 := by
  decide +kernel

private theorem no_seed_dvd {p a : ℕ} (hp : p ∈ seedOffOrdinary) (ha : 4 ∣ a) :
    ¬ p ∣ 2^a+1 := by
  obtain ⟨t, _, ht, hpow, hcheck⟩ := no_seed_certificate p hp
  obtain ⟨k, rfl⟩ := ha
  rw [pow_mul]
  change ¬ p ∣ 16^k+1
  exact fun hd => hcheck _ (mem_range.mpr (Nat.mod_lt _ ht))
    ((dvd_pow_succ_iff_remainder hpow).mp hd)

/-- In the five-simple branch containing 19, every divisor prime of the
binary seed is repeated and the binary exponent is divisible by four. -/
theorem repeated_seed_of_nineteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (hcard : (ordinary n).card = 5) (h19 : 19 ∈ ordinary n) :
    4 ∣ n.factorization 2 ∧
    ∀ p, p.Prime → p ∣ 2 ^ n.factorization 2+1 → 2 ≤ n.factorization p := by
  have ha4 := four_dvd_exponent hn ha (small_core_subset hn ha hcard.le) h19
  refine ⟨ha4, ?_⟩
  have hS : ordinary n ⊆ seedOffOrdinary := by
    rcases nineteen_support hn ha hcard h19 with heq | heq
    · rw [heq]
      decide
    · rw [heq]
      decide
  intro p hp hpseed
  have h2d := (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn.2.ne'⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ (2:ℕ)^n.factorization 2 := dvd_pow_self _ (by omega)
    omega
  have hblock := prod_dvd_prod_of_subset ({2}:Finset ℕ) n.primeFactors
    (fun q => 1+q^n.factorization q) (singleton_subset_iff.mpr h2)
  rw [prod_singleton, prod_eq_two_mul hn, Nat.add_comm] at hblock
  have hpdvd : p ∣ n := (hp.dvd_mul.mp (hpseed.trans hblock)).resolve_left
    (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have hep := hp.factorization_pos_of_dvd hn.2.ne' hpdvd
  by_contra! h
  have hmem : p ∈ ordinary n := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hn.2.ne'⟩, hp2, by omega⟩
  exact no_seed_dvd (hS hmem) ha4 hpseed

#print axioms repeated_seed_of_nineteen

private def exponentWithoutElevenSquare (p : ℕ) : ℕ :=
  if p = 11 then 4 else minimumExponent p

private theorem eleven_square_certificate :
    (1+1/4096)*(4/3)*(6/5)*(8/7)*(20/19)*(32/31)*
      ((∏ p ∈ restrictedPrimes, restrictedAbundance exponentWithoutElevenSquare p)*
        (1000/999)) < (2:ℚ) := by
  decide +kernel

/-- In the five-simple branch containing 19, the exponent of 11 is exactly two. -/
theorem eleven_square_of_nineteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (hcard : (ordinary n).card = 5) (h19 : 19 ∈ ordinary n) :
    n.factorization 11 = 2 := by
  have hcore := small_core_subset hn ha hcard.le
  have ha4 := four_dvd_exponent hn ha hcore h19
  have ha12 : 12 ≤ n.factorization 2 := by omega
  by_contra! he
  have hrep := restricted_cap _ exponentWithoutElevenSquare (fun p hp => by
    obtain ⟨hpr, hmin, hne, htwo, hc⟩ := repeated_coprime_fifteen hn hcore h19 p hp
    refine ⟨hpr, hmin, hne, htwo, ?_⟩
    by_cases h : p = 11
    · subst p
      have hthree : n.factorization 11 ≠ 3 := by
        intro hh
        rw [hh] at hc
        exact (by decide : ¬ (1+11^3 : ℕ).Coprime 15) hc
      simp [exponentWithoutElevenSquare]
      omega
    · simpa only [exponentWithoutElevenSquare, if_neg h] using minimumExponent_le htwo hc)
  have hab2 : abundance n 2 ≤ 1+1/4096 :=
    (abundance_le (by decide : 0 < 2) ha12).trans (by norm_num)
  let ordinaryBound : ℚ := (4/3)*(6/5)*(8/7)*(20/19)*(32/31)
  have hord : (∏ p ∈ ordinary n, simpleAbundance p) ≤ ordinaryBound := by
    rcases nineteen_support hn ha hcard h19 with h | h
    · rw [h]
      decide +kernel
    · rw [h]
      decide +kernel
  have hnord : 0 ≤ ∏ p ∈ ordinary n, simpleAbundance p := prod_nonneg fun p _ => by
    unfold simpleAbundance
    positivity
  have hnrep : 0 ≤ ∏ p ∈ n.primeFactors \ insert 2 (ordinary n), abundance n p :=
    prod_nonneg fun p _ => (abundance_one_le n p).trans' zero_le_one
  have hsplit := abundance_split hn ha
  have hcap := mul_le_mul (mul_le_mul hab2 hord hnord (by norm_num)) hrep hnrep
    (by norm_num [ordinaryBound] : 0 ≤ (1+1/4096)*ordinaryBound)
  rw [hsplit] at hcap
  exact eleven_square_certificate.not_ge (by
    unfold ordinaryBound at hcap
    simpa only [mul_assoc] using hcap)

#print axioms eleven_square_of_nineteen

private theorem thirty_one_impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (he : n.factorization 11 = 2) (hS : ordinary n = {3,5,7,19,31}) : False := by
  let J : Finset ℕ := {3,5,7,19,31}
  have hJ : J = ordinary n := hS.symm
  have h11 : 11 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
  have hsub : insert 11 J ⊆ n.primeFactors :=
    insert_subset h11 (fun p hp => (ordinary_mem (hJ ▸ hp : p ∈ ordinary n)).1)
  have hprod := prod_le_prod_of_subset_of_one_le hsub
    (fun p _ => (abundance_one_le n p).trans' zero_le_one)
    (fun p _ _ => abundance_one_le n p)
  have hJprod : (∏ p ∈ J, abundance n p) = ∏ p ∈ J, simpleAbundance p := by
    exact prod_congr rfl (fun p hp => by
      simp [abundance, simpleAbundance, (ordinary_mem (hJ ▸ hp : p ∈ ordinary n)).2.2])
  have hlarge : 2 < abundance n 11 * (∏ p ∈ J, simpleAbundance p) := by
    unfold abundance
    rw [he]
    decide +kernel
  rw [abundance_product hn, prod_insert (by decide : 11 ∉ J), hJprod] at hprod
  exact hlarge.not_ge hprod

/-- The five simple odd prime factors, for binary exponent at least ten,
consist of 3, 5, 7, 13 and a prime at least 67, or exactly 3, 5, 7, 19 and 37. -/
theorem ordinary_eq_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (hcard : (ordinary n).card = 5) :
    (∃ q ≥ 67, ordinary n = {3,5,7,13,q}) ∨ ordinary n = {3,5,7,19,37} := by
  rcases ordinary_eq_five_aux hn ha hcard with h | h | h
  · exact Or.inl h
  · have h19 : 19 ∈ ordinary n := h.symm ▸ (by decide : 19 ∈ ({3,5,7,19,31}:Finset ℕ))
    exact (thirty_one_impossible hn (eleven_square_of_nineteen hn ha hcard h19) h).elim
  · exact Or.inr h

#print axioms ordinary_eq_five

end Erdos1052Five
