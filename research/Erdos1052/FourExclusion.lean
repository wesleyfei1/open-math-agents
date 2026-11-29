import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! An exclusion for the four-simple-prime configuration in a residue class of
the binary exponent. The product formula is from the root R1 by @adammcarter. -/
namespace Erdos1052Four

open Finset
open OMA.R_Erdos1052_erdos_1052_R1

/-- Odd prime factors occurring to exponent one. -/
def ordinary (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)

def head : Finset ℕ := {3, 5, 7, 13}

def block (n p : ℕ) : ℕ := 1 + p ^ n.factorization p

def loss (n p : ℕ) : ℚ := 1 / (block n p : ℚ)

private theorem block_pos (n p : ℕ) : 0 < block n p := by unfold block; positivity

private theorem loss_nonneg (n p : ℕ) : 0 ≤ loss n p := by
  have h : (0 : ℚ) < block n p := by exact_mod_cast block_pos n p
  exact one_div_nonneg.mpr h.le

private theorem loss_le_one (n p : ℕ) : loss n p ≤ 1 := by
  have h : (0 : ℚ) < block n p := by exact_mod_cast block_pos n p
  exact (div_le_one h).mpr (by exact_mod_cast block_pos n p)

private theorem reciprocal_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 - loss n p)) = 1 / 2 := by
  have hrat p : 1 - loss n p = ((p ^ n.factorization p : ℕ) : ℚ) / (block n p : ℚ) := by
    unfold loss block
    push_cast
    field_simp
    ring
  simp_rw [hrat]
  have denominator : (∏ p ∈ n.primeFactors, (block n p : ℚ)) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_two_mul hn
  rw [prod_div_distrib, denominator, ← Nat.cast_prod, prod_primeFactors_pow_self hn.2.ne']
  have hpos : (0 : ℚ) < n := by exact_mod_cast hn.2
  field_simp

theorem product_deficit (S : Finset ℕ) (f : ℕ → ℚ)
    (h0 : ∀ p, 0 ≤ f p) (h1 : ∀ p, f p ≤ 1) :
    1 - ∑ p ∈ S, f p ≤ ∏ p ∈ S, (1 - f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    rw [prod_insert hq, sum_insert hq]
    have hsum := sum_nonneg (s := S) (fun p _ => h0 p)
    have hmul := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h1 q))
    nlinarith only [hmul, mul_nonneg (h0 q) hsum]

/-- An odd prime of multiplicity one can receive a contribution from at most one
of the factors in the unitary divisor sum. -/
theorem single_donor {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) (he : n.factorization p = 1)
    (hq : q ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hdq : p ∣ 1 + q ^ n.factorization q)
    (hdr : p ∣ 1 + r ^ n.factorization r) : q = r := by
  by_contra hne
  have hsub : ({q, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have h := prod_dvd_prod_of_subset _ _ (block n) hsub
  have hblocks : block n q * block n r ∣ 2*n := by
    simpa [prod_eq_two_mul hn, block, hne] using h
  have hsq : p^2 ∣ 2*n := by simpa [pow_two] using (Nat.mul_dvd_mul hdq hdr).trans hblocks
  have hval := (Nat.Prime.pow_dvd_iff_le_factorization hp (Nat.mul_ne_zero (by decide : (2:ℕ) ≠ 0) hn.2.ne')).mp hsq
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hp2, zero_add, he] at hval
  omega

/-- The odd prime factors outside the four specified simple ones. -/
def repeated (n : ℕ) : Finset ℕ := n.primeFactors \ insert 2 head

theorem head_mem {n p : ℕ} (hs : ordinary n = head) (hp : p ∈ head) :
    p ∈ n.primeFactors ∧ n.factorization p = 1 := by
  obtain ⟨hpf, _, he⟩ := mem_filter.mp (hs.symm ▸ hp : p ∈ ordinary n)
  exact ⟨hpf, he⟩

private theorem two_mem_of_exp_pos {n : ℕ} (hn : n ≠ 0) (ha : 0 < n.factorization 2) :
    2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization hn).mpr ha, hn⟩

theorem binary_head_subset {n : ℕ} (hn : n ≠ 0) (ha : 0 < n.factorization 2)
    (hs : ordinary n = head) : insert 2 head ⊆ n.primeFactors := by
  intro p hp
  rcases mem_insert.mp hp with rfl | hu
  · exact two_mem_of_exp_pos hn ha
  · exact (head_mem hs hu).1

theorem outside_ordinary_mem {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : head ⊆ ordinary n)
    (hp : p ∈ n.primeFactors \ insert 2 (ordinary n)) :
    p ∈ n.primeFactors ∧ p.Prime ∧ 11 ≤ p ∧ p ≠ 13 ∧ 2 ≤ n.factorization p ∧
      ¬3 ∣ block n p ∧ ¬7 ∣ block n p := by
  obtain ⟨hpf, hout⟩ := mem_sdiff.mp hp
  have hp2 : p ≠ 2 := fun eq => hout (mem_insert.mpr (Or.inl eq))
  have hpS : p ∉ ordinary n := fun hm => hout (mem_insert_of_mem hm)
  have hpH : p ∉ head := fun hm => hpS (hs hm)
  have in_head : ∀ p ∈ head, p ∈ n.primeFactors ∧ n.factorization p = 1 := by
    intro p hp
    obtain ⟨hpf, _, he⟩ := mem_filter.mp (hs hp)
    exact ⟨hpf, he⟩
  have hp13 : p ≠ 13 := fun eq => hpH (eq ▸ (by decide : 13 ∈ head))
  have hpr := Nat.prime_of_mem_primeFactors hpf
  have hp11 : 11 ≤ p := by
    by_contra! h
    interval_cases p <;> norm_num [head] at *
  have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpf)
  have he : 2 ≤ n.factorization p := by
    by_contra! hn2
    have h1 : n.factorization p = 1 := by omega
    exact hpS (mem_filter.mpr ⟨hpf, hp2, h1⟩)
  obtain ⟨hq5, e5⟩ := in_head 5 (by decide)
  obtain ⟨hq13, e13⟩ := in_head 13 (by decide)
  have h3 : ¬3 ∣ block n p := by
    intro hd
    have eq := single_donor hn (by decide : Nat.Prime 3) (by decide)
      (in_head 3 (by decide)).2 hq5 hpf (by norm_num [e5]) hd
    omega
  have h7 : ¬7 ∣ block n p := by
    intro hd
    have eq := single_donor hn (by decide : Nat.Prime 7) (by decide)
      (in_head 7 (by decide)).2 hq13 hpf (by norm_num [e13]) hd
    exact hp13 eq.symm
  exact ⟨hpf, hpr, hp11, hp13, he, h3, h7⟩

theorem repeated_mem {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ordinary n = head)
    (hp : p ∈ repeated n) :
    p ∈ n.primeFactors ∧ p.Prime ∧ 11 ≤ p ∧ p ≠ 13 ∧ 2 ≤ n.factorization p ∧
      ¬3 ∣ block n p ∧ ¬7 ∣ block n p :=
  outside_ordinary_mem hn (by rw [hs]) (by simpa only [hs, repeated] using hp)

/-- The factor 5+1 supplies all of 3, so the binary block cannot supply 3. -/
theorem even_binary_exp_of_ordinary_three_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : 3 ∈ ordinary n) (hfive : 5 ∈ ordinary n) : Even (n.factorization 2) := by
  by_contra he
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
  have hsource : 3 ∣ block n 2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    unfold block
    rw [hk, pow_add, pow_mul]
    have period : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
    calc
      _ ≡ 1+1^k*2^1 [MOD 3] := (period.pow k |>.mul_right _).add_left _
      _ ≡ 0 [MOD 3] := by simp
  have h2 := two_mem_of_exp_pos hn.2.ne' (by omega)
  obtain ⟨h5, _, e5⟩ := mem_filter.mp hfive
  have h3 := (mem_filter.mp hthree).2.2
  have eq := single_donor hn (by decide : Nat.Prime 3) (by decide) h3
    h2 h5 hsource (by norm_num [e5])
  omega

theorem even_binary_exp_of_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ordinary n = head) : Even (n.factorization 2) :=
  even_binary_exp_of_ordinary_three_five hn
    (hs.symm ▸ (by decide : 3 ∈ head)) (hs.symm ▸ (by decide : 5 ∈ head))

private theorem source65 {a : ℕ} (ha : a % 12 = 6) : 65 ∣ 1 + 2^a := by
  have e : a = 12 * (a / 12) + 6 := by omega
  have hpow : (2:ℕ)^12 ≡ 1 [MOD 65] := by decide
  apply Nat.modEq_zero_iff_dvd.mp
  calc
    1 + 2^a = 1 + ((2:ℕ)^12)^(a/12)*2^6 := by conv_lhs => rw [e, pow_add, pow_mul]
    _ ≡ 1 + 1^(a/12)*2^6 [MOD 65] := (hpow.pow _ |>.mul_right _).add_left _
    _ ≡ 0 [MOD 65] := by simp

-- For odd p = 2*j+1, the reciprocal of p²+1 is bounded by a telescoping difference.
theorem odd_square_tail (S : Finset ℕ) :
    ∀ k : ℕ, 0 < k → (∀ p ∈ S, ∃ j, p = 2*j+1 ∧ k ≤ j) →
      ∑ p ∈ S, (1:ℚ) / ((p:ℚ)^2+1) ≤ 1 / (4*(k:ℚ)) := by
  induction S using Finset.induction_on_min with
  | empty => intro k hk _; simp
  | insert p S hmin ih =>
    intro k hk hs
    obtain ⟨j, rfl, hkj⟩ := hs p (mem_insert_self ..)
    have hj : (0:ℚ) < j := by exact_mod_cast (lt_of_lt_of_le hk hkj)
    have h := ih (j+1) (by omega) (fun q hq => by
      obtain ⟨l, heq, _⟩ := hs q (mem_insert_of_mem hq)
      have hlt := hmin q hq
      exact ⟨l, heq, by omega⟩)
    have hnot : 2*j+1 ∉ S := fun hx => (Nat.lt_irrefl _) (hmin _ hx)
    rw [sum_insert hnot]
    calc
      _ ≤ 1 / (((2*j+1:ℕ):ℚ)^2+1) + 1 / (4*((j+1:ℕ):ℚ)) := add_le_add_right h _
      _ ≤ 1 / (4*(j:ℚ)) := by
        push_cast
        field_simp
        nlinarith
      _ ≤ _ := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (Nat.mul_le_mul_left 4 hkj)

private def minimumExponent (p : ℕ) : ℕ :=
  if (p^2+1).Coprime 1365 then 2 else if (p^3+1).Coprime 1365 then 3 else 4

private def smallPrimes : Finset ℕ := (Finset.Icc 11 499).filter (fun p => p.Prime ∧ p ≠ 13)

private theorem small_deficit_bound :
    (∑ p ∈ smallPrimes, (1:ℚ) / ((p ^ minimumExponent p : ℕ) + (1:ℚ))) <
      1437/100000 := by
  decide +kernel


private theorem minimumExponent_le {p e : ℕ} (he : 2 ≤ e)
    (hc : (p^e+1).Coprime 1365) : minimumExponent p ≤ e := by
  unfold minimumExponent
  split
  · exact he
  · rename_i ha
    have hn : e ≠ 2 := fun eq => ha (eq ▸ hc)
    split
    · omega
    · rename_i hb
      have hm : e ≠ 3 := fun eq => hb (eq ▸ hc)
      omega

theorem loss_le_of_exponent_le {n p e : ℕ} (hp : 0 < p)
    (he : e ≤ n.factorization p) :
    loss n p ≤ (1:ℚ) / ((p^e : ℕ) + (1:ℚ)) := by
  unfold loss block
  push_cast
  have h : ((p:ℚ)^e) ≤ (p:ℚ)^n.factorization p := by
    exact_mod_cast Nat.pow_le_pow_right hp he
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private theorem repeated_deficit_of_minimum {n : ℕ} (R : Finset ℕ) (bound : ℕ → ℕ) (U : ℚ)
    (hR : ∀ p ∈ R, p.Prime ∧ 11 ≤ p ∧ p ≠ 13 ∧ 2 ≤ n.factorization p ∧
      bound p ≤ n.factorization p)
    (hU : (∑ p ∈ smallPrimes, (1:ℚ) / ((p ^ bound p : ℕ) + (1:ℚ))) < U) :
    (∑ p ∈ R, loss n p) < U + 1/1000 := by
  let P := R.filter (· ≤ 499)
  let Q := R.filter (499 < ·)
  have hsmall : (∑ p ∈ P, loss n p) < U := by
    let f := fun p : ℕ => (1:ℚ) / ((p ^ bound p : ℕ) + (1:ℚ))
    have hsub : P ⊆ smallPrimes := by
      intro p hp
      obtain ⟨hm, hb⟩ := mem_filter.mp hp
      obtain ⟨hpr, hlo, hne, _, _⟩ := hR p hm
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, hb⟩, hpr, hne⟩
    calc
      _ ≤ ∑ p ∈ P, f p := sum_le_sum (fun p hp => by
        obtain ⟨hm, _⟩ := mem_filter.mp hp
        obtain ⟨hpr, _, _, _, hb⟩ := hR p hm
        exact loss_le_of_exponent_le hpr.pos hb)
      _ ≤ ∑ p ∈ smallPrimes, f p :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by dsimp [f]; positivity)
      _ < _ := hU
  have hlarge : (∑ p ∈ Q, loss n p) ≤ 1/1000 := by
    calc
      _ ≤ ∑ p ∈ Q, (1:ℚ) / ((p:ℚ)^2+1) := sum_le_sum (fun p hp => by
        obtain ⟨hm, _⟩ := mem_filter.mp hp
        obtain ⟨hpr, _, _, he, _⟩ := hR p hm
        simpa using loss_le_of_exponent_le hpr.pos he)
      _ ≤ 1/(4*(250:ℚ)) := odd_square_tail Q 250 (by decide) (fun p hp => by
        obtain ⟨hm, hgt⟩ := mem_filter.mp hp
        have hpr := (hR p hm).1
        obtain ⟨j, hj⟩ := hpr.odd_of_ne_two (by omega)
        exact ⟨j, by omega, by omega⟩)
      _ = _ := by norm_num
  have hsplit : (∑ p ∈ P, loss n p) + (∑ p ∈ Q, loss n p) = ∑ p ∈ R, loss n p := by
    simp only [P, Q, ← not_le, sum_filter_add_sum_filter_not]
  linarith

private theorem repeated_deficit {n : ℕ} (R : Finset ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ 11 ≤ p ∧ p ≠ 13 ∧ 2 ≤ n.factorization p ∧
      (p ^ n.factorization p + 1).Coprime 1365) :
    (∑ p ∈ R, loss n p) < 1537/100000 := by
  have h := repeated_deficit_of_minimum R minimumExponent (1437/100000) (fun p hp => by
    obtain ⟨hpr, hmin, hne, he, hc⟩ := hR p hp
    exact ⟨hpr, hmin, hne, he, minimumExponent_le he hc⟩) small_deficit_bound
  linarith

private theorem excluded_of_source65 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 18 ≤ n.factorization 2) (h65 : 65 ∣ block n 2)
    (hs : ordinary n = head) : False := by
  have in_head : ∀ p ∈ head, p ∈ n.primeFactors ∧ n.factorization p = 1 := by
    intro p hp
    have h := (mem_filter.mp (hs.symm ▸ hp : p ∈ ordinary n))
    exact ⟨h.1, h.2.2⟩
  obtain ⟨h3, e3⟩ := in_head 3 (by decide)
  obtain ⟨h5, e5⟩ := in_head 5 (by decide)
  obtain ⟨h7, e7⟩ := in_head 7 (by decide)
  obtain ⟨h13, e13⟩ := in_head 13 (by decide)
  have hd2 : 2 ∣ n := Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne' |>.mpr (by omega)
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd2, hn.2.ne'⟩
  let H := insert 2 head
  let R := n.primeFactors \ H
  have hH : H ⊆ n.primeFactors := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hh
    · exact h2
    · exact (in_head p hh).1
  have hR : ∀ p ∈ R, p.Prime ∧ 11 ≤ p ∧ p ≠ 13 ∧ 2 ≤ n.factorization p ∧
      (p ^ n.factorization p + 1).Coprime 1365 := by
    intro p hp
    obtain ⟨hpf, hout⟩ := mem_sdiff.mp hp
    have hp2 : p ≠ 2 := fun eq => hout (mem_insert.mpr (Or.inl eq))
    have hpH : p ∉ head := fun hm => hout (mem_insert_of_mem hm)
    have hp13 : p ≠ 13 := fun eq => hpH (eq ▸ (by decide : 13 ∈ head))
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hp11 : 11 ≤ p := by
      by_contra! h
      interval_cases p <;> norm_num [head] at *
    have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpf)
    have he : 2 ≤ n.factorization p := by
      by_contra! hn2
      have h1 : n.factorization p = 1 := by omega
      exact hpH (hs ▸ mem_filter.mpr ⟨hpf, hp2, h1⟩)
    have exhausted (r q : ℕ) (hr : r.Prime) (hr2 : r ≠ 2)
        (er : n.factorization r = 1) (hq : q ∈ H) (hd : r ∣ block n q) :
        Nat.Coprime r (p^n.factorization p+1) := by
      apply hr.coprime_iff_not_dvd.mpr
      intro hd'
      have eq := single_donor hn hr hr2 er (hH hq) hpf hd (by simpa [Nat.add_comm] using hd')
      exact hout (eq ▸ hq)
    have c3 := exhausted 3 5 (by decide) (by decide) e3 (by decide) (by norm_num [block, e5])
    have c5 := exhausted 5 2 (by decide) (by decide) e5 (by decide) ((by decide : 5 ∣ 65).trans h65)
    have c7 := exhausted 7 13 (by decide) (by decide) e7 (by decide) (by norm_num [block, e13])
    have c13 := exhausted 13 2 (by decide) (by decide) e13 (by decide) ((by decide : 13 ∣ 65).trans h65)
    have hc := Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨c3, c5⟩, c7⟩, c13⟩
    exact ⟨hpr, hp11, hp13, he, hc.symm⟩
  have hdef := product_deficit R (loss n) (loss_nonneg n) (loss_le_one n)
  have hcap := repeated_deficit R hR
  have hlow : 1 - 1537/100000 < ∏ p ∈ R, (1 - loss n p) := by linarith
  have hpartition : (∏ p ∈ R, (1 - loss n p)) *
      (∏ p ∈ H, (1 - loss n p)) = 1 / 2 :=
    (prod_sdiff hH).trans (reciprocal_product hn)
  have hhead : (∏ p ∈ H, (1 - loss n p)) = (1 - loss n 2) * (65/128) := by
    rw [prod_insert (by decide : 2 ∉ head)]
    norm_num [head, loss, block, e3,e5,e7,e13]
  have h₂ : loss n 2 ≤ 1 / 262145 := by
    exact (loss_le_of_exponent_le (by decide : 0 < 2) ha).trans (by norm_num)
  have hHlo : (1 - 1/262145) * (65/128 : ℚ) ≤ ∏ p ∈ H, (1 - loss n p) := by
    rw [hhead]
    linarith
  have hm := mul_le_mul_of_nonneg_left hHlo (show 0 ≤ ∏ p ∈ R, (1 - loss n p) by linarith)
  have hm' := mul_lt_mul_of_pos_right hlow (by norm_num : 0 < (1 - 1/262145) * (65/128 : ℚ))
  rw [hpartition] at hm
  linarith

/-- In this residue class the configuration with exactly the four indicated
simple odd primes is impossible. -/
theorem ordinary_ne_four_of_mod12 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 18 ≤ n.factorization 2) (hmod : n.factorization 2 % 12 = 6) :
    ordinary n ≠ {3, 5, 7, 13} :=
  fun hs => excluded_of_source65 hn ha (source65 hmod) hs

#print axioms ordinary_ne_four_of_mod12


def abundance (n p : ℕ) : ℚ := 1 + 1 / (p:ℚ)^n.factorization p
def squareAbundance (p : ℕ) : ℚ := 1 + 1 / (p:ℚ)^2
def correction (p : ℕ) : ℚ := (p:ℚ)*((p:ℚ)+1) / ((p:ℚ)^2+1)

theorem abundance_pos (n p : ℕ) : 0 < abundance n p := by unfold abundance; positivity
private theorem squareAbundance_one_le (p : ℕ) : 1 ≤ squareAbundance p := by
  unfold squareAbundance
  have h : 0 ≤ (1:ℚ) / (p:ℚ)^2 := by positivity
  linarith

theorem abundance_inv_eq_loss {n p : ℕ} (hp : 0 < p) :
    (abundance n p)⁻¹ = 1 - loss n p := by
  have hpos : (0:ℚ) < p := by exact_mod_cast hp
  unfold abundance loss block
  push_cast
  field_simp
  ring

theorem abundance_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, abundance n p) = 2 := by
  have h := reciprocal_product hn
  rw [← prod_congr rfl (fun p hp => abundance_inv_eq_loss (Nat.prime_of_mem_primeFactors hp).pos),
    prod_inv_distrib] at h
  rw [← inv_inv (∏ p ∈ n.primeFactors, abundance n p), h]
  norm_num

private theorem head_abundance_product {n : ℕ} (hs : head ⊆ ordinary n) :
    (∏ p ∈ head, abundance n p) = 128/65 := by
  have e3 := (mem_filter.mp (hs (by decide : 3 ∈ head))).2.2
  have e5 := (mem_filter.mp (hs (by decide : 5 ∈ head))).2.2
  have e7 := (mem_filter.mp (hs (by decide : 7 ∈ head))).2.2
  have e13 := (mem_filter.mp (hs (by decide : 13 ∈ head))).2.2
  norm_num [head, abundance, e3, e5, e7, e13]

/-- After removing the binary component and the four simple odd factors, the
remaining abundance is determined by the binary exponent. -/
theorem repeated_abundance_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) (hs : ordinary n = head) :
    (∏ p ∈ repeated n, abundance n p) = (65/64) / (1 + 1/(2:ℚ)^n.factorization 2) := by
  have hsplit : (∏ p ∈ repeated n, abundance n p) *
      (∏ p ∈ insert 2 head, abundance n p) = 2 :=
    (prod_sdiff (binary_head_subset hn.2.ne' ha hs)).trans (abundance_product hn)
  have hsimple := head_abundance_product (n := n) (by rw [hs] : head ⊆ ordinary n)
  rw [prod_insert (by decide : 2 ∉ head), hsimple] at hsplit
  apply (eq_div_iff (abundance_pos n 2).ne').mpr
  change (∏ p ∈ repeated n, abundance n p) * abundance n 2 = 65/64
  linear_combination (65/128 : ℚ) * hsplit

theorem abundance_le {n p e : ℕ} (hp : 0 < p) (he : e ≤ n.factorization p) :
    abundance n p ≤ 1 + 1 / (p:ℚ)^e := by
  have hpq : (0:ℚ) < p := by exact_mod_cast hp
  have h : (p:ℚ)^e ≤ (p:ℚ)^n.factorization p := by
    exact_mod_cast Nat.pow_le_pow_right hp he
  exact add_le_add_right (one_div_le_one_div_of_le (by positivity) h) _

private theorem square_abundance_small :
    (∏ p ∈ (Finset.Icc 3 499).filter Nat.Prime, squareAbundance p) <
      (1217/1000)*(999/1000) := by
  decide +kernel

theorem square_abundance_cap (O : Finset ℕ)
    (hO : ∀ p ∈ O, p.Prime ∧ p ≠ 2) :
    (∏ p ∈ O, squareAbundance p) ≤ 1217/1000 := by
  let P := O.filter (· ≤ 499)
  let Q := O.filter (499 < ·)
  let f := fun p : ℕ => (1:ℚ) / ((p:ℚ)^2+1)
  have hsmall : (∏ p ∈ P, squareAbundance p) ≤ (1217/1000)*(999/1000) := by
    have hsub : P ⊆ (Finset.Icc 3 499).filter Nat.Prime := by
      intro p hp
      obtain ⟨hm, hmax⟩ := mem_filter.mp hp
      obtain ⟨hpr, hne⟩ := hO p hm
      have hmin := hpr.two_le
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hmax⟩, hpr⟩
    exact (prod_le_prod_of_subset_of_one_le hsub
      (fun p _ => (squareAbundance_one_le p).trans' zero_le_one)
      (fun p _ _ => squareAbundance_one_le p)).trans
      square_abundance_small.le
  have hsum : (∑ p ∈ Q, f p) ≤ 1/1000 := by
    calc
      _ ≤ 1/(4*(250:ℚ)) := odd_square_tail Q 250 (by decide) (fun p hp => by
        obtain ⟨hm, hgt⟩ := mem_filter.mp hp
        obtain ⟨hpr, hne⟩ := hO p hm
        obtain ⟨j, hj⟩ := hpr.odd_of_ne_two hne
        exact ⟨j, by omega, by omega⟩)
      _ = _ := by norm_num
  have hdef := product_deficit Q f (fun p => by dsimp [f]; positivity) (fun p => by
    dsimp [f]
    exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (p:ℚ)]))
  have hrec p (hp : p ∈ Q) : (squareAbundance p)⁻¹ = 1 - f p := by
    have hpos : (0:ℚ) < p := by exact_mod_cast (hO p (mem_filter.mp hp).1).1.pos
    dsimp [squareAbundance, f]
    field_simp
    ring
  rw [← prod_congr rfl hrec, prod_inv_distrib] at hdef
  have hinv : 999/1000 ≤ (∏ p ∈ Q, squareAbundance p)⁻¹ := by linarith
  have hlarge : (∏ p ∈ Q, squareAbundance p) ≤ 1000/999 := by
    have hpos : 0 < ∏ p ∈ Q, squareAbundance p :=
      prod_pos (fun p _ => lt_of_lt_of_le zero_lt_one (squareAbundance_one_le p))
    have := (le_div_iff₀ hpos).mp (show (999/1000:ℚ) ≤ 1 / ∏ p ∈ Q, squareAbundance p by
      simpa only [one_div] using hinv)
    linarith
  have hsplit : (∏ p ∈ P, squareAbundance p) * (∏ p ∈ Q, squareAbundance p) =
      ∏ p ∈ O, squareAbundance p := by
    simp only [P, Q, ← not_le, prod_filter_mul_prod_filter_not]
  rw [← hsplit]
  calc
    _ ≤ ((1217/1000)*(999/1000)) * (1000/999) := mul_le_mul hsmall hlarge
      (prod_nonneg (fun p _ => (squareAbundance_one_le p).trans' zero_le_one)) (by norm_num)
    _ = _ := by norm_num

theorem correction_pos {p : ℕ} (hp : 0 < p) : 0 < correction p := by
  have h : (0:ℚ) < p := by exact_mod_cast hp
  unfold correction
  positivity

/-- A simple prime's abundance correction decreases above three. -/
theorem correction_antitone {p q : ℕ} (hq : 3 ≤ q) (hp : q ≤ p) :
    correction p ≤ correction q := by
  have h3 : (3:ℚ) ≤ q := by exact_mod_cast hq
  have hpq : (q:ℚ) ≤ p := by exact_mod_cast hp
  have hf : 0 ≤ ((q:ℚ)-1)*p-((q:ℚ)+1) := by
    nlinarith [mul_nonneg (show 0 ≤ (q:ℚ)-2 by linarith) (show 0 ≤ (p:ℚ)-1 by linarith)]
  have h := mul_nonneg (sub_nonneg.mpr hpq) hf
  unfold correction
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [h]

private theorem ordinary_multiplier {n p : ℕ} (hp : p ∈ ordinary n) :
    abundance n p = squareAbundance p * correction p := by
  obtain ⟨hpf, _, he⟩ := mem_filter.mp hp
  have hpq : (0:ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpf).pos
  unfold abundance squareAbundance correction
  rw [he, pow_one]
  field_simp

private def lowCandidates : Finset ℕ := {3, 5, 7, 11, 13}
private def rejectedHead : Finset ℕ := {3, 5, 7, 11}

-- Each subset determines the small simple primes. Any remaining slots are
-- bounded by the correction for 17, the next odd prime above 13.
private theorem other_head_cap :
    ∀ P ∈ lowCandidates.powerset, P.card ≤ 4 → P ≠ rejectedHead → P ≠ head →
      (1+1/1024)*(1217/1000) * (∏ p ∈ P, correction p) * correction 17 ^ (4-P.card) < 2 := by
  decide +kernel

theorem ordinary_abundance_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) :
    2 ≤ (1+1/1024)*(1217/1000) * ∏ p ∈ ordinary n, correction p := by
  let O := n.primeFactors.erase 2
  let S := ordinary n
  have hd2 : 2 ∣ n := Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne' |>.mpr (by omega)
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd2, hn.2.ne'⟩
  have hO : ∀ p ∈ O, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2, (mem_erase.mp hp).1⟩
  have hsub : S ⊆ O := fun p hp => mem_erase.mpr ⟨(mem_filter.mp hp).2.1, (mem_filter.mp hp).1⟩
  have hpartition : abundance n 2 * (∏ p ∈ O, abundance n p) = 2 := by
    rw [mul_comm, prod_erase_mul _ _ h2, abundance_product hn]
  have hab2 : abundance n 2 ≤ 1+1/1024 :=
    (abundance_le (by decide : 0 < 2) ha).trans (by norm_num)
  have habO : (∏ p ∈ O, abundance n p) ≤ (1217/1000) * ∏ p ∈ S, correction p := by
    let w := fun p : ℕ => if p ∈ S then correction p else 1
    have hcmp : ∀ p ∈ O, abundance n p ≤ squareAbundance p * w p := by
      intro p hp
      obtain ⟨hne, hpf⟩ := mem_erase.mp hp
      have hpr := (hO p hp).1
      by_cases hs : p ∈ S
      · simpa only [w, if_pos hs] using (ordinary_multiplier hs).le
      · have hepos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpf)
        have he : 2 ≤ n.factorization p := by
          by_contra! h
          exact hs (mem_filter.mpr ⟨hpf, hne, by omega⟩)
        simpa only [w, if_neg hs, mul_one, squareAbundance] using abundance_le hpr.pos he
    have hw : (∏ p ∈ O, w p) = ∏ p ∈ S, correction p := by
      rw [← Finset.prod_filter]
      refine prod_congr ?_ (fun _ _ => rfl)
      exact subset_antisymm (fun p hp => (mem_filter.mp hp).2)
        (fun p hp => mem_filter.mpr ⟨hsub hp, hp⟩)
    calc
      _ ≤ ∏ p ∈ O, squareAbundance p * w p :=
        prod_le_prod (fun p _ => (abundance_pos n p).le) hcmp
      _ = (∏ p ∈ O, squareAbundance p) * ∏ p ∈ S, correction p := by rw [prod_mul_distrib, hw]
      _ ≤ _ := mul_le_mul_of_nonneg_right (square_abundance_cap O hO)
        (prod_nonneg (fun p hp => (correction_pos (hO p (hsub hp)).1.pos).le))
  calc
    2 = _ := hpartition.symm
    _ ≤ (1+1/1024) * ((1217/1000) * ∏ p ∈ S, correction p) :=
      mul_le_mul hab2 habO (prod_nonneg (fun p _ => (abundance_pos n p).le)) (by norm_num)
    _ = _ := by ring

/-- With at most four simple odd primes and binary exponent at least ten, the
support of the simple odd primes is precisely the four-prime head. -/
theorem ordinary_eq_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (hcard : (ordinary n).card ≤ 4) :
    ordinary n = {3, 5, 7, 13} := by
  let S := ordinary n
  let P := S.filter (· ≤ 13)
  let Q := S.filter (13 < ·)
  change S.card ≤ 4 at hcard
  have hsub : P ⊆ S := filter_subset _ _
  have hpr : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
  have hp : P ∈ lowCandidates.powerset := by
    apply mem_powerset.mpr
    intro p hp
    obtain ⟨hm, hmax⟩ := mem_filter.mp hp
    obtain ⟨hpr, hne⟩ := hpr p hm
    interval_cases p <;> norm_num [lowCandidates] at *
  have hP : P.card ≤ 4 := (card_le_card hsub).trans hcard
  have hexact (T : Finset ℕ) (hT : T.card = 4) (heq : P = T) : S = T := by
    have hc : S.card ≤ P.card := by simpa only [heq, hT] using hcard
    exact (eq_of_subset_of_card_le hsub hc).symm.trans heq
  by_cases hh : P = head
  · exact hexact head (by decide) hh
  · by_cases hj : P = rejectedHead
    · have hEq := hexact rejectedHead (by decide) hj
      have in_rejected (p : ℕ) (hp : p ∈ rejectedHead) :
          p ∈ n.primeFactors ∧ n.factorization p = 1 := by
        have h := mem_filter.mp (hEq.symm ▸ hp : p ∈ S)
        exact ⟨h.1, h.2.2⟩
      obtain ⟨_, e3⟩ := in_rejected 3 (by decide)
      obtain ⟨h5, e5⟩ := in_rejected 5 (by decide)
      obtain ⟨h11, e11⟩ := in_rejected 11 (by decide)
      have eq := single_donor hn (by decide : Nat.Prime 3) (by decide) e3 h5 h11
        (by norm_num [e5]) (by norm_num [e11])
      omega
    · have hnum := other_head_cap P hp hP hj hh
      have hsplit : (∏ p ∈ P, correction p) * (∏ p ∈ Q, correction p) =
          ∏ p ∈ S, correction p := by
        simp only [P, Q, ← not_le, prod_filter_mul_prod_filter_not]
      have hcard' : Q.card ≤ 4-P.card := by
        have h : P.card + Q.card = S.card := by
          simpa only [P, Q, not_le] using card_filter_add_card_filter_not (s := S) (p := fun p => p ≤ 13)
        omega
      have htail : (∏ p ∈ Q, correction p) ≤ correction 17 ^ (4-P.card) := by
        calc
          _ ≤ ∏ _ ∈ Q, correction 17 := prod_le_prod (fun p hp =>
            (correction_pos (hpr p (mem_filter.mp hp).1).1.pos).le) (fun p hp => by
              have hmax := (mem_filter.mp hp).2
              have hpr := (hpr p (mem_filter.mp hp).1).1
              apply correction_antitone (by decide : 3 ≤ 17)
              by_contra! h
              interval_cases p <;> norm_num at *)
          _ = correction 17 ^ Q.card := by simp
          _ ≤ _ := pow_le_pow_right₀ (by norm_num [correction]) hcard'
      have hab := ordinary_abundance_le hn ha
      change 2 ≤ (1+1/1024)*(1217/1000) * ∏ p ∈ S, correction p at hab
      rw [← hsplit, ← mul_assoc] at hab
      have hpos : 0 ≤ (1+1/1024)*(1217/1000) * ∏ p ∈ P, correction p := by
        apply mul_nonneg (by norm_num)
        exact prod_nonneg (fun p hp => (correction_pos (hpr p (hsub hp)).1.pos).le)
      exact (hnum.not_ge (hab.trans (mul_le_mul_of_nonneg_left htail hpos))).elim

/-- Any unitary perfect number with v₂(n) ≥ 18 and v₂(n) ≡ 6 (mod 12) has
at least five simple odd prime factors. -/
theorem five_le_ordinary_of_mod12 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 18 ≤ n.factorization 2) (hmod : n.factorization 2 % 12 = 6) :
    5 ≤ (ordinary n).card := by
  by_contra! h
  exact ordinary_ne_four_of_mod12 hn ha hmod (ordinary_eq_four hn (by omega) (by omega))

#print axioms ordinary_eq_four
#print axioms even_binary_exp_of_four
#print axioms five_le_ordinary_of_mod12


theorem repeated_loss_lower {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) (hs : ordinary n = head) :
    1 - (64/65)*(1+1/(2:ℚ)^n.factorization 2) ≤ ∑ p ∈ repeated n, loss n p := by
  have hdef := product_deficit (repeated n) (loss n) (loss_nonneg n) (loss_le_one n)
  have hrec : (∏ p ∈ repeated n, (1 - loss n p)) =
      (64/65)*(1+1/(2:ℚ)^n.factorization 2) := by
    calc
      _ = (∏ p ∈ repeated n, abundance n p)⁻¹ := by
        rw [← prod_inv_distrib]
        exact prod_congr rfl fun p hp => (abundance_inv_eq_loss (repeated_mem hn hs hp).2.1.pos).symm
      _ = _ := by rw [repeated_abundance_product hn ha hs, inv_div]; ring
  rw [hrec] at hdef
  linarith

private def minimumWithoutElevenSquare (p : ℕ) : ℕ :=
  if p = 11 then 4 else minimumExponent p

private theorem no_eleven_small_deficit :
    (∑ p ∈ smallPrimes, (1:ℚ) / ((p ^ minimumWithoutElevenSquare p : ℕ) + (1:ℚ))) <
      624/100000 := by
  decide +kernel

private theorem loss_le_of_component_lower {n p d e : ℕ} (hp : 0 < p)
    (hd : d ≤ p) (he : e ≤ n.factorization p) :
    loss n p ≤ (1:ℚ) / ((d^e : ℕ) + (1:ℚ)) := by
  have h : d^e ≤ p^n.factorization p :=
    (Nat.pow_le_pow_left hd e).trans (Nat.pow_le_pow_right hp he)
  unfold loss block
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  exact_mod_cast (by omega : d^e+1 ≤ 1+p^n.factorization p)

private theorem one_donor_loss_bound {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ht : t.Prime) (ht2 : t ≠ 2) (he : n.factorization t = 1)
    (S : Finset ℕ) (U : ℚ) (hU : 0 ≤ U)
    (hS : ∀ p ∈ S, p ∈ n.primeFactors ∧ t ∣ block n p ∧ loss n p ≤ U) :
    (∑ p ∈ S, loss n p) ≤ U := by
  have hcard : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hpf, hd, _⟩ := hS p hp
    obtain ⟨hqf, hg, _⟩ := hS q hq
    exact single_donor hn ht ht2 he hpf hqf hd hg
  calc
    _ ≤ ∑ _p ∈ S, U := sum_le_sum (fun p hp => (hS p hp).2.2)
    _ = (S.card : ℚ)*U := by simp
    _ ≤ 1*U := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hU
    _ = U := one_mul _

-- Through 30, no prime can supply 13 when squared.
private theorem no_thirteen_from_small_squares :
    ∀ p ∈ (Finset.Icc 11 30).filter (fun p => p.Prime ∧ p ≠ 13), ¬ 13 ∣ 1+p^2 := by
  decide +kernel

/-- If 11 is absent or nonsquare, the repeated odd components have uniformly
small reciprocal deficit, provided the 3 and 7 valuations are spent elsewhere
and 5 and 13 can occur as donors at most once apiece. -/
theorem loss_lt_without_eleven_square {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hfive : n.factorization 5 = 1) (hthirteen : n.factorization 13 = 1)
    {R : Finset ℕ}
    (hR : ∀ p ∈ R, p ∈ n.primeFactors ∧ p.Prime ∧ 11 ≤ p ∧ p ≠ 13 ∧
      2 ≤ n.factorization p ∧ ¬3 ∣ block n p ∧ ¬7 ∣ block n p)
    (h11 : n.factorization 11 ≠ 2) :
    (∑ p ∈ R, loss n p) < 1173/100000 := by
  let good := R.filter (fun p => (block n p).Coprime 1365)
  let bad := R.filter (fun p => ¬(block n p).Coprime 1365)
  let bad5 := bad.filter (fun p => 5 ∣ block n p)
  let bad13 := bad.filter (fun p => ¬5 ∣ block n p)
  have hmin p (hp : p ∈ R) : (if p = 11 then 3 else 2) ≤ n.factorization p := by
    have he := (hR p hp).2.2.2.2.1
    split
    · rename_i eq
      subst p
      omega
    · exact he
  have hgood : (∑ p ∈ good, loss n p) < 724/100000 := by
    have h := repeated_deficit_of_minimum good minimumWithoutElevenSquare (624/100000)
      (fun p hp => by
        obtain ⟨hm, hc⟩ := mem_filter.mp hp
        obtain ⟨_, hpr, hlo, hne, he, _, _⟩ := hR p hm
        have hbase := minimumExponent_le he (by simpa only [block, Nat.add_comm] using hc)
        refine ⟨hpr, hlo, hne, he, ?_⟩
        unfold minimumWithoutElevenSquare
        split
        · rename_i e
          subst p
          have h3 : 3 ≤ n.factorization 11 := by simpa using hmin 11 hm
          have hne : n.factorization 11 ≠ 3 := by
            intro eq
            exact (by decide : ¬(1 + (11:ℕ)^3).Coprime 1365) (by
              simpa only [block, eq] using hc)
          omega
        · exact hbase) no_eleven_small_deficit
    linarith
  have hbudget p (hp : p ∈ bad) : 5 ∣ block n p ∨ 13 ∣ block n p := by
    obtain ⟨hm, hnc⟩ := mem_filter.mp hp
    obtain ⟨_, _, _, _, _, hn3, hn7⟩ := hR p hm
    by_contra! hnot
    have c3 := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hn3
    have c5 := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hnot.1
    have c7 := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hn7
    have c13 := (by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr hnot.2
    have hc := Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨c3, c5⟩, c7⟩, c13⟩
    exact hnc hc.symm
  have hbad5 : (∑ p ∈ bad5, loss n p) ≤ 1/290 := by
    apply one_donor_loss_bound hn (by decide : Nat.Prime 5) (by decide) hfive _ _
      (by norm_num)
    intro p hp
    obtain ⟨hb, hd⟩ := mem_filter.mp hp
    have hm := (mem_filter.mp hb).1
    obtain ⟨hpf, hpr, hlo, hne, he, _, _⟩ := hR p hm
    refine ⟨hpf, hd, ?_⟩
    by_cases hp17 : 17 ≤ p
    · exact (loss_le_of_component_lower hpr.pos hp17 he).trans (by norm_num)
    · have eq : p = 11 := by interval_cases p <;> norm_num at *
      subst p
      have h3 : 3 ≤ n.factorization 11 := by simpa using hmin 11 hm
      exact (loss_le_of_exponent_le (by decide : 0 < 11) h3).trans (by norm_num)
  have hbad13 : (∑ p ∈ bad13, loss n p) ≤ 1/962 := by
    apply one_donor_loss_bound hn (by decide : Nat.Prime 13) (by decide) hthirteen _ _
      (by norm_num)
    intro p hp
    obtain ⟨hb, hn5⟩ := mem_filter.mp hp
    have hd := (hbudget p hb).resolve_left hn5
    have hm := (mem_filter.mp hb).1
    obtain ⟨hpf, hpr, hlo, hne, he, _, _⟩ := hR p hm
    refine ⟨hpf, hd, ?_⟩
    by_cases hp31 : 31 ≤ p
    · exact (loss_le_of_component_lower hpr.pos hp31 he).trans (by norm_num)
    · have h3 : 3 ≤ n.factorization p := by
        by_contra! h
        have h2 : n.factorization p = 2 := by omega
        exact no_thirteen_from_small_squares p (mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hlo, by omega⟩, hpr, hne⟩) (by simpa only [block, h2] using hd)
      exact (loss_le_of_component_lower hpr.pos hlo h3).trans (by norm_num)
  have hbad : (∑ p ∈ bad5, loss n p) + (∑ p ∈ bad13, loss n p) =
      ∑ p ∈ bad, loss n p := sum_filter_add_sum_filter_not bad _ _
  have hsplit : (∑ p ∈ good, loss n p) + (∑ p ∈ bad, loss n p) =
      ∑ p ∈ R, loss n p := sum_filter_add_sum_filter_not R _ _
  linarith

/-- The four-simple-prime configuration requires the exact component 11². -/
theorem eleven_exp_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (hs : ordinary n = head) :
    n.factorization 11 = 2 := by
  by_contra h11
  have h5 := (head_mem hs (by decide : 5 ∈ head)).2
  have h13 := (head_mem hs (by decide : 13 ∈ head)).2
  have hhigh := loss_lt_without_eleven_square hn h5 h13 (fun _ hp =>
    repeated_mem hn hs hp) h11
  have hlow := repeated_loss_lower hn (by omega) hs
  have h2 : 1+1/(2:ℚ)^n.factorization 2 ≤ 1+1/1024 :=
    (abundance_le (by decide : 0 < 2) ha).trans (by norm_num)
  linarith

/-- A fifth simple prime sufficiently far beyond the four fixed ones still
leaves enough reciprocal deficit to force the component 11². -/
theorem eleven_exp_two_with_large_fifth {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (hq : 366 ≤ q)
    (hs : ordinary n = insert q head) :
    n.factorization 11 = 2 := by
  by_contra h11
  let H := insert 2 (insert q head)
  let R := n.primeFactors \ H
  have hhead : head ⊆ ordinary n := by rw [hs]; exact subset_insert _ _
  have h5 := (mem_filter.mp (hhead (by decide : 5 ∈ head))).2.2
  have h13 := (mem_filter.mp (hhead (by decide : 13 ∈ head))).2.2
  have hq2 : q ≠ 2 := by omega
  have hqH : q ∉ head := by simp [head]; omega
  have hqe := (mem_filter.mp (hs.symm ▸ mem_insert_self q head : q ∈ ordinary n)).2.2
  have hR p (hp : p ∈ R) := outside_ordinary_mem hn hhead (p := p) (by simpa only [hs] using hp)
  have hH : H ⊆ n.primeFactors := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hh
    · exact two_mem_of_exp_pos hn.2.ne' (by omega)
    · exact (mem_filter.mp (hs.symm ▸ hh : p ∈ ordinary n)).1
  have hsplit : (∏ p ∈ R, abundance n p) * (∏ p ∈ H, abundance n p) = 2 :=
    (prod_sdiff hH).trans (abundance_product hn)
  have hHv : (∏ p ∈ H, abundance n p) = abundance n 2 * (abundance n q * (128/65)) := by
    have hh : 2 ∉ insert q head := by
      simp only [mem_insert, not_or]
      exact ⟨Ne.symm hq2, by decide⟩
    rw [prod_insert hh, prod_insert hqH, head_abundance_product hhead]
  rw [hHv] at hsplit
  have hrec : (∏ p ∈ R, (1 - loss n p)) =
      (64/65)*abundance n 2 * abundance n q := by
    rw [← prod_congr rfl (fun p hp => abundance_inv_eq_loss (hR p hp).2.1.pos),
      prod_inv_distrib, ← one_div]
    apply (div_eq_iff (prod_pos (fun p _ => abundance_pos n p)).ne').mpr
    linear_combination -(1/2:ℚ) * hsplit
  have hdef := product_deficit R (loss n) (loss_nonneg n) (loss_le_one n)
  rw [hrec] at hdef
  have hhi := loss_lt_without_eleven_square hn h5 h13 hR h11
  have h₂ : abundance n 2 ≤ 1+1/1024 :=
    (abundance_le (by decide : 0 < 2) ha).trans (by norm_num)
  have hq' : abundance n q ≤ 1+1/366 := by
    unfold abundance
    rw [hqe, pow_one]
    have hcast : (366:ℚ) ≤ q := by exact_mod_cast hq
    exact add_le_add_right (one_div_le_one_div_of_le (by norm_num) hcast) _
  have hcmp := mul_le_mul h₂ hq' (abundance_pos n q).le (by norm_num)
  nlinarith only [hdef, hhi, hcmp]

/-- A smaller fifth simple prime leaves too little abundance for 11². -/
theorem eleven_ne_two_with_small_fifth {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hql : 13 < q) (hqu : q ≤ 136) (hs : insert q head ⊆ ordinary n) :
    n.factorization 11 ≠ 2 := by
  intro h11
  have hp11 : Nat.Prime 11 := by decide
  have hd11 := (hp11.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega : 1 ≤ n.factorization 11)
  have hm11 := Nat.mem_primeFactors.mpr ⟨hp11, hd11, hn.2.ne'⟩
  have hhead : head ⊆ ordinary n := fun p hp => hs (mem_insert_of_mem hp)
  have hqE := (mem_filter.mp (hs (mem_insert_self q head))).2.2
  have hqH : q ∉ head := by simp [head]; omega
  have h11H : 11 ∉ insert q head := by
    simp only [mem_insert, not_or]
    exact ⟨by omega, by decide⟩
  have hsub : insert 11 (insert q head) ⊆ n.primeFactors := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hh
    · exact hm11
    · exact (mem_filter.mp (hs hh)).1
  have hmono p : 1 ≤ abundance n p := by
    unfold abundance
    exact le_add_of_nonneg_right (by positivity)
  have hp : (∏ p ∈ insert 11 (insert q head), abundance n p) ≤ 2 := by
    rw [← abundance_product hn]
    exact prod_le_prod_of_subset_of_one_le hsub
      (fun p _ => zero_le_one.trans (hmono p)) (fun p _ _ => hmono p)
  rw [prod_insert h11H, prod_insert hqH, head_abundance_product hhead] at hp
  have h11A : abundance n 11 = 1+1/121 := by norm_num [abundance, h11]
  have hqA : 1+1/136 ≤ abundance n q := by
    unfold abundance
    rw [hqE, pow_one]
    have hp : (0:ℚ) < q := by exact_mod_cast (by omega : 0 < q)
    have hle : (q:ℚ) ≤ 136 := by exact_mod_cast hqu
    exact add_le_add_right (one_div_le_one_div_of_le hp hle) _
  rw [h11A] at hp
  linarith only [hp, hqA]

/-- The block belonging to 11² forces 61 among the prime factors. -/
theorem sixty_one_mem_of_eleven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (he : n.factorization 11 = 2) : 61 ∈ n.primeFactors := by
  have hpr11 : Nat.Prime 11 := by decide
  have hd11 : 11 ∣ n := (hpr11.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)
  have hm11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr11, hd11, hn.2.ne'⟩
  have hblock : 61 ∣ block n 11 := by norm_num [block, he]
  have htotal := hblock.trans (dvd_prod_of_mem (block n) hm11)
  change 61 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) at htotal
  rw [prod_eq_two_mul hn] at htotal
  have hpr61 : Nat.Prime 61 := by decide
  have hd61 := (hpr61.dvd_mul.mp htotal).resolve_left (by decide)
  exact Nat.mem_primeFactors.mpr ⟨hpr61, hd61, hn.2.ne'⟩

#print axioms eleven_exp_two
#print axioms eleven_exp_two_with_large_fifth
#print axioms eleven_ne_two_with_small_fifth
#print axioms sixty_one_mem_of_eleven

end Erdos1052Four
