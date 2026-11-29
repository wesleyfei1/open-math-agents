import FourExclusion

/-! The small even binary exponents in the four-simple-prime configuration. -/
namespace Erdos1052Four

open Finset
open OMA.R_Erdos1052_erdos_1052_R1

/-- The four simple blocks spend seven units of the budget a+1. Each
remaining odd prime spends at least one. -/
theorem card_repeated_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) (hs : ordinary n = head) :
    (repeated n).card ≤ n.factorization 2 - 6 := by
  have hprod : (∏ p ∈ repeated n, block n p) *
      (∏ p ∈ insert 2 head, block n p) = 2*n :=
    (prod_sdiff (binary_head_subset hn.2.ne' ha hs)).trans (prod_eq_two_mul hn)
  have hsimple : (∏ p ∈ head, block n p) = 2688 := by
    have e3 := (head_mem hs (by decide : 3 ∈ head)).2
    have e5 := (head_mem hs (by decide : 5 ∈ head)).2
    have e7 := (head_mem hs (by decide : 7 ∈ head)).2
    have e13 := (head_mem hs (by decide : 13 ∈ head)).2
    norm_num [head, block, e3, e5, e7, e13]
  have hr : (2:ℕ) ^ (repeated n).card ∣ ∏ p ∈ repeated n, block n p := by
    rw [← Finset.prod_const]
    apply prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨_, hpr, hmin, _, _, _, _⟩ := repeated_mem hn hs hp
    exact even_iff_two_dvd.mp ((hpr.odd_of_ne_two (by omega)).pow).one_add
  have hh : (2:ℕ)^7 ∣ ∏ p ∈ insert 2 head, block n p := by
    rw [prod_insert (by decide : 2 ∉ head), hsimple]
    exact dvd_mul_of_dvd_right (by decide : (2:ℕ)^7 ∣ 2688) _
  have hd : (2:ℕ)^((repeated n).card + 7) ∣ 2*n := by
    rw [pow_add, ← hprod]
    exact Nat.mul_dvd_mul hr hh
  have h := Nat.prime_two.pow_dvd_iff_le_factorization
    (Nat.mul_ne_zero (by decide : (2:ℕ) ≠ 0) hn.2.ne') |>.mp hd
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply, Nat.prime_two.factorization_self] at h
  omega

theorem ordinary_ne_head_of_ten {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 = 10) : ordinary n ≠ head := by
  intro hs
  have h2 : 2 ∈ n.primeFactors := binary_head_subset hn.2.ne' (by omega) hs (mem_insert_self ..)
  have hd : 5^2 ∣ block n 2 := by norm_num [block, ha]
  have h := hd.trans (dvd_prod_of_mem (block n) h2)
  change 5^2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) at h
  rw [prod_eq_two_mul hn] at h
  have hp : Nat.Prime 5 := by decide
  have hval := hp.pow_dvd_iff_le_factorization
    (Nat.mul_ne_zero (by decide : (2:ℕ) ≠ 0) hn.2.ne') |>.mp h
  have he := (head_mem hs (by decide : 5 ∈ head)).2
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5 ∣ 2), zero_add, he] at hval
  omega

private def minimum14 (p : ℕ) : ℕ :=
  if (p^2+1).Coprime 105 then 2 else if (p^3+1).Coprime 105 then 3 else 4

private theorem minimum14_le {p e : ℕ} (he : 2 ≤ e)
    (hc : (p^e+1).Coprime 105) : minimum14 p ≤ e := by
  unfold minimum14
  split
  · exact he
  · rename_i h2
    have hn2 : e ≠ 2 := fun eq => h2 (eq ▸ hc)
    split
    · omega
    · rename_i h3
      have hn3 : e ≠ 3 := fun eq => h3 (eq ▸ hc)
      omega

private def best14 : Finset ℕ := {11, 19, 29, 31, 41, 59, 61, 71}
private def bound14 (p : ℕ) : ℚ := 1 + 1/(p:ℚ)^minimum14 p
private def last14 : ℚ := 1 + 1/(71:ℚ)^2

private theorem best14_lower : ∀ p ∈ best14, last14 ≤ bound14 p := by
  decide +kernel

private theorem outside_best14 :
    ∀ p ∈ (Finset.Icc 11 71).filter (fun p => p.Prime ∧ p ≠ 13),
      p ∉ best14 → bound14 p ≤ last14 := by
  decide +kernel

private theorem best14_insufficient :
    (∏ p ∈ best14, bound14 p) < (65/64) / (1 + 1/(2:ℚ)^14) := by
  decide +kernel

theorem ordinary_ne_head_of_fourteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 = 14) : ordinary n ≠ head := by
  intro hs
  let R := repeated n
  let P := R.filter (· ∈ best14)
  let Q := R.filter (· ∉ best14)
  let w := fun p => if p ∈ best14 then bound14 p else last14
  have hR : R.card ≤ 8 := by simpa [R, ha] using card_repeated_le hn (by omega) hs
  have h5 := head_mem hs (by decide : 5 ∈ head)
  have h2 := binary_head_subset hn.2.ne' (by omega) hs (mem_insert_self (a := 2) (s := head))
  have h5d : 5 ∣ block n 2 := by norm_num [block, ha]
  have hcmp : ∀ p ∈ R, abundance n p ≤ w p := by
    intro p hp
    obtain ⟨hm, hpr, hmin, h13, he, hn3, hn7⟩ := repeated_mem hn hs hp
    have hn5 : ¬5 ∣ block n p := by
      intro hd
      have eq := single_donor hn (by decide : Nat.Prime 5) (by decide) h5.2 h2 hm h5d hd
      omega
    have c3 := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hn3
    have c5 := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hn5
    have c7 := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hn7
    have hc := Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨c3, c5⟩, c7⟩
    have h := abundance_le hpr.pos (minimum14_le he (by
      simpa only [block, Nat.add_comm] using hc.symm))
    by_cases hbest : p ∈ best14
    · simpa only [w, if_pos hbest, bound14] using h
    · simp only [w, if_neg hbest]
      by_cases hsmall : p ≤ 71
      · exact h.trans (outside_best14 p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hmin, hsmall⟩, hpr, h13⟩) hbest)
      · have hcast : (71:ℚ) ≤ p := by exact_mod_cast (by omega : 71 ≤ p)
        have hpow : (71:ℚ)^2 ≤ (p:ℚ)^2 := by
          nlinarith only [hcast, mul_nonneg (sub_nonneg.mpr hcast) (show 0 ≤ (p:ℚ)+71 by positivity)]
        exact (abundance_le hpr.pos he).trans (add_le_add_right
          (one_div_le_one_div_of_le (by norm_num) hpow) _)
  have hsplit : (∏ p ∈ R, w p) = (∏ p ∈ P, bound14 p) * last14 ^ Q.card := by
    rw [← prod_filter_mul_prod_filter_not R (· ∈ best14) w]
    have eP : (∏ p ∈ P, w p) = ∏ p ∈ P, bound14 p :=
      prod_congr rfl fun p hp => if_pos (mem_filter.mp hp).2
    have eQ : (∏ p ∈ Q, w p) = last14 ^ Q.card := by
      rw [← prod_const]
      exact prod_congr rfl fun p hp => if_neg (mem_filter.mp hp).2
    exact congrArg₂ (· * ·) eP eQ
  have hP : P ⊆ best14 := fun p hp => (mem_filter.mp hp).2
  have hcard : Q.card ≤ (best14 \ P).card := by
    rw [card_sdiff_of_subset hP, show best14.card = 8 from by decide]
    have h : P.card + Q.card = R.card := card_filter_add_card_filter_not (s := R) (· ∈ best14)
    omega
  have hlast : 1 ≤ last14 := by norm_num [last14]
  have hprod : last14 ^ Q.card ≤ ∏ p ∈ best14 \ P, bound14 p := by
    calc
      _ ≤ last14 ^ (best14 \ P).card := pow_le_pow_right₀ hlast hcard
      _ = ∏ _p ∈ best14 \ P, last14 := by simp
      _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one.trans hlast)
        (fun p hp => best14_lower p (mem_sdiff.mp hp).1)
  have hcap : (∏ p ∈ R, abundance n p) ≤ ∏ p ∈ best14, bound14 p := by
    calc
      _ ≤ ∏ p ∈ R, w p := prod_le_prod (fun p _ => (abundance_pos n p).le) hcmp
      _ = _ := hsplit
      _ ≤ (∏ p ∈ P, bound14 p) * (∏ p ∈ best14 \ P, bound14 p) :=
        mul_le_mul_of_nonneg_left hprod
          (prod_nonneg fun p hp => zero_le_one.trans (hlast.trans (best14_lower p (hP hp))))
      _ = _ := by rw [mul_comm, prod_sdiff hP]
  have hfull := repeated_abundance_product hn (by omega) hs
  rw [ha] at hfull
  exact best14_insufficient.not_ge (hfull.symm.le.trans hcap)

/-- The checked small cases of the branch a ≡ 2 (mod 4). -/
theorem ordinary_ne_head_of_small_two_mod_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (hb : n.factorization 2 < 22)
    (hmod : n.factorization 2 % 4 = 2) : ordinary n ≠ head := by
  have hcases : n.factorization 2 = 10 ∨ n.factorization 2 = 14 ∨ n.factorization 2 = 18 := by omega
  rcases hcases with h | h | h
  · exact ordinary_ne_head_of_ten hn h
  · exact ordinary_ne_head_of_fourteen hn h
  · exact ordinary_ne_four_of_mod12 hn (by omega) (by omega)

/-- Once the large 2-mod-4 branch is excluded, every four-simple-prime
configuration at a ≥ 10 has this common support and these multiplicities. -/
theorem four_case_constraints
    (large_exclusion : ∀ {m : ℕ}, Erdos1052.IsUnitaryPerfect m →
      22 ≤ m.factorization 2 → m.factorization 2 % 4 = 2 → ordinary m ≠ head)
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 10 ≤ n.factorization 2)
    (hcard : (ordinary n).card ≤ 4) :
    ordinary n = head ∧ 4 ∣ n.factorization 2 ∧
      n.factorization 11 = 2 ∧ 2 ≤ n.factorization 61 := by
  have hs : ordinary n = head := ordinary_eq_four hn ha hcard
  have h4 : 4 ∣ n.factorization 2 := by
    obtain ⟨k, hk⟩ := even_binary_exp_of_four hn hs
    by_contra h
    have hmod : n.factorization 2 % 4 = 2 := by omega
    by_cases h22 : 22 ≤ n.factorization 2
    · exact large_exclusion hn h22 hmod hs
    · exact ordinary_ne_head_of_small_two_mod_four hn ha (by omega) hmod hs
  have h11 := eleven_exp_two hn ha hs
  have h61 := sixty_one_mem_of_eleven hn h11
  have hrep61 : 61 ∈ repeated n := mem_sdiff.mpr ⟨h61, by decide⟩
  exact ⟨hs, h4, h11, (repeated_mem hn hs hrep61).2.2.2.2.1⟩

#print axioms ordinary_ne_head_of_small_two_mod_four
#print axioms four_case_constraints

end Erdos1052Four
