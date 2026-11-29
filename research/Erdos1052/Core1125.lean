import SmallCoreGap

/-! The repeated core 3²·5³ admits no completion. -/
namespace Erdos1052CoreSaturation
open Finset Erdos1052Four Erdos1052FixedCore
open Erdos1052Prefix (inverseFactor)

theorem prime_mem_of_positive_factorization {n p : ℕ} (hn : n ≠ 0)
    (hpr : p.Prime) (he : 0 < n.factorization p) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hpr,(hpr.dvd_iff_one_le_factorization hn).mpr he,hn⟩

theorem seed_not_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ¬ 2 ∣ block n 2 := by
  have ha := Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
    (Nat.dvd_of_mem_primeFactors (binary_mem hn))
  have hd : 2 ∣ (2:ℕ)^n.factorization 2 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    rw [hk,pow_succ]
    exact dvd_mul_left 2 _
  intro h
  have hf : 2 ∣ 1+(2:ℕ)^n.factorization 2 := h
  exact (by decide : ¬ (2:ℕ) ∣ 1) ((Nat.dvd_add_iff_left hd).mpr hf)

theorem no_core_1125 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (e3 : n.factorization 3 = 2) (e5 : n.factorization 5 = 3)
    (hOther : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → n.factorization p = 1) : False := by
  let C : Finset ℕ := {2,3,5,7}
  let S := ordinary n \ C
  have h2 := binary_mem hn
  have p3 : 3 ∈ n.primeFactors := prime_mem_of_positive_factorization hn.2.ne' (by decide) (by omega)
  have p5 : 5 ∈ n.primeFactors := prime_mem_of_positive_factorization hn.2.ne' (by decide) (by omega)
  have b3 : block n 3 = 10 := by norm_num [block,e3]
  have b5 : block n 5 = 126 := by norm_num [block,e5]
  have p7 : 7 ∈ n.primeFactors :=
    odd_prime_of_block hn p5 (by decide) (by decide) (by rw [b5]; decide)
  have e7 := hOther 7 p7 (by decide) (by decide) (by decide)
  have s7 : 7 ∈ ordinary n := mem_filter.mpr ⟨p7,by decide,e7⟩
  have hC : C ⊆ n.primeFactors := by
    intro p hp
    simp only [C,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hS : S ⊆ ordinary n := sdiff_subset
  have hSpf : S ⊆ n.primeFactors := fun p hp => (mem_filter.mp (hS hp)).1
  have hmemS (p : ℕ) (hp : p ∈ n.primeFactors) (hnot : p ∉ C) : p ∈ ordinary n := by
    have hne (q : ℕ) (hq : q ∈ C) : p ≠ q := fun e => hnot (e.symm ▸ hq)
    exact mem_filter.mpr ⟨hp,hne 2 (by decide),hOther p hp (hne 2 (by decide)) (hne 3 (by decide))
      (hne 5 (by decide))⟩
  have sat3 : ∀ p ∈ n.primeFactors, p ≠ 5 → ¬3 ∣ block n p := by
    intro p hp hp5
    apply no_more_of_saturated hn (singleton_subset_iff.mpr p5) Nat.prime_three (by decide) _ hp
      (fun h => hp5 (mem_singleton.mp h))
    rw [sum_singleton,e3]
    show 2 ≤ (block n 5).factorization 3
    rw [b5]
    decide +kernel
  have evenA := even_binary_of_no_three (sat3 2 h2 (by decide))
  obtain ⟨q,hq,hq3⟩ := prime_factor_two_mod_three (seed_two_mod_three evenA)
  have hqpr := Nat.prime_of_mem_primeFactors hq
  have hqseed := Nat.dvd_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := fun e => seed_not_even hn (e ▸ hqseed)
  have hqN := odd_prime_of_block hn h2 hqpr hq2 hqseed
  have hq5 : q = 5 := by
    by_contra hq5
    have hqne3 : q ≠ 3 := by omega
    have ho : q ∈ ordinary n := mem_filter.mpr ⟨hqN,hq2,hOther q hqN hq2 hqne3 hq5⟩
    have hm := ordinary_mod_three_one ho hqne3 (sat3 q hqN hq5)
    omega
  have d5seed : 5 ∣ block n 2 := hq5 ▸ hqseed
  have h5seed := (show Nat.Prime 5 by decide).factorization_pos_of_dvd
    (show block n 2 ≠ 0 by unfold block; positivity) d5seed
  have hbudget : (∑ p ∈ S, (p+1).factorization 5) ≤ 1 := by
    have hD : ({2,3} : Finset ℕ) ⊆ n.primeFactors := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption
    have hd : Disjoint ({2,3} : Finset ℕ) S := by
      apply disjoint_left.mpr
      intro p hp hP
      apply (mem_sdiff.mp hP).2
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl <;> decide
    have h := reserve_and_remaining (q := 5) hn hD hSpf hd
    rw [sum_insert (by decide : 2 ∉ ({3}:Finset ℕ)),sum_singleton,e5,if_neg (by decide : 5 ≠ 2)] at h
    have h3give : contribution n 5 3 = 1 := by
      unfold contribution
      rw [b3]
      decide +kernel
    have hSgave : (∑ p ∈ S, contribution n 5 p) = ∑ p ∈ S, (p+1).factorization 5 := by
      apply sum_congr rfl
      intro p hp
      simp [contribution,block,(ordinary_prime_info (hS hp)).2.2.2,Nat.add_comm]
    rw [h3give,hSgave] at h
    change 0 < contribution n 5 2 at h5seed
    omega
  have hsupp (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q.Prime) (hd : q ∣ p+1) :
      q = 2 ∨ q = 5 ∨ q ∈ S := by
    by_cases eq2 : q = 2
    · exact Or.inl eq2
    by_cases eq5 : q = 5
    · exact Or.inr (Or.inl eq5)
    obtain ⟨_,_,hpp,ep⟩ := ordinary_prime_info (hS hp)
    have hin : q ∣ block n p := by simpa [block,ep,Nat.add_comm] using hd
    have hqp := odd_prime_of_block hn hpp hq eq2 hin
    have eq3 : q ≠ 3 := by
      rintro rfl
      exact sat3 p hpp (fun e => (mem_sdiff.mp hp).2 (e.symm ▸ (by decide : 5 ∈ C))) hin
    have eq7 : q ≠ 7 := by
      rintro rfl
      exact no_ordinary_supply_of_outside_donor hn hS hp s7
        (mem_sdiff.mpr ⟨p5,fun h => (mem_sdiff.mp h).2 (by decide : 5 ∈ C)⟩)
        (by rw [b5]; decide) hd
    have hnc : q ∉ C := by simp [C,eq2,eq3,eq5,eq7]
    exact Or.inr (Or.inr (mem_sdiff.mpr ⟨hmemS q hqp hnc,hnc⟩))
  have hlo := one_unit_terminal_gap hn hS
    (by intro h; exact (mem_sdiff.mp h).2 (by decide : 3 ∈ C))
    (by intro h; exact (mem_sdiff.mp h).2 (by decide : 7 ∈ C))
    (r := 5) (by decide) (by decide) (by decide) hbudget hsupp
  have hp : (∏ p ∈ C, abundance n p) = abundance n 2*(32/25) := by
    have a3 : abundance n 3 = 10/9 := by norm_num [abundance,e3]
    have a5 : abundance n 5 = 126/125 := by norm_num [abundance,e5]
    have a7 : abundance n 7 = 8/7 := by norm_num [abundance,e7]
    simp only [C,prod_insert (by decide : 2 ∉ ({3,5,7}:Finset ℕ)),
      prod_insert (by decide : 3 ∉ ({5,7}:Finset ℕ)),
      prod_insert (by decide : 5 ∉ ({7}:Finset ℕ)),prod_singleton,a3,a5,a7]
    ring
  have heq := fixed_balance hn hC hmemS ((25/16)/abundance n 2) (by
    rw [hp]
    field_simp [(abundance_pos n 2).ne'] <;> norm_num)
  have ha := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors h2)
  have ha2 : 2 ≤ n.factorization 2 := by obtain ⟨k,hk⟩ := evenA; omega
  have hbinHi := abundance_le (n := n) (p := 2) (e := 2) (by decide) ha2
  norm_num at hbinHi
  have heq' : (∏ p ∈ S, inverseFactor p) = abundance n 2*(16/25) := by
    rw [heq]
    field_simp
  rw [heq'] at hlo
  norm_num at hlo
  linarith

#print axioms no_core_1125
end Erdos1052CoreSaturation
