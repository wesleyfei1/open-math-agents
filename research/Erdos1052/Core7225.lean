import Core1125

/-! The repeated core 5²·17² admits no completion. -/
namespace Erdos1052CoreSaturation
open Finset Erdos1052Four Erdos1052FixedCore
open Erdos1052Prefix (inverseFactor)

theorem no_core_7225 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (e5 : n.factorization 5 = 2) (e17 : n.factorization 17 = 2)
    (hOther : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 5 → p ≠ 17 → n.factorization p = 1) : False := by
  let C : Finset ℕ := {2,3,5,7,13,17,29}
  let S := ordinary n \ C
  have p2 := binary_mem hn
  have p5 : 5 ∈ n.primeFactors := prime_mem_of_positive_factorization hn.2.ne' (by decide) (by omega)
  have p17 : 17 ∈ n.primeFactors := prime_mem_of_positive_factorization hn.2.ne' (by decide) (by omega)
  have b5 : block n 5 = 26 := by norm_num [block,e5]
  have b17 : block n 17 = 290 := by norm_num [block,e17]
  have p13 : 13 ∈ n.primeFactors :=
    odd_prime_of_block hn p5 (by decide) (by decide) (by rw [b5]; decide)
  have p29 : 29 ∈ n.primeFactors :=
    odd_prime_of_block hn p17 (by decide) (by decide) (by rw [b17]; decide)
  have e13 := hOther 13 p13 (by decide) (by decide) (by decide)
  have e29 := hOther 29 p29 (by decide) (by decide) (by decide)
  have b13 : block n 13 = 14 := by norm_num [block,e13]
  have b29 : block n 29 = 30 := by norm_num [block,e29]
  have p3 : 3 ∈ n.primeFactors :=
    odd_prime_of_block hn p29 (by decide) (by decide) (by rw [b29]; decide)
  have p7 : 7 ∈ n.primeFactors :=
    odd_prime_of_block hn p13 (by decide) (by decide) (by rw [b13]; decide)
  have e3 := hOther 3 p3 (by decide) (by decide) (by decide)
  have e7 := hOther 7 p7 (by decide) (by decide) (by decide)
  have b3 : block n 3 = 4 := by norm_num [block,e3]
  have b7 : block n 7 = 8 := by norm_num [block,e7]
  have hC : C ⊆ n.primeFactors := by
    intro p hp
    simp only [C,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hS : S ⊆ ordinary n := sdiff_subset
  have hSpf : S ⊆ n.primeFactors := fun p hp => (mem_filter.mp (hS hp)).1
  have hmemS (p : ℕ) (hp : p ∈ n.primeFactors) (hnot : p ∉ C) : p ∈ ordinary n := by
    have hne (q : ℕ) (hq : q ∈ C) : p ≠ q := fun e => hnot (e.symm ▸ hq)
    exact mem_filter.mpr ⟨hp,hne 2 (by decide),hOther p hp (hne 2 (by decide)) (hne 5 (by decide))
      (hne 17 (by decide))⟩
  have sat3 (p : ℕ) (hp : p ∈ n.primeFactors) (hp29 : p ≠ 29) : ¬3 ∣ block n p := by
    apply no_more_of_saturated hn (singleton_subset_iff.mpr p29) Nat.prime_three (by decide) _ hp
      (fun h => hp29 (mem_singleton.mp h))
    rw [sum_singleton,e3]
    show 1 ≤ (block n 29).factorization 3
    rw [b29]
    decide +kernel
  have sat5 (p : ℕ) (hp : p ∈ n.primeFactors) (hp17 : p ≠ 17) (hp29 : p ≠ 29) :
      ¬5 ∣ block n p := by
    have hD : ({17,29}:Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    apply no_more_of_saturated hn hD (by decide : Nat.Prime 5) (by decide) _ hp
      (by simp [hp17,hp29])
    rw [sum_insert (by decide : 17 ∉ ({29}:Finset ℕ)),sum_singleton,e5]
    unfold contribution
    rw [b17,b29]
    decide +kernel
  have sat29 (p : ℕ) (hp : p ∈ n.primeFactors) (hp17 : p ≠ 17) : ¬29 ∣ block n p := by
    apply no_more_of_saturated hn (singleton_subset_iff.mpr p17) (by decide : Nat.Prime 29)
      (by decide) _ hp (fun h => hp17 (mem_singleton.mp h))
    rw [sum_singleton,e29]
    unfold contribution
    rw [b17]
    decide +kernel
  have evenA := even_binary_of_no_three (sat3 2 p2 (by decide))
  obtain ⟨q,hq,hq3⟩ := prime_factor_two_mod_three (seed_two_mod_three evenA)
  have hqpr := Nat.prime_of_mem_primeFactors hq
  have hqseed := Nat.dvd_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := fun e => seed_not_even hn (e ▸ hqseed)
  have hqN := odd_prime_of_block hn p2 hqpr hq2 hqseed
  have hq5 : q ≠ 5 := fun e => sat5 2 p2 (by decide) (by decide) (e ▸ hqseed)
  have hq29 : q ≠ 29 := fun e => sat29 2 p2 (by decide) (e ▸ hqseed)
  have hq17 : q = 17 := by
    by_contra hne
    have hqne3 : q ≠ 3 := by omega
    have ho : q ∈ ordinary n := mem_filter.mpr ⟨hqN,hq2,hOther q hqN hq2 hq5 hne⟩
    have hm := ordinary_mod_three_one ho hqne3 (sat3 q hqN hq29)
    omega
  have d17seed : 17 ∣ block n 2 := hq17 ▸ hqseed
  have h17seed := (show Nat.Prime 17 by decide).factorization_pos_of_dvd
    (show block n 2 ≠ 0 by unfold block; positivity) d17seed
  have hbudget : (∑ p ∈ S, (p+1).factorization 17) ≤ 1 := by
    have hd : Disjoint ({2}:Finset ℕ) S := by
      apply disjoint_left.mpr
      intro p hp hP
      have eq := mem_singleton.mp hp
      subst p
      exact (mem_sdiff.mp hP).2 (by decide : 2 ∈ C)
    have h := reserve_and_remaining (q := 17) hn (singleton_subset_iff.mpr p2) hSpf hd
    rw [sum_singleton,e17,if_neg (by decide : 17 ≠ 2)] at h
    have hSgave : (∑ p ∈ S, contribution n 17 p) = ∑ p ∈ S, (p+1).factorization 17 := by
      apply sum_congr rfl
      intro p hp
      simp [contribution,block,(ordinary_prime_info (hS hp)).2.2.2,Nat.add_comm]
    rw [hSgave] at h
    change 0 < contribution n 17 2 at h17seed
    omega
  have hsupp (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q.Prime) (hd : q ∣ p+1) :
      q = 2 ∨ q = 17 ∨ q ∈ S := by
    by_cases eq2 : q = 2
    · exact Or.inl eq2
    by_cases eq17 : q = 17
    · exact Or.inr (Or.inl eq17)
    obtain ⟨_,_,hpp,ep⟩ := ordinary_prime_info (hS hp)
    have hin : q ∣ block n p := by simpa [block,ep,Nat.add_comm] using hd
    have hqp := odd_prime_of_block hn hpp hq eq2 hin
    have hpout (d : ℕ) (hD : d ∈ C) : p ≠ d := fun e => (mem_sdiff.mp hp).2 (e.symm ▸ hD)
    have eq3 : q ≠ 3 := by
      rintro rfl
      exact sat3 p hpp (hpout 29 (by decide)) hin
    have eq5 : q ≠ 5 := by
      rintro rfl
      exact sat5 p hpp (hpout 17 (by decide)) (hpout 29 (by decide)) hin
    have eq29 : q ≠ 29 := by
      rintro rfl
      exact sat29 p hpp (hpout 17 (by decide)) hin
    have eq7 : q ≠ 7 := by
      rintro rfl
      have hf := no_more_of_saturated (q := 7) hn (singleton_subset_iff.mpr p13)
        (by decide) (by decide) (by rw [sum_singleton,e7]; unfold contribution; rw [b13]; decide +kernel)
        hpp (fun h => hpout 13 (by decide) (mem_singleton.mp h))
      exact hf hin
    have eq13 : q ≠ 13 := by
      rintro rfl
      have hf := no_more_of_saturated (q := 13) hn (singleton_subset_iff.mpr p5)
        (by decide) (by decide) (by rw [sum_singleton,e13]; unfold contribution; rw [b5]; decide +kernel)
        hpp (fun h => hpout 5 (by decide) (mem_singleton.mp h))
      exact hf hin
    have hnc : q ∉ C := by simp [C,eq2,eq3,eq5,eq7,eq13,eq17,eq29]
    exact Or.inr (Or.inr (mem_sdiff.mpr ⟨hmemS q hqp hnc,hnc⟩))
  have hlo := one_unit_terminal_gap hn hS
    (by intro h; exact (mem_sdiff.mp h).2 (by decide : 3 ∈ C))
    (by intro h; exact (mem_sdiff.mp h).2 (by decide : 7 ∈ C))
    (r := 17) (by decide) (by decide) (by decide) hbudget hsupp
  have hp : (∏ p ∈ C, abundance n p) = abundance n 2*(512/289) := by
    have a3 : abundance n 3 = 4/3 := by norm_num [abundance,e3]
    have a5 : abundance n 5 = 26/25 := by norm_num [abundance,e5]
    have a7 : abundance n 7 = 8/7 := by norm_num [abundance,e7]
    have a13 : abundance n 13 = 14/13 := by norm_num [abundance,e13]
    have a17 : abundance n 17 = 290/289 := by norm_num [abundance,e17]
    have a29 : abundance n 29 = 30/29 := by norm_num [abundance,e29]
    simp only [C,prod_insert (by decide : 2 ∉ ({3,5,7,13,17,29}:Finset ℕ)),
      prod_insert (by decide : 3 ∉ ({5,7,13,17,29}:Finset ℕ)),
      prod_insert (by decide : 5 ∉ ({7,13,17,29}:Finset ℕ)),
      prod_insert (by decide : 7 ∉ ({13,17,29}:Finset ℕ)),
      prod_insert (by decide : 13 ∉ ({17,29}:Finset ℕ)),
      prod_insert (by decide : 17 ∉ ({29}:Finset ℕ)),prod_singleton,a3,a5,a7,a13,a17,a29]
    ring
  have heq := fixed_balance hn hC hmemS ((289/256)/abundance n 2) (by
    rw [hp]
    field_simp [(abundance_pos n 2).ne'] <;> norm_num)
  have ha8 : 8 ≤ n.factorization 2 := by
    let D : Finset ℕ := {3,5,7,13,17,29}
    have hD : D ⊆ n.primeFactors := (by decide : D ⊆ C).trans hC
    have h := reserved_le (q := 2) hn hD
    rw [if_pos rfl] at h
    have hv : (∑ p ∈ D, contribution n 2 p) = 9 := by
      simp [D,Finset.sum_insert,contribution,b3,b5,b7,b13,b17,b29]
      decide +kernel
    omega
  have ha10 : 10 ≤ n.factorization 2 := by
    by_contra! h
    have hpos : n.factorization 2 = 8 ∨ n.factorization 2 = 9 := by omega
    rcases hpos with h | h <;> norm_num [block,h] at d17seed
  have hbinHi := abundance_le (n := n) (p := 2) (e := 10) (by decide) ha10
  norm_num at hbinHi
  have heq' : (∏ p ∈ S, inverseFactor p) = abundance n 2*(256/289) := by
    rw [heq]
    field_simp
  rw [heq'] at hlo
  norm_num at hlo
  linarith

#print axioms no_core_7225
end Erdos1052CoreSaturation
