import ResidueTail

/-! Four simple odd primes force a residue restriction on the binary exponent. -/

namespace Erdos1052Residue

open scoped BigOperators
open Finset Erdos1052Four OMA.R_Erdos1052_erdos_1052_R1

def applies : Scenario → ℕ → Prop
  | .absent29, n => n.factorization 29 ≠ 2
  | .absent41, n => n.factorization 41 ≠ 2
  | .saturated, n => n.factorization 29 = 2 ∧ n.factorization 41 = 2

theorem subset_block_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, block n p) ∣ 2*n := by
  simpa [block, prod_eq_two_mul hn] using
    prod_dvd_prod_of_subset S n.primeFactors (block n) hS

theorem prime_power_cap {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (e : ℕ) (he : q^e ∣ 2*n) :
    e ≤ n.factorization q := by
  have hnz : 2*n ≠ 0 := Nat.mul_ne_zero (by decide) hn.2.ne'
  have h := (Nat.Prime.pow_dvd_iff_le_factorization hq hnz).mp he
  rwa [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add] at h

theorem donor_cap {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime)
    (hq2 : q ≠ 2) (hp : p ∈ n.primeFactors) :
    ¬ q^(n.factorization q+1) ∣ block n p := by
  intro he
  have hsubset : ({p} : Finset ℕ) ⊆ n.primeFactors := singleton_subset_iff.mpr hp
  have hd : block n p ∣ 2*n := by simpa using subset_block_dvd hn hsubset
  have h := prime_power_cap hn hq hq2 _ (he.trans hd)
  omega

theorem exhausted_by {n q p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime)
    (hq2 : q ≠ 2) (hp : p ∈ n.primeFactors) (hd : d ∈ n.primeFactors) (hpne : p ≠ d)
    (hfull : q^n.factorization q ∣ block n d) : ¬ q ∣ block n p := by
  intro hdonor
  have hsubset : ({d,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact hd
    · obtain rfl := mem_singleton.mp h
      exact hp
  have hproduct : block n d * block n p ∣ 2*n := by
    simpa [hpne.symm] using subset_block_dvd hn hsubset
  have hpow : q^(n.factorization q+1) ∣ 2*n := by
    rw [pow_succ]
    exact (Nat.mul_dvd_mul hfull hdonor).trans hproduct
  have h := prime_power_cap hn hq hq2 _ hpow
  omega

theorem source5 {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 1+2^a := by
  have e : a = 4*(a/4)+2 := by omega
  have hpow : (2:ℕ)^4 ≡ 1 [MOD 5] := by decide
  apply Nat.modEq_zero_iff_dvd.mp
  calc
    1+2^a = 1+((2:ℕ)^4)^(a/4)*2^2 := by conv_lhs => rw [e, pow_add, pow_mul]
    _ ≡ 1+1^(a/4)*2^2 [MOD 5] := (hpow.pow _ |>.mul_right _).add_left _
    _ ≡ 0 [MOD 5] := by simp

theorem repeated_no5 {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ordinary n = head) (hmod : n.factorization 2 % 4 = 2)
    (hp : p ∈ repeated n) : ¬ 5 ∣ block n p := by
  have h2 := binary_head_subset hn.2.ne' (by omega : 0 < n.factorization 2) hs
    (by simp : 2 ∈ insert 2 head)
  have h5 := (head_mem hs (by decide : 5 ∈ head)).2
  have hpne : p ≠ 2 := fun h => (mem_sdiff.mp hp).2 (h.symm ▸ mem_insert_self ..)
  apply exhausted_by hn (by decide : Nat.Prime 5) (by decide)
    (repeated_mem hn hs hp).1 h2 hpne
  simpa [h5, block] using source5 hmod

theorem mem_repeated_of_square {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpa : p ∉ insert 2 head) (he : n.factorization p = 2) :
    p ∈ repeated n := by
  apply mem_sdiff.mpr
  refine ⟨Nat.mem_primeFactors.mpr ⟨hp, ?_, hn.2.ne'⟩, hpa⟩
  exact (hp.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)

theorem repeated_no29 {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ordinary n = head) (h29 : n.factorization 29 = 2) (h41 : n.factorization 41 = 2)
    (hp : p ∈ repeated n) (hp41 : p ≠ 41) : ¬ 29 ∣ block n p := by
  have h41f := (repeated_mem hn hs (mem_repeated_of_square hn
    (by decide : Nat.Prime 41) (by decide) h41)).1
  apply exhausted_by hn (by decide : Nat.Prime 29) (by decide)
    (repeated_mem hn hs hp).1 h41f hp41
  norm_num [block, h29, h41]

theorem legal_repeated {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ordinary n = head) (hmod : n.factorization 2 % 4 = 2)
    (s : Scenario) (hcase : applies s n) (hp : p ∈ repeated n) :
    legal s p (n.factorization p) := by
  obtain ⟨hpf, _, _, _, _, h3, h7⟩ := repeated_mem hn hs hp
  have h5 := repeated_no5 hn hs hmod hp
  have e13 := (head_mem hs (by decide : 13 ∈ head)).2
  have h13 := donor_cap hn (by decide : Nat.Prime 13) (by decide) hpf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact hcase he
  · rintro ⟨rfl,hp29|hp41⟩
    · exact hp29 ▸ hcase.1
    · exact hp41 ▸ hcase.2
  · simpa only [block, Nat.add_comm] using h3
  · simpa only [block, Nat.add_comm] using h5
  · simpa only [block, Nat.add_comm] using h7
  · norm_num [block, e13] at h13
    simpa only [Nat.add_comm] using h13
  · intro heq hp41
    subst s
    simpa only [block, Nat.add_comm] using repeated_no29 hn hs hcase.1 hcase.2 hp hp41

theorem forced_repeated {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {s : Scenario} (hcase : applies s n) (hf : forced s p) :
    p ∈ repeated n ∧ n.factorization p = 2 := by
  obtain ⟨rfl, rfl|rfl⟩ := hf
  · exact ⟨mem_repeated_of_square hn (by decide) (by decide) hcase.1, hcase.1⟩
  · exact ⟨mem_repeated_of_square hn (by decide) (by decide) hcase.2, hcase.2⟩

theorem initial_segment_mem (s : Scenario) (p : ℕ) :
    p ∈ headPrimes s ↔ 11 ≤ p ∧ p ≤ cutoff s := by
  simp only [headPrimes, List.mem_range'_1]
  omega

theorem repeated_head_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ordinary n = head) (hmod : n.factorization 2 % 4 = 2)
    (s : Scenario) (hcase : applies s n) :
    (∏ p ∈ (repeated n).filter (· ≤ cutoff s), abundance n p) ≤ headCap s := by
  let R := repeated n
  let H := R.filter (· ≤ cutoff s)
  let A := (headPrimes s).toFinset
  let es := fun p => if p ∈ R then n.factorization p else 0
  let Q := A.filter (fun p => cost p (es p) = 1)
  have ha : ∀ p, p ∈ A ↔ 11 ≤ p ∧ p ≤ cutoff s := by
    intro p
    simp [A, initial_segment_mem]
  have hState : ∀ p ∈ Q, p ∈ n.primeFactors ∧ 13 ∣ block n p := by
    intro p hp
    have h₁ := (mem_filter.mp hp).2
    by_cases hR : p ∈ R
    · have h₃ : 13 ∣ p ^ n.factorization p + 1 := by
        by_contra hd
        simp [es, hR, cost, donorCost, hd] at h₁
      exact ⟨(repeated_mem hn hs hR).1, by simpa [block, Nat.add_comm] using h₃⟩
    · simp [es, hR, cost] at h₁
  have hcard : Q.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    exact single_donor hn (by decide : Nat.Prime 13) (by decide)
      (head_mem hs (by decide : 13 ∈ head)).2 (hState p hp).1 (hState q hq).1
      (hState p hp).2 (hState q hq).2
  have hnD : (headPrimes s).Nodup := List.nodup_range'
  have hbudget : ((headPrimes s).map (fun p => cost p (es p))).sum ≤ 1 := by
    rw [← List.sum_toFinset _ hnD]
    calc
      _ = ∑ p ∈ A, if cost p (es p) = 1 then 1 else 0 := by
        apply sum_congr rfl
        intro p _
        simp only [cost, donorCost]
        split <;> simp_all
      _ = Q.card := by simp [Q]
      _ ≤ _ := hcard
  have hlegal : ∀ p ∈ headPrimes s,
        (es p = 0 ∨ (p.Prime ∧ p ≠ 13 ∧ 2 ≤ es p ∧ legal s p (es p))) ∧
        (forced s p → es p = 2) := by
    intro p _
    refine ⟨?_, ?_⟩
    · by_cases hR : p ∈ R
      · obtain ⟨_, hprime, _, hp13, he, _, _⟩ := repeated_mem hn hs hR
        simp [es, hR, hprime, hp13, he, legal_repeated hn hs hmod s hcase hR]
      · simp [es, hR]
    · intro hforce
      obtain ⟨hR, he⟩ : p ∈ R ∧ n.factorization p = 2 := forced_repeated hn hcase hforce
      simp [es, hR, he]
  have hfinite := head_bound_of_constraints s es hbudget hlegal
  rw [← List.prod_toFinset _ hnD] at hfinite
  have hsub : H ⊆ A := by
    intro p hp
    obtain ⟨hR, hle⟩ := mem_filter.mp hp
    exact (ha p).mpr ⟨(repeated_mem hn hs hR).2.2.1, hle⟩
  calc
    _ = ∏ p ∈ H, weight p (es p) := by
      apply prod_congr rfl
      intro p hp
      have hR : p ∈ R := (mem_filter.mp hp).1
      have hne : n.factorization p ≠ 0 := by
        have := (repeated_mem hn hs hR).2.2.2.2.1
        omega
      simp [es, hR, weight, abundance, hne]
    _ = ∏ p ∈ A, weight p (es p) := by
      apply prod_subset hsub
      intro p hp hnot
      have hR : p ∉ R := fun h => hnot (mem_filter.mpr ⟨h, (ha p).mp hp |>.2⟩)
      simp [es, hR, weight]
    _ ≤ _ := hfinite

theorem tail_abundance_bound {n : ℕ} (s : Scenario) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ cutoff s < p ∧ 2 ≤ n.factorization p ∧
      ¬ 5 ∣ block n p) :
    (∏ p ∈ T, abundance n p) ≤ 1 / (1-tailDeficit s) := by
  have hpos : 0 < 1-tailDeficit s := by cases s <;> norm_num [tailDeficit]
  have hloss := tail_loss_bound s T hT
  have hloss0 (p : ℕ) : 0 ≤ loss n p := by unfold loss block; positivity
  have hloss1 (p : ℕ) : loss n p ≤ 1 := by
    have hh : (0:ℚ) ≤ (p:ℚ)^n.factorization p := by positivity
    unfold loss block
    push_cast
    exact (div_le_one (by positivity)).2 (by linarith)
  have hb := product_deficit T (loss n) hloss0 hloss1
  have hcmp : 1-tailDeficit s ≤ ∏ p ∈ T, (1-loss n p) := by linarith
  have hinv : ∀ p ∈ T, (1-loss n p) = (abundance n p)⁻¹ := by
    intro p hp
    have hp' : (0:ℚ) < p := by exact_mod_cast (hT p hp).1.pos
    unfold loss abundance block
    push_cast
    field_simp
    ring
  rw [prod_congr rfl hinv, prod_inv_distrib, ← one_div] at hcmp
  apply (le_div_iff₀ hpos).mpr
  rw [mul_comm]
  exact (le_div_iff₀ (prod_pos fun p _ => abundance_pos n p)).mp hcmp

theorem repeated_abundance_lt_limit {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ordinary n = head) (hmod : n.factorization 2 % 4 = 2)
    (s : Scenario) (hcase : applies s n)
    (hcalc : headCap s < productLimit s * (1-tailDeficit s)) :
    (∏ p ∈ repeated n, abundance n p) < productLimit s := by
  let H := (repeated n).filter (· ≤ cutoff s)
  let T := (repeated n).filter (cutoff s < ·)
  have hcap := repeated_head_bound hn hs hmod s hcase
  have ht : ∀ p ∈ T, p.Prime ∧ cutoff s < p ∧ 2 ≤ n.factorization p ∧ ¬ 5 ∣ block n p := by
    intro p hp
    obtain ⟨hR, hgt⟩ := mem_filter.mp hp
    obtain ⟨_, hprime, _, _, he, _, _⟩ := repeated_mem hn hs hR
    exact ⟨hprime, hgt, he, repeated_no5 hn hs hmod hR⟩
  have htail := tail_abundance_bound s T ht
  have hpos : 0 < 1-tailDeficit s := by cases s <;> norm_num [tailDeficit]
  calc
    _ = (∏ p ∈ H, abundance n p) * (∏ p ∈ T, abundance n p) := by
      symm
      simpa only [H,T,← not_le] using
        prod_filter_mul_prod_filter_not (repeated n) (· ≤ cutoff s) (abundance n)
    _ ≤ headCap s * (1 / (1-tailDeficit s)) := by
      exact mul_le_mul hcap htail (prod_nonneg fun p _ => (abundance_pos n p).le)
        (normalized_nonneg ..)
    _ < _ := by
      rw [mul_one_div]
      exact (div_lt_iff₀ hpos).2 hcalc

theorem ordinary_ne_head_of_large_two_mod_four_of_computation {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 22 ≤ n.factorization 2) (ha4 : n.factorization 2 % 4 = 2)
    (hcalc : ∀ s, headCap s < productLimit s * (1-tailDeficit s)) :
    ordinary n ≠ head := by
  intro hs
  obtain ⟨s, hcase⟩ : ∃ s, applies s n := by
    by_cases h29 : n.factorization 29 = 2
    · by_cases h41 : n.factorization 41 = 2
      · exact ⟨.saturated, h29, h41⟩
      · exact ⟨.absent41, h41⟩
    · exact ⟨.absent29, h29⟩
  have hu := repeated_abundance_lt_limit hn hs ha4 s hcase (hcalc s)
  have hmax : productLimit s ≤ (2031249/2000000 : ℚ) := by
    cases s <;> norm_num [productLimit]
  have hlow : (2031249/2000000 : ℚ) <
      (65/64) / (1 + 1 / (2:ℚ)^n.factorization 2) := by
    calc
      _ < (65/64) / (1 + 1 / (2:ℚ)^22) := by norm_num
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        apply add_le_add_right
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) ha
  rw [repeated_abundance_product hn (by omega) hs] at hu
  exact (not_lt_of_ge (hmax.trans hlow.le)) hu

end Erdos1052Residue
