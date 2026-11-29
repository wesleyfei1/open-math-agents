import FixedCoreGeometry
import BudgetTransfer

/-! Valuation reservations and abundance bounds for small fixed repeated cores. -/
namespace Erdos1052CoreSaturation
open Finset Erdos1052Four Erdos1052FixedCore
open OMA.R_Erdos1052_erdos_1052_R1
open Erdos1052Prefix (terminalsIn childrenIn inverseFactor)
open Erdos1052Budget (loss loss_nonneg)
open Erdos1052ForestTransfer (prefixAbundance outerInverse)

def contribution (n q p : ℕ) : ℕ := (block n p).factorization q

theorem ledger {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∑ p ∈ n.primeFactors, contribution n q p) =
      n.factorization q + if q = 2 then 1 else 0 := by
  have h := congrArg (fun m : ℕ => m.factorization q) (prod_eq_two_mul hn)
  change (∏ p ∈ n.primeFactors, block n p).factorization q = (2*n).factorization q at h
  rw [Nat.factorization_prod_apply (fun p _ => by unfold block; positivity),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply, Nat.prime_two.factorization] at h
  simpa [contribution,Finsupp.single_apply,add_comm,eq_comm] using h

theorem reserved_le {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {D : Finset ℕ} (hD : D ⊆ n.primeFactors) :
    (∑ p ∈ D, contribution n q p) ≤ n.factorization q + if q = 2 then 1 else 0 := by
  rw [← ledger hn]
  exact sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ => Nat.zero_le _)

theorem reserve_and_remaining {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {D U : Finset ℕ} (hD : D ⊆ n.primeFactors) (hU : U ⊆ n.primeFactors)
    (hd : Disjoint D U) :
    (∑ p ∈ D, contribution n q p)+(∑ p ∈ U, contribution n q p) ≤
      n.factorization q + if q = 2 then 1 else 0 := by
  rw [← sum_union hd]
  exact reserved_le hn (union_subset hD hU)

theorem no_more_of_saturated {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {D : Finset ℕ} (hD : D ⊆ n.primeFactors) (hpr : q.Prime) (hq2 : q ≠ 2)
    (hs : n.factorization q ≤ ∑ d ∈ D, contribution n q d)
    (hp : p ∈ n.primeFactors) (hpd : p ∉ D) : ¬q ∣ block n p := by
  intro h
  have hc := hpr.factorization_pos_of_dvd (show block n p ≠ 0 by unfold block; positivity) h
  have hle := reserved_le (q := q) hn (insert_subset hp hD)
  rw [sum_insert hpd, if_neg hq2] at hle
  change 0 < contribution n q p at hc
  omega

theorem exact_primeFactors_of_ordinary_sdiff {n : ℕ}
    {C : Finset ℕ} (hC : C ⊆ n.primeFactors)
    (hS : ∀ p ∈ n.primeFactors, p ∉ C → p ∈ ordinary n) :
    n.primeFactors = C ∪ (ordinary n \ C) := by
  ext p
  simp only [mem_union, mem_sdiff]
  constructor
  · intro hp
    by_cases hc : p ∈ C
    · exact Or.inl hc
    · exact Or.inr ⟨hS p hp hc,hc⟩
  · rintro (hp | ⟨hp,_⟩)
    · exact hC hp
    · exact (mem_filter.mp hp).1

theorem fixed_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {C : Finset ℕ} (hC : C ⊆ n.primeFactors) (hS : ∀ p ∈ n.primeFactors, p ∉ C → p ∈ ordinary n)
    (T : ℚ) (hT : T * (∏ p ∈ C, abundance n p) = 2) :
    (∏ p ∈ ordinary n \ C, inverseFactor p) = 1/T := by
  have hbalance := abundance_product hn
  have hd : Disjoint C (ordinary n \ C) := by
    apply disjoint_left.mpr
    exact fun p hp h => (mem_sdiff.mp h).2 hp
  rw [exact_primeFactors_of_ordinary_sdiff hC hS,prod_union hd] at hbalance
  have hc : (0:ℚ) < ∏ p ∈ C, abundance n p := prod_pos (fun p _ => abundance_pos n p)
  have hTpos : 0 < T := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hc.le
    linarith
  have hEq : (∏ p ∈ ordinary n \ C, abundance n p) = T :=
    mul_left_cancel₀ hc.ne' (hbalance.trans ((mul_comm _ T).trans hT).symm)
  have hInv : (∏ p ∈ ordinary n \ C, inverseFactor p) =
      (∏ p ∈ ordinary n \ C, abundance n p)⁻¹ := by
    rw [← prod_inv_distrib]
    apply prod_congr rfl
    intro p hp
    have ho := (mem_filter.mp (mem_sdiff.mp hp).1)
    have hpos : (0:ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors ho.1).pos
    simp only [abundance,inverseFactor,ho.2.2,pow_one]
    field_simp
  rw [hInv,hEq,one_div]

theorem even_binary_of_no_three {n : ℕ} (hn : ¬3 ∣ block n 2) : Even (n.factorization 2) := by
  by_contra h
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp h
  have hm : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
  apply hn
  apply Nat.modEq_zero_iff_dvd.mp
  unfold block
  rw [hk,pow_add,pow_mul]
  exact (((hm.pow k).mul_right ((2:ℕ)^1)).add_left 1).trans (by simp [Nat.ModEq])

theorem seed_two_mod_three {n : ℕ} (h : Even (n.factorization 2)) : block n 2 % 3 = 2 := by
  obtain ⟨k,hk⟩ := h
  change (1+2^n.factorization 2) % 3 = 2
  rw [hk, ← two_mul, pow_mul]
  have hstep : ((2:ℕ)^2) ≡ 1 [MOD 3] := by decide
  exact (((hstep.pow k).add_left 1).trans (by simp [Nat.ModEq]) : 1+(2^2)^k ≡ 2 [MOD 3])

theorem prime_factor_two_mod_three {m : ℕ} (hm : m % 3 = 2) :
    ∃ q ∈ m.primeFactors, q % 3 = 2 := by
  by_contra! h
  have h1 (q : ℕ) (hq : q ∈ m.primeFactors) : q ≡ 1 [MOD 3] := by
    have hnot : q%3 ≠ 0 := by
      intro he
      have hd := (Nat.dvd_of_mod_eq_zero he).trans (Nat.dvd_of_mem_primeFactors hq)
      have hzero := Nat.modEq_zero_iff_dvd.mpr hd
      change m%3=0 at hzero
      omega
    have hno := h q hq
    change q%3=1
    omega
  have hr (S : Finset ℕ) (hS : S ⊆ m.primeFactors) :
      (∏ q ∈ S, q^m.factorization q) ≡ 1 [MOD 3] := by
    induction S using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | insert q S hq ih =>
      rw [prod_insert hq]
      simpa using ((h1 q (hS (mem_insert_self ..))).pow (m.factorization q)).mul
        (ih ((subset_insert ..).trans hS))
  have hh := hr m.primeFactors Subset.rfl
  rw [← Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)] at hh
  change m%3=1 at hh
  omega

theorem ordinary_prime_info {n p : ℕ} (hp : p ∈ ordinary n) :
    p.Prime ∧ p ≠ 2 ∧ p ∈ n.primeFactors ∧ n.factorization p = 1 := by
  obtain ⟨hpf,h2,he⟩ := mem_filter.mp hp
  exact ⟨Nat.prime_of_mem_primeFactors hpf,h2,hpf,he⟩

theorem ordinary_mod_three_one {n p : ℕ} (hp : p ∈ ordinary n)
    (hp3 : p ≠ 3) (h3 : ¬3 ∣ block n p) : p % 3 = 1 := by
  obtain ⟨pr,_,_,he⟩ := ordinary_prime_info hp
  have hno0 : p%3 ≠ 0 := fun h =>
    hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have hno2 : p%3 ≠ 2 := by
    intro h
    apply h3
    have hd : 3 ∣ p+1 := Nat.dvd_of_mod_eq_zero (by omega)
    simpa [block,he,Nat.add_comm] using hd
  omega

theorem terminal_shape {n r p : ℕ} {S : Finset ℕ} (hS : S ⊆ ordinary n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hp : p ∈ terminalsIn S)
    (hlocal : ∀ q, q.Prime → q ∣ p+1 → q = 2 ∨ q = r ∨ q ∈ S) :
    ∃ a, 1 ≤ a ∧ p+1=2^a*r^(p+1).factorization r := by
  obtain ⟨hpS,ht⟩ := mem_filter.mp hp
  have hsub : (p+1).primeFactors ⊆ ({2,r} : Finset ℕ) := by
    intro q hq
    rcases hlocal q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq) with e | e | hqS
    · simp [e]
    · simp [e]
    · exact (ht ⟨q,mem_filter.mpr ⟨hqS,Nat.dvd_of_mem_primeFactors hq⟩⟩).elim
  have hprod : (∏ q ∈ (p+1).primeFactors, q^(p+1).factorization q) =
      ∏ q ∈ ({2,r} : Finset ℕ), q^(p+1).factorization q := by
    apply prod_subset hsub
    intro q hq hnon
    have hqp : q.Prime := by
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact Nat.prime_two
      · exact hr
    have hnd : ¬q ∣ p+1 := fun h => hnon (Nat.mem_primeFactors.mpr ⟨hqp,h,by omega⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hnd]
  have ho := ordinary_prime_info (hS hpS)
  have he := even_iff_two_dvd.mp ((ho.1.odd_of_ne_two ho.2.1).add_one)
  refine ⟨(p+1).factorization 2,Nat.prime_two.factorization_pos_of_dvd (by omega) he,?_⟩
  calc
    p+1 = ∏ q ∈ (p+1).primeFactors, q^(p+1).factorization q :=
      Nat.prod_primeFactors_pow_factorization (by omega)
    _ = _ := hprod
    _ = _ := by simp [prod_insert,hr2.symm]

end Erdos1052CoreSaturation
