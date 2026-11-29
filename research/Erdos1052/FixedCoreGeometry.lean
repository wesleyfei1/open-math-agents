import OutsidePrefix
import FiniteLeafForest
import ForestTransfer

/-! Geometry and balance for a forest outside a fixed repeated component. -/
namespace Erdos1052FixedCore

open Finset Erdos1052Four
open OMA.R_Erdos1052_erdos_1052_R1
open Erdos1052Prefix (childrenIn terminalLoss inverseFactor)
open Erdos1052ForestTransfer (prefixAbundance outerInverse prefix_balance)

theorem binary_mem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩

theorem odd_prime_of_block {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ block n p) :
    q ∈ n.primeFactors := by
  have h := hd.trans (dvd_prod_of_mem (block n) hp)
  change q ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) at h
  rw [prod_eq_two_mul hn] at h
  have hqN := (hq.dvd_mul.mp h).resolve_left (fun dv =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp dv))
  exact Nat.mem_primeFactors.mpr ⟨hq, hqN, hn.2.ne'⟩

private theorem odd_prime_ordinary_or_repeated {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : q ∈ n.primeFactors) (hq2 : q ≠ 2) :
    q ∈ ordinary n ∨ q ∈ Erdos1052LeafWeights.repeated n := by
  have hq := Nat.prime_of_mem_primeFactors hp
  by_cases eq : n.factorization q = 1
  · exact Or.inl (mem_filter.mpr ⟨hp, hq2, eq⟩)
  · have hpos := hq.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    exact Or.inr ((Erdos1052LeafWeights.mem_repeated hn.2.ne').mpr
      ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

theorem ordinary_of_block_prime {n r p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hR : Erdos1052LeafWeights.repeated n = {r})
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2) (hqr : q ≠ r)
    (hd : q ∣ block n p) : q ∈ ordinary n := by
  have hqN := odd_prime_of_block hn hp hq hq2 hd
  rcases odd_prime_ordinary_or_repeated hn hqN hq2 with ho | hr
  · exact ho
  · exact (hqr (mem_singleton.mp (hR ▸ hr))).elim

/-- Once an outside block supplies a simple prime, no ordinary supplier in
the retained set can supply it again. -/
theorem no_ordinary_supply_of_outside_donor {n p q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {U : Finset ℕ} (hU : U ⊆ ordinary n) (hp : p ∈ U) (hq : q ∈ ordinary n)
    (hd : d ∈ n.primeFactors \ U) (hdiv : q ∣ block n d) : ¬q ∣ p+1 := by
  intro hx
  obtain ⟨hqf, hq2, he⟩ := mem_filter.mp hq
  obtain ⟨hpf, _, ep⟩ := mem_filter.mp (hU hp)
  obtain ⟨hdf, hnot⟩ := mem_sdiff.mp hd
  have heq := single_donor hn (Nat.prime_of_mem_primeFactors hqf) hq2 he hpf hdf
    (by simpa [ep, Nat.add_comm] using hx) hdiv
  exact hnot (heq ▸ hp)

/-- With a sole repeated base and no edges to omitted ordinary vertices, a
retained shift is a binary power times the repeated base's exact contribution
times a squarefree product of retained children. -/
theorem usable_shift_shape {n r p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hR : Erdos1052LeafWeights.repeated n = {r}) (U : Finset ℕ)
    (hU : U ⊆ ordinary n) (hp : p ∈ U)
    (hclosed : ∀ q ∈ ordinary n \ U, ¬q ∣ p+1) :
    ∃ s : ℕ, 1 ≤ s ∧ p+1 =
      2^s * (r^(p+1).factorization r * ∏ q ∈ childrenIn U p, q) := by
  let C := childrenIn U p
  have hr : r ∈ Erdos1052LeafWeights.repeated n := hR.symm ▸ mem_singleton_self r
  obtain ⟨hrP, hr2, hrd⟩ := (Erdos1052LeafWeights.mem_repeated hn.2.ne').mp hr
  have hrNo : r ∉ ordinary n := by
    intro ho
    have h := (hrP.pow_dvd_iff_le_factorization hn.2.ne').mp hrd
    rw [(mem_filter.mp ho).2.2] at h
    omega
  have hC : C ⊆ ordinary n := fun q hq => hU (mem_filter.mp hq).1
  have hn2 : 2 ∉ insert r C := by
    intro h
    rcases mem_insert.mp h with e | e
    · exact hr2 e.symm
    · exact (mem_filter.mp (hC e)).2.1 rfl
  have hnr : r ∉ C := fun h => hrNo (hC h)
  obtain ⟨hpF, hp2, ep⟩ := mem_filter.mp (hU hp)
  have hpPrime := Nat.prime_of_mem_primeFactors hpF
  have hEven := even_iff_two_dvd.mp (hpPrime.odd_of_ne_two hp2).add_one
  have hsub : (p+1).primeFactors ⊆ insert 2 (insert r C) := by
    intro q hq
    have hqP := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    by_cases eq : q = 2
    · exact mem_insert.mpr (Or.inl eq)
    · apply mem_insert_of_mem
      have huse : q ∣ block n p := by simpa [block, ep, Nat.add_comm] using hqd
      have hqN := odd_prime_of_block hn hpF hqP eq huse
      rcases odd_prime_ordinary_or_repeated hn hqN eq with ho | hs
      · apply mem_insert_of_mem
        have hqU : q ∈ U := by
          by_contra h
          exact hclosed q (mem_sdiff.mpr ⟨ho, h⟩) hqd
        exact mem_filter.mpr ⟨hqU, hqd⟩
      · exact mem_insert.mpr (Or.inl (mem_singleton.mp (hR ▸ hs)))
  have hexact : (∏ q ∈ (p+1).primeFactors, q^(p+1).factorization q) =
      ∏ q ∈ insert 2 (insert r C), q^(p+1).factorization q := by
    apply prod_subset hsub
    intro q hq hnot
    have hqP : q.Prime := by
      rcases mem_insert.mp hq with rfl | h
      · exact Nat.prime_two
      · rcases mem_insert.mp h with rfl | hh
        · exact hrP
        · exact Nat.prime_of_mem_primeFactors (mem_filter.mp (hC hh)).1
    have hd : ¬q ∣ p+1 := fun h => hnot (Nat.mem_primeFactors.mpr ⟨hqP, h, by omega⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hd]
  have hce (q : ℕ) (hq : q ∈ C) : (p+1).factorization q = 1 := by
    have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp (hC hq)).1
    have hlo := hpr.factorization_pos_of_dvd (by omega) (mem_filter.mp hq).2
    have hhi := Erdos1052Prefix.ordinary_shift_factorization_le hn (hU hp) (hC hq)
    omega
  refine ⟨(p+1).factorization 2,
    Nat.prime_two.factorization_pos_of_dvd (by omega) hEven, ?_⟩
  calc
    _ = ∏ q ∈ (p+1).primeFactors, q^(p+1).factorization q :=
      Nat.prod_primeFactors_pow_factorization (n := p+1) (by omega)
    _ = _ := hexact
    _ = _ := by
      rw [prod_insert hn2, prod_insert hnr]
      congr 2
      exact prod_congr rfl (fun q hq => by rw [hce q hq, pow_one])

/-- Contributions at the repeated base split exactly between retained
ordinary suppliers and every other block. -/
theorem spend_split {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr2 : r ≠ 2) (U : Finset ℕ) (hU : U ⊆ ordinary n) :
    (∑ p ∈ U, (p+1).factorization r) +
      (∑ p ∈ n.primeFactors \ U, (block n p).factorization r) = n.factorization r := by
  have hU' : U ⊆ n.primeFactors := fun p hp => (mem_filter.mp (hU hp)).1
  have hTotal := congrArg (fun t : ℕ => t.factorization r) (prod_eq_two_mul hn)
  change (∏ p ∈ n.primeFactors, block n p).factorization r = (2*n).factorization r at hTotal
  rw [Nat.factorization_prod_apply (fun p _ => by unfold block; positivity),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply, Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne hr2, zero_add] at hTotal
  have hSub : (∑ p ∈ U, (block n p).factorization r) = ∑ p ∈ U, (p+1).factorization r := by
    exact sum_congr rfl fun p hp => by simp [block, (mem_filter.mp (hU hp)).2.2, Nat.add_comm]
  have h := (sum_sdiff hU' (f := fun p => (block n p).factorization r)).trans hTotal
  rw [hSub] at h
  omega

private theorem ordinary_eq_leafWeights (n : ℕ) :
    ordinary n = Erdos1052LeafWeights.ordinary n := by
  ext p
  simp only [ordinary, mem_filter, Erdos1052LeafWeights.mem_ordinary]

/-- The target after cancelling a protected part, with an optional discarded
ordinary subset contributing its reciprocal product to the correction factor. -/
theorem protected_balance {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hR : Erdos1052LeafWeights.repeated n = {r}) {P D : Finset ℕ}
    (hP : P ⊆ ordinary n) (hD : D ⊆ ordinary n \ P) :
    (2/(abundance n r * prefixAbundance P)) *
      ((abundance n 2)⁻¹ * ∏ p ∈ D, inverseFactor p) *
        (∏ p ∈ (ordinary n \ P) \ D, inverseFactor p) = 1 := by
  have hP' : P ⊆ Erdos1052LeafWeights.ordinary n := ordinary_eq_leafWeights n ▸ hP
  have h := prefix_balance hn hP'
  rw [hR, prod_singleton, ← ordinary_eq_leafWeights] at h
  let A := prefixAbundance P
  let B := abundance n r
  let X := (abundance n 2)⁻¹
  let V := ∏ p ∈ ordinary n \ P, inverseFactor p
  change A/2 = X*B⁻¹*V at h
  have hB : 0 < B := abundance_pos n r
  have hA : 0 < A := prod_pos (fun p _ => by positivity)
  have h' : A/2*B = X*V := by
    rw [h]
    field_simp [hB.ne']
  have eq : (2/(B*A))*X*V = 1 := by
    rw [mul_assoc, ← h']
    field_simp [hA.ne', hB.ne']
  have hV : (∏ p ∈ (ordinary n \ P) \ D, inverseFactor p) *
      (∏ p ∈ D, inverseFactor p) = V := prod_sdiff hD
  change (2/(B*A))*(X*∏ p ∈ D, inverseFactor p) *
    (∏ p ∈ (ordinary n \ P) \ D, inverseFactor p) = 1
  rw [← hV] at eq
  linear_combination eq

private def ordinarySubforest (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (U : Finset ℕ) (hU : U ⊆ ordinary n) : Erdos1052Forest.Forest where
  vertices := (U : Set ℕ)
  edge p q := p ∈ U ∧ q ∈ U ∧ q ∣ p+1
  edge_mem := fun h => ⟨h.1, h.2.1⟩
  child_lt := by
    intro p q h
    obtain ⟨hp, hq, hd⟩ := h
    have h2 := Erdos1052Prefix.ordinary_child_double (hU hp) (hU hq) hd
    have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp (hU hq)).1
    have := hpr.two_le
    omega
  parent_unique := by
    intro p q r hp hq
    exact Erdos1052Prefix.same_ordinary_donor hn (hU hp.1) (hU hq.1) (hU hp.2.1)
      hp.2.2 hq.2.2

/-- The retained ordinary ancestor path starting at a donor. -/
noncomputable def ancestors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (U : Finset ℕ) (hU : U ⊆ ordinary n) {p : ℕ} (hp : p ∈ U) : Finset ℕ :=
  (U.finite_toSet.subset ((ordinarySubforest n hn U hU).orbit_subset hp)).toFinset

private theorem mem_ancestors_iff {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (U : Finset ℕ) (hU : U ⊆ ordinary n) (hp : p ∈ U) :
    q ∈ ancestors hn U hU hp ↔
      ∃ i, (ordinarySubforest n hn U hU).parent^[i] p = q := by
  simp [ancestors, Erdos1052Forest.Forest.orbit]

theorem ancestors_subset {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (U : Finset ℕ) (hU : U ⊆ ordinary n) (hp : p ∈ U) :
    ancestors hn U hU hp ⊆ U := by
  intro q hq
  have hPath := (mem_ancestors_iff hn U hU hp).mp hq
  exact (ordinarySubforest n hn U hU).orbit_subset hp hPath

theorem self_mem_ancestors {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (U : Finset ℕ) (hU : U ⊆ ordinary n) (hp : p ∈ U) :
    p ∈ ancestors hn U hU hp :=
  (mem_ancestors_iff hn U hU hp).mpr ⟨0, rfl⟩

theorem le_of_mem_ancestors {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (U : Finset ℕ) (hU : U ⊆ ordinary n) (hp : p ∈ U)
    (hq : q ∈ ancestors hn U hU hp) : p ≤ q := by
  let F := ordinarySubforest n hn U hU
  obtain ⟨i, hi⟩ := (mem_ancestors_iff hn U hU hp).mp hq
  change F.parent^[i] p = q at hi
  have hmono : Monotone (fun j => F.parent^[j] p) := by
    apply monotone_nat_of_le_succ
    intro j
    simp only [Function.iterate_succ_apply']
    exact F.le_parent _
  have h := hmono (Nat.zero_le i)
  simpa only [Function.iterate_zero, id_eq, hi] using h

theorem no_incoming_after_ancestor_deletion {n p u q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (U : Finset ℕ) (hU : U ⊆ ordinary n) (hp : p ∈ U)
    (hu : u ∈ U \ ancestors hn U hU hp) (hq : q ∈ ancestors hn U hU hp) :
    ¬q ∣ u+1 := by
  intro hd
  let F := ordinarySubforest n hn U hU
  obtain ⟨i, hi⟩ := (mem_ancestors_iff hn U hU hp).mp hq
  change F.parent^[i] p = q at hi
  have hedge : F.edge u q := ⟨(mem_sdiff.mp hu).1, ancestors_subset hn U hU hp hq, hd⟩
  apply (mem_sdiff.mp hu).2
  apply (mem_ancestors_iff hn U hU hp).mpr
  refine ⟨i+1, ?_⟩
  change F.parent^[i+1] p = u
  rw [Function.iterate_succ_apply', hi, F.parent_eq_of_edge hedge]

theorem child_stays_and_is_locked_after_deletion {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (U : Finset ℕ) (hU : U ⊆ ordinary n) (hp : p ∈ U) (hq : q ∈ U) (hd : q ∣ p+1) :
    q ∈ U \ ancestors hn U hU hp ∧
      ∀ u ∈ U \ ancestors hn U hU hp, ¬q ∣ u+1 := by
  let F := ordinarySubforest n hn U hU
  have he : F.edge p q := ⟨hp, hq, hd⟩
  have hqD : q ∉ ancestors hn U hU hp :=
    fun h => (F.child_lt he).not_ge (le_of_mem_ancestors hn U hU hp h)
  refine ⟨mem_sdiff.mpr ⟨hq, hqD⟩, ?_⟩
  intro u hu h
  have heq := Erdos1052Prefix.same_ordinary_donor hn (hU (mem_sdiff.mp hu).1) (hU hp) (hU hq) h hd
  exact (mem_sdiff.mp hu).2 (heq.symm ▸ self_mem_ancestors hn U hU hp)

private theorem ancestors_terminal_eq {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (U : Finset ℕ) (hU : U ⊆ ordinary n) (hp : p ∈ U) :
    Erdos1052Prefix.terminalsIn (ancestors hn U hU hp) = {p} := by
  let F := ordinarySubforest n hn U hU
  let D := ancestors hn U hU hp
  have hD : D ⊆ U := ancestors_subset hn U hU hp
  ext q
  change q ∈ Erdos1052Prefix.terminalsIn D ↔ q ∈ ({p} : Finset ℕ)
  constructor
  · intro hq
    obtain ⟨hqD, hterm⟩ := mem_filter.mp hq
    apply mem_singleton.mpr
    by_contra hne
    have hex : ∃ i, F.parent^[i] p = q := (mem_ancestors_iff hn U hU hp).mp hqD
    let i := Nat.find hex
    have hi : F.parent^[i] p = q := Nat.find_spec hex
    have hip : 0 < i := by
      by_contra! h
      have h0 : i = 0 := by omega
      rw [h0] at hi
      exact hne hi.symm
    let j := i-1
    have hji : j+1=i := by dsimp [j]; omega
    have hqp : F.parent^[j] p ≠ q := by
      intro h
      have hn' := Nat.find_min' hex h
      change i ≤ j at hn'
      omega
    have hqj : F.parent (F.parent^[j] p) = q := by
      have e : F.parent^[j+1] p = F.parent (F.parent^[j] p) := by
        rw [Function.iterate_succ_apply']
      rw [← e, hji, hi]
    have hed : F.edge q (F.parent^[j] p) := by
      have h := F.edge_of_parent_ne (p := F.parent^[j] p) (by rw [hqj]; exact hqp.symm)
      simpa only [hqj] using h
    have hd : F.parent^[j] p ∣ q+1 := hed.2.2
    have hm : F.parent^[j] p ∈ D := (mem_ancestors_iff hn U hU hp).mpr ⟨j, rfl⟩
    exact hterm ⟨_, mem_filter.mpr ⟨hm, hd⟩⟩
  · intro hq
    have heq : q = p := mem_singleton.mp hq
    subst q
    apply mem_filter.mpr
    refine ⟨self_mem_ancestors hn U hU hp, ?_⟩
    rintro ⟨q, hq⟩
    obtain ⟨hqD, hdiv⟩ := mem_filter.mp hq
    have he : F.edge p q := ⟨hp, hD hqD, hdiv⟩
    exact (F.child_lt he).not_ge (le_of_mem_ancestors hn U hU hp hqD)

theorem ancestor_inverse_ge {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (U : Finset ℕ) (hU : U ⊆ ordinary n) (hp : p ∈ U) :
    1 - terminalLoss p ≤ ∏ p ∈ ancestors hn U hU hp, inverseFactor p := by
  have h := Erdos1052Prefix.inverse_ge_terminal_deficit hn (ancestors hn U hU hp)
    ((ancestors_subset hn U hU hp).trans hU)
  simpa only [ancestors_terminal_eq hn U hU hp, sum_singleton] using h

theorem binary_correction_bounds (n : ℕ) (D : Finset ℕ) :
    0 ≤ ((abundance n 2)⁻¹ * ∏ p ∈ D, inverseFactor p) ∧
      ((abundance n 2)⁻¹ * ∏ p ∈ D, inverseFactor p) ≤ 1 := by
  have bin0 : 0 ≤ (abundance n 2)⁻¹ := (inv_pos.mpr (abundance_pos n 2)).le
  have bin1 : (abundance n 2)⁻¹ ≤ 1 := by
    apply (inv_le_one₀ (abundance_pos n 2)).mpr
    unfold abundance
    exact le_add_of_nonneg_right (by positivity)
  have atom0 (p : ℕ) : 0 ≤ inverseFactor p := by unfold inverseFactor; positivity
  have atom1 (p : ℕ) : inverseFactor p ≤ 1 := by
    unfold inverseFactor
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)
  have h0 := prod_nonneg (s := D) (fun p _ => atom0 p)
  have h1 := prod_le_one (s := D) (fun p _ => atom0 p) (fun p _ => atom1 p)
  exact ⟨mul_nonneg bin0 h0, (mul_le_mul bin1 h1 h0 zero_le_one).trans_eq (one_mul _)⟩

theorem binary_correction_deficit_le (n : ℕ) (D : Finset ℕ) {δ : ℚ}
    (hD : 1 - δ ≤ ∏ p ∈ D, inverseFactor p) :
    1 - ((abundance n 2)⁻¹ * ∏ p ∈ D, inverseFactor p) ≤
      1/(2:ℚ)^n.factorization 2 + δ := by
  have hi : (abundance n 2)⁻¹ ≤ 1 := by simpa using (binary_correction_bounds n ∅).2
  have hprod : (∏ p ∈ D, inverseFactor p) ≤ 1 := by
    apply prod_le_one (fun p _ => by unfold inverseFactor; positivity)
    intro p _
    unfold inverseFactor
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)
  have hb : 1 - (abundance n 2)⁻¹ ≤ 1/(2:ℚ)^n.factorization 2 := by
    rw [abundance_inv_eq_loss (by decide : 0 < 2), sub_sub_cancel]
    unfold loss block
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  nlinarith only [hD, hb, mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hprod)]

#print axioms usable_shift_shape
#print axioms spend_split
#print axioms protected_balance
#print axioms ancestor_inverse_ge
#print axioms no_incoming_after_ancestor_deletion
#print axioms child_stays_and_is_locked_after_deletion

end Erdos1052FixedCore
