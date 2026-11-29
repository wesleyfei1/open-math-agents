import OutsidePrefix
import PureTree
import PureMersenneTail

/-! Instantiation of the ordinary-prefix certificate with an actual unitary
perfect number. -/
namespace Erdos1052Pure

open Finset Erdos1052Four

theorem headOrdinary_eq_model (n B : ℕ) :
    headOrdinary (ordinary n) B = Erdos1052Prefix.headOrdinary n B := rfl

theorem freeOrdinary_eq_model (n B : ℕ) :
    freeOrdinary (ordinary n) B = Erdos1052Prefix.free n B := by
  ext q
  simp [mem_freeOrdinary, headOrdinary_eq_model, Erdos1052Prefix.free]

theorem unitary_oddPrimes (n : ℕ) : OddPrimes (ordinary n) := by
  intro p hp
  obtain ⟨hpf, hn, _⟩ := mem_filter.mp hp
  exact ⟨Nat.prime_of_mem_primeFactors hpf, hn⟩

private def childrenList (p : ℕ) (F : List ℕ) : List ℕ :=
  F.filter (fun q => decide (q ∣ p+1))

private theorem childrenList_prod_pos {n B p : ℕ} {F : List ℕ}
    (hF : F.toFinset = Erdos1052Prefix.free n B) :
    0 < (childrenList p F).prod := by
  apply List.prod_pos
  intro q hq
  have hfree : q ∈ Erdos1052Prefix.free n B :=
    hF ▸ List.mem_toFinset.mpr (List.mem_of_mem_filter hq)
  have ho : q ∈ ordinary n := (mem_filter.mp (mem_filter.mp hfree).1).1
  exact (unitary_oddPrimes n q ho).1.pos

/-- A short next ordinary shift has exactly its free prefix children as its odd
prime factors, all of exponent one. -/
theorem unitary_prefixShape {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ q ∈ Erdos1052LeafWeights.repeated n, prefixCutoff < q) :
    PrefixShape (ordinary n) := by
  intro B p hB hcut hp hnone F hN hFa
  have hF := hFa.trans (freeOrdinary_eq_model n B)
  have hpOut : p ∈ Erdos1052Prefix.outside n B := mem_filter.mpr ⟨hp, hB⟩
  have hmin : ∀ q ∈ Erdos1052Prefix.outside n B, p ≤ q := by
    intro q hq
    obtain ⟨hqo, hqB⟩ := mem_filter.mp hq
    by_contra! h
    exact hnone q hqo hqB h
  obtain ⟨e, he, hEq⟩ := Erdos1052Prefix.next_ordinary_shift_product hn hrep hpOut hcut hmin
  refine ⟨childrenList p F, e, List.filter_sublist, childrenList_prod_pos hF, he, ?_⟩
  simpa [childrenList, Erdos1052Prefix.children_product_eq_list p F hN hF] using hEq

theorem unitary_upperHead {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    UpperHead (ordinary n) := by
  intro B _
  let P := headOrdinary (ordinary n) B
  have hsub : P ⊆ n.primeFactors := fun p hp =>
    (mem_filter.mp (mem_filter.mp hp).1).1
  have heq : headProduct (ordinary n) B = ∏ p ∈ P, abundance n p := by
    apply prod_congr rfl
    intro p hp
    have he := (mem_filter.mp (mem_filter.mp hp).1).2.2
    simp only [abundance, he, pow_one]
  have hone (p : ℕ) : 1 ≤ abundance n p := by
    unfold abundance
    exact le_add_of_nonneg_right (by positivity)
  rw [heq, ← abundance_product hn]
  exact prod_le_prod_of_subset_of_one_le hsub
    (fun p _ => zero_le_one.trans (hone p)) (fun p _ _ => hone p)

theorem unitary_mersenne_loss_le_cap (D : ℕ → ℕ) (n B : ℕ) :
    (∑ p ∈ Erdos1052Prefix.pureTerminals n B, Erdos1052Prefix.terminalLoss p) ≤
      mersenneCap D B := by
  apply mersenne_loss_le_cap
  intro p hp
  have hOut : p ∈ Erdos1052Prefix.outside n B :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  obtain ⟨ho, hB⟩ := mem_filter.mp hOut
  exact ⟨(unitary_oddPrimes n p ho).1, hB, Erdos1052Prefix.pure_terminal_is_mersenne hp⟩

theorem unitary_pureBoundary_charged {n B p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (D : ℕ → ℕ) (F : List ℕ) (hN : F.Nodup) (hFa : F.toFinset = freeOrdinary (ordinary n) B)
    (hp : p ∈ Erdos1052Prefix.pureBoundary n B) :
    Erdos1052Prefix.terminalLoss p ≤
      ∑ q ∈ Erdos1052Prefix.childrenIn (Erdos1052Prefix.headOrdinary n B) p, charge D B F q := by
  let C := childrenList p F
  have hF := hFa.trans (freeOrdinary_eq_model n B)
  have hOut : p ∈ Erdos1052Prefix.outside n B :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  obtain ⟨ho, hB⟩ := mem_filter.mp hOut
  have hC : C.toFinset = Erdos1052Prefix.childrenIn (Erdos1052Prefix.free n B) p := by
    simp [C, childrenList, List.toFinset_filter, Erdos1052Prefix.childrenIn, hF]
  have hNe : C ≠ [] := by
    intro hEmpty
    have hNonempty := (mem_filter.mp hp).2
    rw [Erdos1052Prefix.children_head_eq_free hn hOut, ← hC, hEmpty] at hNonempty
    simp at hNonempty
  have hCp : 0 < C.prod := childrenList_prod_pos hF
  obtain ⟨e, he, heq⟩ := Erdos1052Prefix.pure_boundary_shift_product hn hp
  rw [Erdos1052Prefix.children_product_eq_list p F hN hF] at heq
  have h := leaf_loss_le_charges (D := D) (F := F) (C := C) (B := B)
    List.filter_sublist hNe (unitary_oddPrimes n p ho).1 hB hCp he heq
  have hCN : C.Nodup := hN.filter _
  rw [← List.sum_toFinset (charge D B F) hCN, hC] at h
  rw [Erdos1052Prefix.children_head_eq_free hn hOut]
  exact h

/-- The exact certificate's outside cap, together with a bound on mixed
terminals, bounds the actual outside inverse product. -/
theorem unitary_outside_inverse_lower {n B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (D : ℕ → ℕ) (F : List ℕ) (hN : F.Nodup) (hFa : F.toFinset = freeOrdinary (ordinary n) B)
    (M : ℚ) (hM : (∑ p ∈ Erdos1052Prefix.mixedWithRepeated n B,
      Erdos1052Prefix.terminalLoss p) ≤ M) :
    1 - outsideCap D B F - M ≤
      ∏ p ∈ Erdos1052Prefix.outside n B, Erdos1052Prefix.inverseFactor p := by
  have hF := hFa.trans (freeOrdinary_eq_model n B)
  have hBoundary (p : ℕ) (hp : p ∈ Erdos1052Prefix.pureBoundary n B) :=
    unitary_pureBoundary_charged hn D F hN hFa hp
  have h := Erdos1052Prefix.outside_inverse_ge_pure_charged hn B M hM (charge D B F)
    (fun q _ => charge_nonneg D B F q) hBoundary
  have hPure := unitary_mersenne_loss_le_cap D n B
  have hSum : (∑ q ∈ Erdos1052Prefix.free n B, charge D B F q) =
      (F.map (charge D B F)).sum := by
    rw [← hF, List.sum_toFinset _ hN]
  rw [hSum] at h
  unfold outsideCap
  linarith only [h, hPure]

#print axioms unitary_prefixShape
#print axioms unitary_upperHead
#print axioms unitary_outside_inverse_lower

end Erdos1052Pure
