import Mathlib

namespace Erdos1052Rough

private def intervalCount {d : ℕ} (C : Finset (ZMod d)) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter (fun m : ℕ => (m : ZMod d) ∈ C)).card

private theorem cast_injOn_Ico {L X d : ℕ} (hX : X ≤ d) :
    Set.InjOn (fun m : ℕ => (m : ZMod d)) (Finset.Ico L (L + X) : Set ℕ) := by
  intro a ha b hb hab
  have ha' := Finset.mem_Ico.mp (Finset.mem_coe.mp ha)
  have hb' := Finset.mem_Ico.mp (Finset.mem_coe.mp hb)
  have haLt : a - L < d := by omega
  have hbLt : b - L < d := by omega
  change (a : ZMod d) = (b : ZMod d) at hab
  have hcast : ((a - L : ℕ) : ZMod d) = ((b - L : ℕ) : ZMod d) := by
    rw [Nat.cast_sub ha'.1, Nat.cast_sub hb'.1, hab]
  have hoffset := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt haLt, ZMod.val_natCast_of_lt hbLt] at hoffset
  omega

private theorem intervalCount_le {d : ℕ} (C : Finset (ZMod d)) (L X : ℕ)
    (hX : X ≤ d) : intervalCount C L (L + X) ≤ C.card := by
  apply Finset.card_le_card_of_injOn (fun m : ℕ => (m : ZMod d))
  · intro m hm
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).2
  · exact (cast_injOn_Ico hX).mono (by
      intro m hm
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).1)

private theorem intervalCount_block {d : ℕ} [NeZero d] (C : Finset (ZMod d)) (L : ℕ) :
    intervalCount C L (L + d) = C.card := by
  apply Finset.card_nbij (fun m : ℕ => (m : ZMod d))
  · intro m hm
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).2
  · exact (cast_injOn_Ico (show d ≤ d from le_rfl)).mono (by
      intro m hm
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).1)
  · intro c hc
    have hlt := ZMod.val_lt (c - (L : ZMod d))
    have hcast : ((L + (c - (L : ZMod d)).val : ℕ) : ZMod d) = c := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]
    refine ⟨L + (c - (L : ZMod d)).val, ?_, hcast⟩
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩)
    rwa [hcast]

private theorem intervalCount_add {d : ℕ} (C : Finset (ZMod d)) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    intervalCount C a c = intervalCount C a b + intervalCount C b c := by
  unfold intervalCount
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union,
    Finset.card_union_of_disjoint]
  exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _) <|
    Finset.disjoint_of_subset_right (Finset.filter_subset _ _) <|
      Finset.Ico_disjoint_Ico_consecutive a b c

private theorem intervalCount_blocks {d : ℕ} [NeZero d] (C : Finset (ZMod d)) (L q : ℕ) :
    intervalCount C L (L + q * d) = q * C.card := by
  induction q with
  | zero => simp [intervalCount]
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, intervalCount_add C (b := L + q * d) (by omega)
      (by omega), intervalCount_block, ih, Nat.succ_mul]

theorem interval_count_discrepancy (L X d : ℕ) [NeZero d] (C : Finset (ZMod d)) :
    |(((Finset.Ico L (L + X)).filter (fun m : ℕ => (m : ZMod d) ∈ C)).card : ℝ) -
      (C.card : ℝ) / (d : ℝ) * (X : ℝ)| ≤ (C.card : ℝ) := by
  let q := X / d
  let r := X % d
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hr : r < d := Nat.mod_lt X hd
  have hsplit : X = q * d + r := by
    simpa [q, r, Nat.mul_comm] using (Nat.div_add_mod X d).symm
  have hcount : intervalCount C L (L + X) =
      q * C.card + intervalCount C (L + q * d) (L + q * d + r) := by
    rw [hsplit, ← Nat.add_assoc, intervalCount_add C (b := L + q * d) (by omega)
      (by omega), intervalCount_blocks]
  have hcountLe : (intervalCount C (L + q * d) (L + q * d + r) : ℝ) ≤ C.card := by
    exact_mod_cast intervalCount_le C (L + q * d) r hr.le
  have hcountNonneg : 0 ≤ (intervalCount C (L + q * d) (L + q * d + r) : ℝ) := by positivity
  have hdReal : (0 : ℝ) < d := by exact_mod_cast hd
  have hdensity : 0 ≤ (C.card : ℝ) / d := div_nonneg (Nat.cast_nonneg _) hdReal.le
  have hmean : (C.card : ℝ) / d * X = (q : ℝ) * C.card + (C.card : ℝ) / d * r := by
    rw [show (X : ℝ) = (q : ℝ) * d + r by exact_mod_cast hsplit, mul_add]
    congr 1
    calc
      (C.card : ℝ) / d * ((q : ℝ) * d) = (q : ℝ) * ((C.card : ℝ) / d * d) := by ac_rfl
      _ = (q : ℝ) * C.card := by rw [div_mul_cancel₀ _ hdReal.ne']
  have hmeanNonneg : 0 ≤ (C.card : ℝ) / d * r := mul_nonneg hdensity (Nat.cast_nonneg _)
  have hmeanLe : (C.card : ℝ) / d * r ≤ C.card := by
    calc
      (C.card : ℝ) / d * r ≤ (C.card : ℝ) / d * d :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hr.le) hdensity
      _ = C.card := div_mul_cancel₀ _ hdReal.ne'
  change |(intervalCount C L (L + X) : ℝ) - (C.card : ℝ) / d * X| ≤ C.card
  rw [hcount, Nat.cast_add, Nat.cast_mul, hmean, add_sub_add_left_eq_sub]
  exact abs_le.mpr ⟨by linarith only [hmeanLe, hcountNonneg],
    by linarith only [hmeanNonneg, hcountLe]⟩

end Erdos1052Rough
