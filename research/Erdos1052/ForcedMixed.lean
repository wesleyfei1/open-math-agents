import PurePrefixBridge
import ForestTransfer

/-! A certificate of pure ordinary prefixes forces actual mixed terminals
when all repeated bases lie far above the prefix. -/
namespace Erdos1052ForcedMixed

open Finset Erdos1052Four Erdos1052Pure
open Erdos1052ForestTransfer (prefixAbundance outerInverse prefix_balance)

/-- A finite reciprocal-square tail bounded by the elementary telescoping
sum of 1/(p-1)-1/p over integers. -/
theorem reciprocal_square_tail (S : Finset ℕ) :
    ∀ K : ℕ, 0 < K → (∀ p ∈ S, K < p) →
      (∑ p ∈ S, (1:ℚ)/(p:ℚ)^2) ≤ 1/(K:ℚ) := by
  induction S using Finset.induction_on_min with
  | empty => intro K hK _; simp
  | insert p S hmin ih =>
    intro K hK hp
    have hKp := hp p (mem_insert_self ..)
    have hp1 : (1:ℚ) < p := by exact_mod_cast (show 1 < p by omega)
    have hKp' : (K:ℚ) ≤ (p:ℚ)-1 := by
      have hc : (K:ℚ)+1 ≤ (p:ℚ) := by exact_mod_cast (show K+1 ≤ p by omega)
      linarith
    have hpN : (0:ℚ) < p := by linarith
    have htail := ih p (by omega) (fun q hq => hmin q hq)
    have hnot : p ∉ S := fun h => (lt_irrefl p) (hmin p h)
    have htele : (1:ℚ)/(p:ℚ)^2 + 1/(p:ℚ) ≤ 1/((p:ℚ)-1) := by
      have hinv : (1:ℚ)/(p:ℚ)^2 ≤ 1/(((p:ℚ)-1)*(p:ℚ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have he : (1:ℚ)/(((p:ℚ)-1)*(p:ℚ)) + 1/(p:ℚ) = 1/((p:ℚ)-1) := by
        have hne : (p:ℚ)-1 ≠ 0 := (sub_pos.mpr hp1).ne'
        field_simp [hne, hpN.ne']
        ring
      linarith
    rw [sum_insert hnot]
    calc
      _ ≤ (1:ℚ)/(p:ℚ)^2 + 1/(p:ℚ) := add_le_add_right htail _
      _ ≤ _ := htele
      _ ≤ _ := one_div_le_one_div_of_le (by exact_mod_cast hK) hKp'

private theorem repeated_inverse_ge_one_sub_tail {n K : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hK : 0 < K) (hR : ∀ p ∈ Erdos1052LeafWeights.repeated n, K < p) :
    1 - 1/(K:ℚ) ≤ ∏ p ∈ Erdos1052LeafWeights.repeated n, (abundance n p)⁻¹ := by
  let R := Erdos1052LeafWeights.repeated n
  have hmass : (∑ p ∈ R, loss n p) ≤ 1/(K:ℚ) := by
    calc
      _ ≤ ∑ p ∈ R, (1:ℚ)/(p:ℚ)^2 := sum_le_sum (fun p hp => by
        obtain ⟨hpr, _, hd⟩ := (Erdos1052LeafWeights.mem_repeated hn.2.ne').mp hp
        have hp_pos : (0:ℚ) < p := by exact_mod_cast hpr.pos
        have hE := (hpr.pow_dvd_iff_le_factorization hn.2.ne').mp hd
        calc
          _ ≤ (1:ℚ)/((p:ℚ)^2+1) := by simpa using loss_le_of_exponent_le hpr.pos hE
          _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by linarith))
      _ ≤ _ := reciprocal_square_tail R K hK hR
  have hdef := product_deficit R (loss n) (fun p => by unfold loss block; positivity)
    (fun p => by
      unfold loss block
      push_cast
      exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity)))
  have heq : (∏ p ∈ R, (1 - loss n p)) = ∏ p ∈ R, (abundance n p)⁻¹ := by
    apply prod_congr rfl
    intro p hp
    have hpr := ((Erdos1052LeafWeights.mem_repeated hn.2.ne').mp hp).1
    exact (abundance_inv_eq_loss hpr.pos).symm
  rw [heq] at hdef
  change 1 - 1/(K:ℚ) ≤ ∏ p ∈ R, (abundance n p)⁻¹
  linarith

private theorem ordinary_eq_leafWeights (n : ℕ) :
    ordinary n = Erdos1052LeafWeights.ordinary n := by
  ext p
  simp only [ordinary, mem_filter, Erdos1052LeafWeights.mem_ordinary]

private theorem inverse_factor_le_one (p : ℕ) :
    Erdos1052Prefix.inverseFactor p ≤ 1 := by
  unfold Erdos1052Prefix.inverseFactor
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)

private theorem deficit_add {x y : ℚ} (hx : x ≤ 1) (hy : y ≤ 1) :
    1-x*y ≤ (1-x)+(1-y) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

/-- Replacing a repeated-mass bound by a lower bound on the repeated inverse
product lets the square tail control the remaining loss. -/
theorem lowerHead_of_small_mixed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 42 ≤ n.factorization 2)
    (hR : ∀ p ∈ Erdos1052LeafWeights.repeated n, 10^13 < p)
    (hM : ∀ B ≤ prefixCutoff,
      (∑ p ∈ Erdos1052Prefix.mixedWithRepeated n B, Erdos1052Prefix.terminalLoss p) ≤ 1/10^13)
    (D : ℕ → ℕ) : LowerHead D (ordinary n) := by
  intro B hB F hN hF
  let H := Erdos1052Prefix.headOrdinary n B
  let T := Erdos1052Prefix.outside n B
  let R := Erdos1052LeafWeights.repeated n
  let X := (abundance n 2)⁻¹
  let Y := ∏ p ∈ R, (abundance n p)⁻¹
  let Z := ∏ p ∈ T, Erdos1052Prefix.inverseFactor p
  have invLe (p : ℕ) : (abundance n p)⁻¹ ≤ 1 := by
    apply (inv_le_one₀ (abundance_pos n p)).mpr
    unfold abundance
    exact le_add_of_nonneg_right (by positivity)
  have hX : X ≤ 1 := invLe 2
  have hY : Y ≤ 1 := prod_le_one (fun p _ => (inv_pos.mpr (abundance_pos n p)).le)
    (fun p _ => invLe p)
  have hZ : Z ≤ 1 := prod_le_one (fun p _ => by unfold Erdos1052Prefix.inverseFactor; positivity)
    (fun p _ => inverse_factor_le_one p)
  have hXY : X*Y ≤ 1 := by
    have h0 : 0 ≤ Y := prod_nonneg (fun p _ => (inv_pos.mpr (abundance_pos n p)).le)
    exact (mul_le_mul hX hY h0 zero_le_one).trans_eq (one_mul _)
  have hBin : 1-X ≤ 1/(2:ℚ)^n.factorization 2 := by
    change 1-(abundance n 2)⁻¹ ≤ _
    rw [abundance_inv_eq_loss (by decide : 0 < 2), sub_sub_cancel]
    unfold loss block
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hBin' : 1/(2:ℚ)^n.factorization 2 ≤ 1/(2:ℚ)^42 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) ha)
  have hRep : 1 - 1/(10^13:ℚ) ≤ Y := by
    have h := repeated_inverse_ge_one_sub_tail hn (by norm_num : 0 < (10:ℕ)^13) hR
    rw [show ((10^13:ℕ):ℚ) = (10:ℚ)^13 by norm_num] at h
    exact h
  have hOuter : 1 - outsideCap D B F - 1/10^13 ≤ Z :=
    unitary_outside_inverse_lower hn D F hN hF _ (hM B hB)
  have hH : H ⊆ Erdos1052LeafWeights.ordinary n := by
    rw [← ordinary_eq_leafWeights]
    exact filter_subset _ _
  have hdiff : Erdos1052LeafWeights.ordinary n \ H = T := by
    rw [← ordinary_eq_leafWeights]
    ext p
    simp only [H, T, Erdos1052Prefix.headOrdinary, Erdos1052Prefix.outside, mem_sdiff, mem_filter,
      ← not_le]
    tauto
  have hBal : headProduct (ordinary n) B / 2 = X*Y*Z := by
    have h := prefix_balance hn hH
    rw [hdiff] at h
    exact h
  have htotal : 1 - headProduct (ordinary n) B / 2 ≤
      outsideCap D B F + (1/10^13 + 1/10^13 + 1/(2:ℚ)^42) := by
    linarith only [deficit_add hXY hZ, deficit_add hX hY, hBin, hBin', hRep, hOuter, hBal]
  exact htotal.trans_lt (by unfold margin; norm_num)

/-- If every repeated base is large, some prefix must have actual mixed
terminal loss exceeding 10⁻¹³. The argument uses only the generic arithmetic
certificate, so its numerical proof can remain in a separate module. -/
theorem exists_mixed_terminal_mass_of_large_repeats {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 42 ≤ n.factorization 2)
    (hR : ∀ p ∈ Erdos1052LeafWeights.repeated n, 10^13 < p)
    {D : ℕ → ℕ} (tree : Checked D 2 [] 1) :
    ∃ B ≤ prefixCutoff, (1/10^13:ℚ) <
      ∑ p ∈ Erdos1052Prefix.mixedWithRepeated n B, Erdos1052Prefix.terminalLoss p := by
  by_contra! hM
  have hsmall : ∀ p ∈ Erdos1052LeafWeights.repeated n, prefixCutoff < p := fun p hp =>
    (show prefixCutoff ≤ (10:ℕ)^13 by decide).trans_lt (hR p hp)
  exact checked_root_impossible tree (unitary_oddPrimes n) (unitary_prefixShape hn hsmall)
    (unitary_upperHead hn) (lowerHead_of_small_mixed hn ha hR hM D)

/-- A cutoff linear in the binary exponent captures a fixed positive portion
of the forced mixed-terminal loss. -/
def mixedCutoff (n : ℕ) : ℕ := 4*10^13*(n.factorization 2+1)

private theorem mixed_loss_above_cutoff {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (B : ℕ) :
    (∑ p ∈ (Erdos1052Prefix.mixedWithRepeated n B).filter (mixedCutoff n < ·),
        Erdos1052Prefix.terminalLoss p) ≤ 1/(2*10^13) := by
  let a := n.factorization 2+1
  let C := mixedCutoff n
  let T := (Erdos1052Prefix.mixedWithRepeated n B).filter (C < ·)
  have ha : (0:ℚ) < a := by dsimp [a]; positivity
  have hC : (0:ℚ) < C := by dsimp [C, mixedCutoff]; positivity
  have hcard : T.card ≤ a := by
    have h2 : (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ a := by
      simpa only [a, Nat.factorization_def _ Nat.prime_two] using
        OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
    refine (card_le_card ?_).trans h2
    intro p hp
    have hM : p ∈ Erdos1052Prefix.mixedWithRepeated n B := (mem_filter.mp hp).1
    have ho : p ∈ ordinary n := (mem_filter.mp (mem_filter.mp (mem_filter.mp hM).1).1).1
    obtain ⟨hpf, hne, _⟩ := mem_filter.mp ho
    exact mem_filter.mpr ⟨hpf, hne⟩
  change (∑ p ∈ T, Erdos1052Prefix.terminalLoss p) ≤ _
  calc
    _ ≤ ∑ _ ∈ T, (2:ℚ)/(C:ℚ) := by
      apply sum_le_sum
      intro p hp
      have hlt : (C:ℚ) < p := by exact_mod_cast (mem_filter.mp hp).2
      unfold Erdos1052Prefix.terminalLoss
      exact div_le_div_of_nonneg_left (by norm_num) hC (by linarith)
    _ = (T.card:ℚ)*((2:ℚ)/C) := by simp
    _ ≤ a*((2:ℚ)/C) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by
      have hEq : (C:ℚ) = (4*10^13:ℚ)*a := by dsimp [C,mixedCutoff,a]; push_cast; norm_num
      rw [hEq]
      field_simp [ha.ne']
      norm_num

theorem exists_localized_mixed_terminal_mass_of_large_repeats {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : 42 ≤ n.factorization 2)
    (hR : ∀ p ∈ Erdos1052LeafWeights.repeated n, 10^13 < p)
    {D : ℕ → ℕ} (tree : Checked D 2 [] 1) :
    ∃ B ≤ prefixCutoff, (1/(2*10^13):ℚ) <
      ∑ p ∈ (Erdos1052Prefix.mixedWithRepeated n B).filter (· ≤ mixedCutoff n),
        Erdos1052Prefix.terminalLoss p := by
  obtain ⟨B, hB, hmass⟩ := exists_mixed_terminal_mass_of_large_repeats hn ha hR tree
  refine ⟨B, hB, ?_⟩
  have ht := mixed_loss_above_cutoff hn B
  have hs := sum_filter_add_sum_filter_not (Erdos1052Prefix.mixedWithRepeated n B)
    (· ≤ mixedCutoff n) Erdos1052Prefix.terminalLoss
  simp only [not_le] at hs
  linarith only [hmass, ht, hs]

/-- Below a cutoff, mixed terminal loss needs only repeated primes below the
same cutoff. It does not depend on the reciprocal mass of larger repeats. -/
theorem mixed_loss_below_cutoff {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (B L : ℕ)
    (ht : (∑ r ∈ (Erdos1052LeafWeights.repeated n).filter (· ≤ L), (1:ℚ)/r) < 1) :
    let t := ∑ r ∈ (Erdos1052LeafWeights.repeated n).filter (· ≤ L), (1:ℚ)/r
    (∑ p ∈ (Erdos1052Prefix.mixedWithRepeated n B).filter (· ≤ L),
      Erdos1052Prefix.terminalLoss p) ≤ 4*t/(1-t) := by
  classical
  let R := (Erdos1052LeafWeights.repeated n).filter (· ≤ L)
  let A := Erdos1052Prefix.free n B
  let M := (Erdos1052Prefix.mixedWithRepeated n B).filter (· ≤ L)
  have hord : A ⊆ ordinary n := fun q hq => (mem_filter.mp (mem_filter.mp hq).1).1
  have hsub : A ⊆ Erdos1052LeafWeights.ordinary n := by rw [← ordinary_eq_leafWeights]; exact hord
  have hab : (∏ q ∈ A, (1+1/(q:ℚ))) ≤ 2 :=
    Erdos1052ForestTransfer.prefixAbundance_le_two hn hsub
  have hdisj : Disjoint A R := by
    apply disjoint_left.mpr
    intro q hqa hqr
    have hOrd := (mem_filter.mp (hord hqa)).2.2
    obtain ⟨hpr, _, hd⟩ := (Erdos1052LeafWeights.mem_repeated hn.2.ne').mp (mem_filter.mp hqr).1
    have h := (hpr.pow_dvd_iff_le_factorization hn.2.ne').mp hd
    omega
  have htwo : 2 ∉ R := fun h => ((Erdos1052LeafWeights.mem_repeated hn.2.ne').mp (mem_filter.mp h).1).2.1 rfl
  have hData (p : ℕ) (hp : p ∈ M) :
      ∃ s u : ℕ, ∃ C : Finset ℕ, p+1 = 2^s*u*∏ q ∈ C, q ∧
        1 ≤ s ∧ 1 < u ∧ Erdos1052Leaves.smooth R u ∧ C ⊆ A := by
    obtain ⟨hm, hpL⟩ := mem_filter.mp hp
    have ho : p ∈ ordinary n := (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
    obtain ⟨hpr, hp2⟩ := unitary_oddPrimes n p ho
    have hpEven := (hpr.odd_of_ne_two hp2).add_one
    have hpd : 2 ∣ p+1 := even_iff_two_dvd.mp hpEven
    obtain ⟨hsup, r, hrep, hd⟩ := Erdos1052Prefix.repeated_boundary_support hn hm
    have hSmall (q : ℕ) (hqr : q ∈ Erdos1052LeafWeights.repeated n) (hqd : q ∣ p+1) :
        q ∈ R := by
      obtain ⟨hqpr, hq2, _⟩ := (Erdos1052LeafWeights.mem_repeated hn.2.ne').mp hqr
      have hle := Nat.le_of_dvd (Nat.succ_pos _) hqd
      have hne : q ≠ p+1 := by
        intro eq
        have hodd := hqpr.odd_of_ne_two hq2
        rw [eq] at hodd
        exact (Nat.not_even_iff_odd.mpr hodd) hpEven
      exact mem_filter.mpr ⟨hqr, by omega⟩
    have hSupport : (p+1).primeFactors ⊆ insert 2 (R ∪ A) := by
      intro q hq
      rcases mem_insert.mp (hsup hq) with hq2 | hu
      · exact mem_insert.mpr (Or.inl hq2)
      · rcases mem_union.mp hu with hqA | hqR
        · exact mem_insert_of_mem (mem_union_right _ hqA)
        · exact mem_insert_of_mem (mem_union_left _ (hSmall q hqR (Nat.dvd_of_mem_primeFactors hq)))
    have hOnce (q : ℕ) (hq : q ∈ A) : (p+1).factorization q ≤ 1 :=
      Erdos1052Prefix.ordinary_shift_factorization_le hn ho (hord hq)
    have hprR := ((Erdos1052LeafWeights.mem_repeated hn.2.ne').mp hrep).1
    exact Erdos1052Leaves.mixed_factorization (by omega) hpd hdisj htwo hSupport hOnce
      ⟨r, Nat.mem_primeFactors.mpr ⟨hprR, hd, by omega⟩, hSmall r hrep hd⟩
  choose! s u C hShape hCost using hData
  exact Erdos1052Leaves.mixed_prefix_loss_rat s u C hShape hCost hab ht

theorem large_repeats_of_small_truncated_mass {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {X : ℝ} (hX : (10:ℝ)^13 ≤ X)
    (hsmall : (∑ r ∈ (Erdos1052LeafWeights.repeated n).filter (· ≤ ⌊X⌋₊), (1:ℚ)/r)
      ≤ 1/10^15) : ∀ p ∈ Erdos1052LeafWeights.repeated n, 10^13 < p := by
  intro p hp
  by_contra! h
  have hFloor : (10:ℕ)^13 ≤ ⌊X⌋₊ := by
    apply (Nat.le_floor_iff' (by norm_num : (10:ℕ)^13 ≠ 0)).mpr
    norm_num at hX ⊢
    exact hX
  have hpFloor : p ≤ ⌊X⌋₊ := h.trans hFloor
  have hpf : p ∈ (Erdos1052LeafWeights.repeated n).filter (· ≤ ⌊X⌋₊) :=
    mem_filter.mpr ⟨hp, hpFloor⟩
  have hPr := ((Erdos1052LeafWeights.mem_repeated hn.2.ne').mp hp).1
  have hpos : (0:ℚ)<p := by exact_mod_cast hPr.pos
  have hle : (p:ℚ) ≤ (10:ℚ)^13 := by exact_mod_cast h
  have hLower := one_div_le_one_div_of_le hpos hle
  have hUpper : (1:ℚ)/p ≤ ∑ r ∈ (Erdos1052LeafWeights.repeated n).filter (· ≤ ⌊X⌋₊), (1:ℚ)/r :=
    single_le_sum (f := fun p : ℕ => (1:ℚ)/p) (fun _ _ => by positivity) hpf
  linarith only [hsmall, hLower, hUpper]

/-- If the small repeated bases have little reciprocal mass, the forced
mixed primes retain positive reciprocal mass in the outer annulus. -/
theorem exists_annular_mixed_mass_of_small_low_repeat_mass {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : 42 ≤ n.factorization 2)
    {D : ℕ → ℕ} (tree : Checked D 2 [] 1) {X Y : ℝ}
    (hX : (10:ℝ)^13 ≤ X) (hCY : (mixedCutoff n:ℝ) ≤ Y)
    (hsmall : (∑ r ∈ (Erdos1052LeafWeights.repeated n).filter (· ≤ ⌊X⌋₊), (1:ℚ)/r)
      ≤ 1/10^15) :
    ∃ B ≤ prefixCutoff, ∃ S : Finset ℕ, S ⊆ Erdos1052Prefix.mixedWithRepeated n B ∧
      (∀ p ∈ S, p.Prime ∧ X ≤ (p:ℝ) ∧ (p:ℝ) ≤ Y) ∧
      (1/(8*10^13):ℝ) < ∑ p ∈ S, (1:ℝ)/p := by
  have hR := large_repeats_of_small_truncated_mass hn hX hsmall
  obtain ⟨B, hB, hTotal⟩ := exists_localized_mixed_terminal_mass_of_large_repeats hn ha hR tree
  let M := Erdos1052Prefix.mixedWithRepeated n B
  let M' := M.filter (· ≤ mixedCutoff n)
  let L := ⌊X⌋₊
  let low := M'.filter (· ≤ L)
  let high := M'.filter (L < ·)
  let t := ∑ r ∈ (Erdos1052LeafWeights.repeated n).filter (· ≤ L), (1:ℚ)/r
  have ht1 : t < 1 := hsmall.trans_lt (by norm_num)
  have hLo := mixed_loss_below_cutoff hn B L ht1
  change (∑ p ∈ M.filter (· ≤ L), Erdos1052Prefix.terminalLoss p) ≤ 4*t/(1-t) at hLo
  have hNum : 4*t/(1-t) ≤ 1/(4*10^13) := by
    apply (div_le_iff₀ (sub_pos.mpr ht1)).mpr
    change t ≤ 1/10^15 at hsmall
    linarith only [hsmall]
  have hSub : low ⊆ M.filter (· ≤ L) := by
    intro p hp
    obtain ⟨hm, hℓ⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp hm).1, hℓ⟩
  have hLow : (∑ p ∈ low, Erdos1052Prefix.terminalLoss p) ≤ 1/(4*10^13) :=
    (sum_le_sum_of_subset_of_nonneg hSub (fun p _ _ => by
      unfold Erdos1052Prefix.terminalLoss; positivity)).trans (hLo.trans hNum)
  have hEq : (∑ p ∈ low, Erdos1052Prefix.terminalLoss p) +
      (∑ p ∈ high, Erdos1052Prefix.terminalLoss p) = ∑ p ∈ M', Erdos1052Prefix.terminalLoss p := by
    simp only [low, high, ← not_le, sum_filter_add_sum_filter_not]
  have hHigh : (1/(4*10^13):ℚ) < ∑ p ∈ high, Erdos1052Prefix.terminalLoss p := by
    change (1/(2*10^13):ℚ) < ∑ p ∈ M', Erdos1052Prefix.terminalLoss p at hTotal
    linarith only [hTotal, hEq, hLow]
  have hM : high ⊆ M := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1
  have hPrime (p : ℕ) (hp : p ∈ high) : p.Prime := by
    have hm := hM hp
    have ho : p ∈ ordinary n := (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
    exact (unitary_oddPrimes n p ho).1
  refine ⟨B, hB, high, hM, ?_, ?_⟩
  · intro p hp
    obtain ⟨h' , hpL⟩ := mem_filter.mp hp
    have hpC := (mem_filter.mp h').2
    have hFloor : X < (L:ℝ)+1 := Nat.lt_floor_add_one X
    have hLower : (L:ℝ)+1 ≤ (p:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hpL
    exact ⟨hPrime p hp, hFloor.le.trans hLower,
      (by exact_mod_cast hpC : (p:ℝ) ≤ (mixedCutoff n:ℝ)).trans hCY⟩
  · have hcmp : (∑ p∈high, Erdos1052Prefix.terminalLoss p) ≤
        2*∑ p ∈ high, (1:ℚ)/p := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      have pp : (0:ℚ) < p := by exact_mod_cast (hPrime p hp).pos
      unfold Erdos1052Prefix.terminalLoss
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) pp (by linarith)
    have h : (1/(8*10^13):ℚ) < ∑ p ∈ high, (1:ℚ)/p := by linarith only [hcmp, hHigh]
    rw [← Rat.cast_lt (K := ℝ)] at h
    push_cast at h
    exact h

theorem mixedCutoff_le_annulus_top {n : ℕ} {X : ℝ} (d : ℕ)
    (hX : (4*10^13:ℝ) ≤ X) (ha : (n.factorization 2:ℝ)+1 ≤ X^d) :
    (mixedCutoff n:ℝ) ≤ X^((d+1:ℕ):ℝ) := by
  have hC : (mixedCutoff n:ℝ) = (4*10^13:ℝ)*((n.factorization 2:ℝ)+1) := by
    unfold mixedCutoff
    push_cast
    norm_num
  have hX0 : 0 ≤ X := (by positivity : 0 ≤ (4*10^13:ℝ)).trans hX
  calc
    _ = _ := hC
    _ ≤ X * X^d := mul_le_mul hX ha (by positivity) hX0
    _ = _ := by rw [Real.rpow_natCast, pow_succ] <;> ring

#print axioms exists_mixed_terminal_mass_of_large_repeats
#print axioms exists_localized_mixed_terminal_mass_of_large_repeats
#print axioms mixed_loss_below_cutoff
#print axioms exists_annular_mixed_mass_of_small_low_repeat_mass

end Erdos1052ForcedMixed
