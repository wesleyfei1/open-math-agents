import AbundanceGap
import Tightness

/-! Progress towards the infinite-support obstruction for Erdős 1052. -/
namespace Erdos1052Accumulation
open Finset
open OMA.R_Erdos1052_erdos_1052_R4

def power (n p : ℕ) := p ^ n.factorization p

noncomputable def loss (n p : ℕ) : ℝ := 1 / ((power n p : ℝ) + 1)

private theorem deficit (S : Finset ℕ) (f : ℕ → ℝ)
    (h0 : ∀ p, 0 ≤ f p) (h1 : ∀ p, f p ≤ 1) :
    1 - ∑ p ∈ S, f p ≤ ∏ p ∈ S, (1-f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    rw [prod_insert hq, sum_insert hq]
    have hs := sum_nonneg (s := S) (fun p _ => h0 p)
    have hm := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h1 q))
    nlinarith only [hm, mul_nonneg (h0 q) hs]

/-- Omitting the binary component and keeping at most k odd components leaves
a fixed deficit, independently of the chosen primes and their exponents. -/
theorem omitted_mass {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (h2 : 2 ∉ S) {k : ℕ} (hk : S.card ≤ k) :
    1 / (2*(gapDen k:ℝ)) ≤ ∑ p ∈ n.primeFactors \ S, loss n p := by
  let T := n.primeFactors \ S
  let D := ∏ p ∈ S, power n p
  let U := ∏ p ∈ S, (power n p+1)
  let E := ∏ p ∈ T, power n p
  let V := ∏ p ∈ T, (power n p+1)
  have primepos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < power n p :=
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have pt {p : ℕ} (hp : p ∈ T) := primepos p (mem_sdiff.mp hp).1
  have dp : 0 < D := prod_pos (fun p hp => primepos p (hS hp))
  have vp : 0 < V := prod_pos (fun _ _ => Nat.zero_lt_succ _)
  have p2 : 2 ∈ T := mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩,h2⟩
  have ev : E < V := prod_lt_prod_of_nonempty (fun _ hp => pt hp)
    (fun _ _ => Nat.lt_succ_self _) ⟨2,p2⟩
  have denom : E*D = n := (prod_sdiff hS).trans (prod_ppow_eq hn.2.ne')
  have numer : V*U = 2*n := (prod_sdiff hS).trans (by simpa [power, Nat.add_comm] using balance_eq hn)
  have strict : U < 2*D := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul_left V h, Nat.mul_lt_mul_of_pos_right ev (by omega : 0 < 2*D), denom, numer]
  have gap : D ≤ gapDen k * (2*D-U) :=
    gap_integer (power n) k S hk (fun p hp => primepos p (hS hp)) strict
  have cp : (0:ℝ) < gapDen k := by exact_mod_cast gapDen_pos k
  have dpos : (0:ℝ) < D := by exact_mod_cast dp
  have vpos : (0:ℝ) < V := by exact_mod_cast vp
  have abstractGap : (D:ℝ) ≤ (gapDen k:ℝ) * (2*(D:ℝ)-U) := by
    have h : (D:ℝ) ≤ (gapDen k:ℝ) * ((2*D-U:ℕ):ℝ) := by exact_mod_cast gap
    rwa [Nat.cast_sub strict.le, Nat.cast_mul, Nat.cast_ofNat] at h
  have ratio : (1:ℝ) / (2*(gapDen k:ℝ)) ≤ 1 - (U:ℝ)/(2*D) := by
    field_simp
    nlinarith only [abstractGap]
  have prodTail : ∏ p ∈ T, (1-loss n p) = (U:ℝ)/(2*D) := by
    have each p : 1-loss n p = (power n p:ℝ)/((power n p:ℝ)+1) := by
      unfold loss
      field_simp
      ring
    simp_rw [each]
    rw [prod_div_distrib]
    have du : (∏ i ∈ T, ((power n i:ℝ)+1)) = V := by dsimp [V]; push_cast; rfl
    rw [du, ← Nat.cast_prod]
    change (E:ℝ)/V = (U:ℝ)/(2*D)
    apply (div_eq_div_iff (ne_of_gt vpos) (by positivity)).2
    exact_mod_cast (show E*(2*D) = U*V by nlinarith only [denom,numer])
  have df := deficit T (loss n) (fun _ => by unfold loss; positivity)
    (fun p => by
      unfold loss
      apply (div_le_one (by positivity)).2
      exact le_add_of_nonneg_left (Nat.cast_nonneg _))
  change _ ≤ ∑ p ∈ T, loss n p
  rw [prodTail] at df
  linarith

#print axioms omitted_mass

open Erdos1052SieveWorker in
/-- If the number of repeated odd bases is bounded, every individual ordinary
prime by ascending rank stays bounded, uniformly as the binary exponent tends
to infinity. The cutoffs depend only on the two cardinality parameters. -/
theorem many_bounded_ordinary (K M : ℕ) :
    ∃ A X : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → (repeated n).card ≤ K →
      A ≤ n.factorization 2 → M < ((ordinary n).filter (· < X)).card := by
  let c := gapDen (K+M)
  have cp : (0:ℝ) < c := by exact_mod_cast gapDen_pos (K+M)
  obtain ⟨X,hX⟩ := uniform_ordinary_tail K (1/(4*(c:ℝ))) (by positivity)
  refine ⟨4*c,X,?_⟩
  intro n hn hk ha
  by_contra! hsmall
  let O := ordinary n
  let R := repeated n
  let L := O.filter (· < X)
  let S := R ∪ L
  have sub : S ⊆ n.primeFactors := by
    intro p hp
    rcases mem_union.mp hp with hr | hl
    · exact (mem_erase.mp (mem_filter.mp hr).1).2
    · exact (mem_erase.mp (mem_filter.mp (mem_filter.mp hl).1).1).2
  have no2 : 2 ∉ S := by
    intro hp
    rcases mem_union.mp hp with hr | hl
    · exact (mem_erase.mp (mem_filter.mp hr).1).1 rfl
    · exact (mem_erase.mp (mem_filter.mp (mem_filter.mp hl).1).1).1 rfl
  have bound : S.card ≤ K+M := (card_union_le R L).trans (Nat.add_le_add hk hsmall)
  have hm := omitted_mass hn sub no2 bound
  have cover : n.primeFactors \ S ⊆ insert 2 (O.filter (fun p => X ≤ p)) := by
    intro p hp
    obtain ⟨hpf,hnS⟩ := mem_sdiff.mp hp
    by_cases h2 : p = 2
    · exact mem_insert.mpr (Or.inl h2)
    have hp' := Nat.prime_of_mem_primeFactors hpf
    have he := hp'.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpf)
    have es : n.factorization p = 1 := by
      by_contra hn1
      have hd := (hp'.pow_dvd_iff_le_factorization hn.2.ne').mpr
        (show 2 ≤ n.factorization p by omega)
      exact hnS (mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h2,hpf⟩,hd⟩))
    have ho : p ∈ O := mem_filter.mpr ⟨mem_erase.mpr ⟨h2,hpf⟩,es⟩
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨ho,by
      by_contra! hx
      exact hnS (mem_union_right _ (mem_filter.mpr ⟨ho,hx⟩))⟩))
  have sn := sum_le_sum_of_subset_of_nonneg (f := loss n) cover (fun i _ _ => by unfold loss; positivity)
  have no2tail : 2 ∉ O.filter (fun p => X ≤ p) := by
    intro h
    exact (mem_erase.mp (mem_filter.mp (mem_filter.mp h).1).1).1 rfl
  rw [sum_insert no2tail] at sn
  have ident : ∑ p ∈ O.filter (fun p => X ≤ p), loss n p =
      ∑ p ∈ O.filter (fun p => X ≤ p), 1/((p:ℝ)+1) := by
    refine sum_congr rfl (fun p hp => ?_)
    have he := (mem_filter.mp (mem_filter.mp hp).1).2
    simp [loss,power,he]
  rw [ident] at sn
  have b : 4*c < 2^n.factorization 2+1 := by
    have := Nat.lt_two_pow_self (n := n.factorization 2)
    omega
  have binary : loss n 2 < 1 / (4*(c:ℝ)) := by
    unfold loss power
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast b
  have tt := hX n hn hk
  change 1/(2*(c:ℝ)) ≤ _ at hm
  have halves : (1:ℝ)/(4*c) + 1/(4*c) = 1/(2*c) := by field_simp; ring
  linarith only [hm, sn, binary, tt, halves]

#print axioms many_bounded_ordinary

/-- Above a linear cutoff each remaining odd component has tiny reciprocal
mass, even when there are arbitrarily many different repeated bases. -/
theorem many_linear_components (M : ℕ) :
    ∃ C A : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → A ≤ n.factorization 2 →
      M < ((n.primeFactors.erase 2).filter
        (fun p => p^n.factorization p ≤ C*(n.factorization 2+1))).card := by
  let c := gapDen M
  have cp : 0 < c := gapDen_pos M
  refine ⟨4*c,4*c,?_⟩
  intro n hn ha
  let B := n.factorization 2+1
  let O := n.primeFactors.erase 2
  let S := O.filter (fun p => power n p ≤ 4*c*B)
  let T := O.filter (fun p => 4*c*B < power n p)
  by_contra! hsmall
  have hs : S.card ≤ M := hsmall
  have hm := omitted_mass hn (show S ⊆ n.primeFactors from (filter_subset _ _).trans (erase_subset _ _))
    (show 2 ∉ S from fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl) hs
  have eq : n.primeFactors \ S = insert 2 T := by
    ext p
    by_cases h : p = 2
    · subst p
      have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
      simp [S,O,T,h2]
    · simp [S,T,O,h,not_le]
      tauto
  have ht : 2 ∉ T := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  rw [eq, sum_insert ht] at hm
  have cardO : O.card ≤ B := by
    have heq : O = n.primeFactors.filter (fun p => p ≠ 2) := by
      ext p
      simp only [O,mem_erase,mem_filter]
      tauto
    rw [heq]
    simpa [B,Nat.factorization_def _ Nat.prime_two] using
      OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
  have cardT := (card_le_card (filter_subset (fun p => 4*c*B < power n p) O)).trans cardO
  have hcr : (0:ℝ) < c := by exact_mod_cast cp
  have hb : (0:ℝ) < B := by dsimp [B]; positivity
  have upper : ∑ p ∈ T, loss n p ≤ 1/(4*(c:ℝ)) := by
    calc
      _ ≤ ∑ _p ∈ T, (1:ℝ)/(4*c*B) := by
        apply sum_le_sum
        intro p hp
        unfold loss
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.le_succ_of_le (Nat.le_of_lt (mem_filter.mp hp).2)
      _ = (T.card:ℝ)*(1/(4*c*B)) := by simp
      _ ≤ (B:ℝ)*(1/(4*c*B)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast cardT
      _ = _ := by field_simp
  have b : 4*c < 2^n.factorization 2+1 := by
    have := Nat.lt_two_pow_self (n := n.factorization 2)
    omega
  have binary : loss n 2 < 1 / (4*(c:ℝ)) := by
    unfold loss power
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast b
  change 1/(2*(c:ℝ)) ≤ _ at hm
  have halves : (1:ℝ)/(4*c) + 1/(4*c) = 1/(2*c) := by field_simp; ring
  linarith only [hm, upper, binary, halves]

#print axioms many_linear_components


private theorem square_tail (S : Finset ℕ) : ∀ Y : ℕ, 0 < Y → (∀ p ∈ S, Y < p) →
    (∑ p ∈ S, (1:ℝ)/(p:ℝ)^2) ≤ 1/(Y:ℝ) := by
  induction S using Finset.induction_on_min with
  | empty => intro Y hy _; simp
  | insert p S hmin ih =>
    intro Y hy hY
    have hp : Y < p := hY p (mem_insert_self ..)
    have hpos : 0 < p := by omega
    have htail := ih p hpos (fun q hq => hmin q hq)
    have hn : p ∉ S := fun h => (lt_irrefl _ (hmin p h))
    have hpr : (Y:ℝ)+1 ≤ p := by exact_mod_cast hp
    have hprpos : (0:ℝ) < p := by exact_mod_cast hpos
    have hyr : (0:ℝ) < Y := by exact_mod_cast hy
    rw [sum_insert hn]
    calc
      _ ≤ 1/(p:ℝ)^2+1/p := add_le_add_right htail _
      _ ≤ 1/Y := by
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_left hpr hprpos.le, hpr]

open Erdos1052SieveWorker in
/-- The complementary case needs no sieve for shifted primes. Bounding the
number of ordinary bases forces arbitrarily many bounded repeated prime
*powers*, with bounds independent of the other repeated bases and exponents. -/
theorem many_bounded_repeated (K M : ℕ) :
    ∃ A X : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → (ordinary n).card ≤ K →
      A ≤ n.factorization 2 →
      M < ((repeated n).filter (fun p => p^n.factorization p ≤ X)).card := by
  let c := gapDen (K+M)
  let Y := 16*c
  have cp : 0 < c := gapDen_pos (K+M)
  have yp : 0 < Y := by dsimp [Y]; omega
  have cr : (0:ℝ) < c := by exact_mod_cast cp
  have yr : (0:ℝ) < Y := by exact_mod_cast yp
  refine ⟨8*c,Y^2,?_⟩
  intro n hn hk ha
  let O := ordinary n
  let R := repeated n
  let S := O ∪ R.filter (fun p => power n p ≤ Y^2)
  let T := R.filter (fun p => Y^2 < power n p)
  by_contra! hsmall
  have sub : S ⊆ n.primeFactors := by
    intro p hp
    rcases mem_union.mp hp with ho | hl
    · exact (mem_erase.mp (mem_filter.mp ho).1).2
    · exact (mem_erase.mp (mem_filter.mp (mem_filter.mp hl).1).1).2
  have no2 : 2 ∉ S := by
    intro hp
    rcases mem_union.mp hp with ho | hl
    · exact (mem_erase.mp (mem_filter.mp ho).1).1 rfl
    · exact (mem_erase.mp (mem_filter.mp (mem_filter.mp hl).1).1).1 rfl
  have bound : S.card ≤ K+M := (card_union_le _ _).trans (Nat.add_le_add hk hsmall)
  have hm := omitted_mass hn sub no2 bound
  have cover : n.primeFactors \ S ⊆ insert 2 T := by
    intro p hp
    obtain ⟨hpf,hnS⟩ := mem_sdiff.mp hp
    by_cases h2 : p = 2
    · exact mem_insert.mpr (Or.inl h2)
    have hp' := Nat.prime_of_mem_primeFactors hpf
    have he := hp'.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpf)
    have es : 2 ≤ n.factorization p := by
      by_contra! he'
      exact hnS (mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h2,hpf⟩,by omega⟩))
    have hr : p ∈ R := mem_filter.mpr ⟨mem_erase.mpr ⟨h2,hpf⟩,
      (hp'.pow_dvd_iff_le_factorization hn.2.ne').mpr es⟩
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hr,by
      by_contra! hx
      exact hnS (mem_union_right _ (mem_filter.mpr ⟨hr,hx⟩))⟩))
  have sn := sum_le_sum_of_subset_of_nonneg (f := loss n) cover
    (fun i _ _ => by unfold loss; positivity)
  have no2tail : 2 ∉ T := fun h => (mem_erase.mp (mem_filter.mp (mem_filter.mp h).1).1).1 rfl
  rw [sum_insert no2tail] at sn
  let L := T.filter (· ≤ Y)
  let H := T.filter (fun p => ¬ p ≤ Y)
  have low : ∑ p ∈ L, loss n p ≤ 2/(Y:ℝ) := by
    have subL : L ⊆ range (Y+1) := fun p h => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
    have hc : L.card ≤ Y+1 := by simpa using card_le_card subL
    calc
      _ ≤ ∑ _p ∈ L, (1:ℝ)/(Y:ℝ)^2 := by
        apply sum_le_sum
        intro p hp
        have greater := (mem_filter.mp (mem_filter.mp hp).1).2
        unfold loss
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.le_succ_of_le (Nat.le_of_lt greater)
      _ = (L.card:ℝ)*(1/(Y:ℝ)^2) := by simp
      _ ≤ ((Y:ℝ)+1)*(1/(Y:ℝ)^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hc
      _ ≤ _ := by
        have : (1:ℝ) ≤ Y := by exact_mod_cast yp
        field_simp
        linarith
  have high : ∑ p ∈ H, loss n p ≤ 1/(Y:ℝ) := by
    apply le_trans _ (square_tail H Y yp (fun p hp => Nat.lt_of_not_ge (mem_filter.mp hp).2))
    apply sum_le_sum
    intro p hp
    have hr : p ∈ R := (mem_filter.mp (mem_filter.mp hp).1).1
    have pf := (mem_erase.mp (mem_filter.mp hr).1).2
    have pr := Nat.prime_of_mem_primeFactors pf
    have e := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp (mem_filter.mp hr).2
    have pp : (0:ℝ) < p := by exact_mod_cast pr.pos
    unfold loss power
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.le_succ_of_le (Nat.pow_le_pow_right pr.pos e)
  have binary : loss n 2 < 1/(8*(c:ℝ)) := by
    unfold loss power
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast (show 8*c < 2^n.factorization 2+1 by
      have := Nat.lt_two_pow_self (n := n.factorization 2)
      omega)
  have split : (∑ p ∈ L, loss n p) + (∑ p ∈ H, loss n p) = ∑ p ∈ T, loss n p :=
    sum_filter_add_sum_filter_not T _ _
  have slack : (1:ℝ)/(8*c) + 2/Y + 1/Y < 1/(2*c) := by
    dsimp [Y]
    push_cast
    field_simp
    nlinarith
  change 1/(2*(c:ℝ)) ≤ _ at hm
  linarith only [hm, sn, split, low, high, binary, slack]

#print axioms many_bounded_repeated

end Erdos1052Accumulation
