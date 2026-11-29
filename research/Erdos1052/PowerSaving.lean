import Accumulation
import Mathlib.NumberTheory.Chebyshev

/-! A power saving in the scale at which a large unitary perfect number must
exhibit any specified number of different odd prime-power components. -/
namespace Erdos1052Accumulation
open Finset Filter
open scoped Nat.Prime

/-- Chebyshev's upper bound on dyadic shells. -/
theorem dyadic_prime_count : ∃ J : ℕ, ∀ j ≥ J,
    ((Nat.primeCounting (2^(j+1)):ℕ):ℝ) * (j+1) ≤ 6*(2:ℝ)^j := by
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (Chebyshev.eventually_primeCounting_le pos)
  obtain ⟨J,hJ⟩ := exists_nat_ge R
  refine ⟨J,?_⟩
  intro j hj
  have base : (j:ℝ) < (2:ℝ)^(j+1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := j+1) |> Nat.lt_trans (Nat.lt_succ_self _))
  have reached : R ≤ ((2^(j+1):ℕ):ℝ) := by
    push_cast
    exact (hJ.trans (by exact_mod_cast hj)).trans base.le
  have upper := hR _ reached
  rw [Nat.floor_natCast] at upper
  push_cast at upper
  have four : Real.log 4 = 2*Real.log 2 := by
    have h := Real.log_pow (2:ℝ) 2
    norm_num at h
    exact h
  rw [four,Real.log_pow] at upper
  push_cast at upper
  have jp : (0:ℝ) < j+1 := by positivity
  have mul := (le_div_iff₀ (mul_pos jp pos)).mp upper
  apply le_of_mul_le_mul_right (a := Real.log 2) _ pos
  rw [show (2:ℝ)^(j+1) = 2^j * 2 from pow_succ _ _] at mul
  linarith only [show (↑(Nat.primeCounting (2^(j+1))):ℝ)*(j+1)*Real.log 2 ≤
      6*(2:ℝ)^j*Real.log 2 by nlinarith only [mul]]

/-- Each true prime-power component has a different prime base, bounded by
the component itself. This converts a prime-count estimate into a bound for
a shell of component reciprocals, without a restriction on their exponents. -/
theorem component_shell {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (j : ℕ)
    (estimate : ((Nat.primeCounting (2^(j+1)):ℕ):ℝ) * (j+1) ≤ 6*(2:ℝ)^j) :
    (∑ p ∈ S.filter (fun p => Nat.log 2 (power n p) = j), loss n p) ≤ 6/(j+1:ℝ) := by
  let T := S.filter (fun p => Nat.log 2 (power n p) = j)
  have inside : T ⊆ Nat.primesLE (2^(j+1)) := by
    intro p hp
    obtain ⟨hs,hj⟩ := mem_filter.mp hp
    have hpf := hS hs
    have pr := Nat.prime_of_mem_primeFactors hpf
    have e := pr.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hpf).2.2
      (Nat.dvd_of_mem_primeFactors hpf)
    have hbase : p ≤ power n p := by
      simpa [power] using (Nat.pow_le_pow_right pr.pos (show 1 ≤ n.factorization p from e))
    have lim := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (power n p)
    rw [hj] at lim
    exact Nat.mem_primesLE.mpr ⟨hbase.trans lim.le,pr⟩
  have cardT : T.card ≤ Nat.primeCounting (2^(j+1)) := by
    simpa [Nat.primesLE_card_eq_primeCounting] using card_le_card inside
  have maxw {p : ℕ} (hp : p ∈ T) : loss n p ≤ 1/(2:ℝ)^j := by
    have hp' := Nat.prime_of_mem_primeFactors (hS (mem_filter.mp hp).1)
    have pos : 0 < power n p := pow_pos hp'.pos _
    have lb := Nat.pow_log_le_self 2 pos.ne'
    rw [(mem_filter.mp hp).2] at lb
    unfold loss
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.le_succ_of_le lb
  change (∑ p ∈ T, loss n p) ≤ _
  calc
    _ ≤ ∑ _p ∈ T, (1:ℝ)/(2:ℝ)^j := sum_le_sum (fun _ h => maxw h)
    _ = (T.card:ℝ)/(2:ℝ)^j := by simp [div_eq_mul_inv]
    _ ≤ (Nat.primeCounting (2^(j+1)):ℝ)/(2:ℝ)^j :=
      div_le_div_of_nonneg_right (by exact_mod_cast cardT) (by positivity)
    _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).2 estimate

#print axioms dyadic_prime_count
#print axioms component_shell

private theorem middle_shells {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors)
    {J L H : ℕ} (hJ : ∀ j ≥ J, ((Nat.primeCounting (2^(j+1)):ℕ):ℝ) * (j+1) ≤ 6*(2:ℝ)^j)
    (hl : J ≤ L) :
    (∑ p ∈ S.filter (fun p => L ≤ Nat.log 2 (power n p) ∧ Nat.log 2 (power n p) < H),
      loss n p) ≤ ((H-L:ℕ):ℝ)*(6/(L+1:ℝ)) := by
  let f := fun p => Nat.log 2 (power n p)
  let Q := S.filter (fun p => L ≤ f p ∧ f p < H)
  let bins := Q.image f
  have hb : bins ⊆ Ico L H := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact mem_Ico.mpr (mem_filter.mp hp).2
  have count : bins.card ≤ H-L := by simpa using card_le_card hb
  change (∑ p ∈ Q, loss n p) ≤ _
  calc
    _ = ∑ j ∈ bins, ∑ p ∈ Q.filter (fun p => f p = j), loss n p :=
      (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem f hp) (loss n)).symm
    _ ≤ ∑ _j ∈ bins, (6:ℝ)/(L+1) := by
      apply sum_le_sum
      intro j hj
      have lj := (mem_Ico.mp (hb hj)).1
      have shell := component_shell (show Q ⊆ n.primeFactors from (filter_subset _ _).trans hS) j
        (hJ j (hl.trans lj))
      apply shell.trans
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast Nat.add_le_add_right lj 1
    _ = (bins.card:ℝ)*(6/(L+1:ℝ)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

private theorem high_shells {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (H : ℕ) :
    (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => H ≤ Nat.log 2 (power n p)), loss n p) ≤
    ((n.factorization 2+1:ℕ):ℝ)/(2:ℝ)^H := by
  let O := n.primeFactors.erase 2
  let T := O.filter (fun p => H ≤ Nat.log 2 (power n p))
  have full : O.card ≤ n.factorization 2+1 := by
    have heq : O = n.primeFactors.filter (fun p => p ≠ 2) := by
      ext p
      simp only [O,mem_erase,mem_filter]
      tauto
    rw [heq]
    simpa [Nat.factorization_def _ Nat.prime_two] using
      OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
  have cnt : T.card ≤ n.factorization 2+1 := (card_le_card (filter_subset _ _)).trans full
  change (∑ p ∈ T, loss n p) ≤ _
  calc
    _ ≤ ∑ _p ∈ T, (1:ℝ)/(2:ℝ)^H := by
      apply sum_le_sum
      intro p hp
      have pf := (mem_erase.mp (mem_filter.mp hp).1).2
      have pp : 0 < power n p := pow_pos (Nat.prime_of_mem_primeFactors pf).pos _
      have h := Nat.pow_le_of_le_log pp.ne' (mem_filter.mp hp).2
      unfold loss
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.le_succ_of_le h
    _ = (T.card:ℝ)/(2:ℝ)^H := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast cnt) (by positivity)


/-- The M-th odd prime-power component, ordered by value, is at most a fixed
power of a+1 strictly smaller than one, once a = v₂(n) is sufficiently large.
All quantifiers are unconditional in the types and number of odd components. -/
theorem many_power_saving_components (M : ℕ) :
    ∃ d A : ℕ, 2 ≤ d ∧ ∀ n, Erdos1052.IsUnitaryPerfect n → A ≤ n.factorization 2 →
      M < ((n.primeFactors.erase 2).filter
        (fun p => (p^n.factorization p)^d ≤ (n.factorization 2+1)^(d-1))).card := by
  obtain ⟨J,hJ⟩ := dyadic_prime_count
  let c := gapDen M
  let d := 256*c
  let k := 16*c
  have cp : 0 < c := gapDen_pos M
  have dp : 2 ≤ d := by dsimp [d]; omega
  have kp : 16*c ≤ 2^k := (Nat.lt_two_pow_self (n := k)).le
  refine ⟨d,2^(d*(d+k+J+4)) + 8*c,dp,?_⟩
  intro n hn ha
  let a := n.factorization 2
  let B := a+1
  let m := Nat.log 2 B
  let t := m/d
  let L := (d-1)*t
  let H := m+k
  have bp : 0 < B := Nat.zero_lt_succ _
  have lim : 2^(d*(d+k+J+4)) ≤ B := by dsimp [B,a]; omega
  have ml : d*(d+k+J+4) ≤ m := Nat.le_log_of_pow_le (by decide) lim
  have tl : d+k+J+4 ≤ t := (Nat.le_div_iff_mul_le (by omega : 0 < d)).2
    (by simpa [Nat.mul_comm] using ml)
  have tp : 0 < t := by omega
  have splitm : m % d + d*t = m := Nat.mod_add_div m d
  have rem : m % d < d := Nat.mod_lt _ (by omega)
  have de : d-1+1 = d := by omega
  have ltpart : L+t = d*t := by dsimp [L]; rw [← Nat.add_one_mul, de]
  have low : J ≤ L := by
    have := Nat.mul_le_mul_right t (show 1 ≤ d-1 by omega)
    dsimp [L]
    omega
  have len : H-L ≤ 3*t := by dsimp [H]; omega
  have cap : 72*c*t ≤ L := by
    have z : 72*c ≤ d-1 := by dsimp [d]; omega
    exact Nat.mul_le_mul_right t z
  have exponent : L*d ≤ m*(d-1) := by
    have dt : d*t ≤ m := by omega
    calc
      L*d = (d*t)*(d-1) := by dsimp [L]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ dt
  let O := n.primeFactors.erase 2
  let f := fun p => Nat.log 2 (power n p)
  let S := O.filter (fun p => f p < L)
  let T := O.filter (fun p => L ≤ f p ∧ f p < H)
  let V := O.filter (fun p => H ≤ f p)
  have sub : S ⊆ (n.primeFactors.erase 2).filter
      (fun p => (p^n.factorization p)^d ≤ (n.factorization 2+1)^(d-1)) := by
    intro p hp
    obtain ⟨ho,hf⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨ho,?_⟩
    have hlt : power n p ≤ 2^L := by
      have z := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (power n p)
      apply z.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) _)
      change f p + 1 ≤ L
      omega
    calc
      _ ≤ (2^L)^d := Nat.pow_le_pow_left hlt _
      _ = 2^(L*d) := (pow_mul ..).symm
      _ ≤ 2^(m*(d-1)) := Nat.pow_le_pow_right (by decide) exponent
      _ = (2^m)^(d-1) := pow_mul ..
      _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self _ bp.ne') _
  by_contra! neg
  have hs : S.card ≤ M := (card_le_card sub).trans neg
  have gap := omitted_mass hn
    (show S ⊆ n.primeFactors from (filter_subset _ _).trans (erase_subset _ _))
    (show 2 ∉ S from fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl) hs
  have cover : n.primeFactors \ S ⊆ insert 2 (T ∪ V) := by
    intro p h
    obtain ⟨hp,hnS⟩ := mem_sdiff.mp h
    by_cases eq : p = 2
    · exact mem_insert.mpr (Or.inl eq)
    have o : p ∈ O := mem_erase.mpr ⟨eq,hp⟩
    have ll : L ≤ f p := by
      by_contra! hh
      exact hnS (mem_filter.mpr ⟨o,hh⟩)
    apply mem_insert_of_mem
    rcases lt_or_ge (f p) H with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨o,ll,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨o,h⟩)
  have sm := sum_le_sum_of_subset_of_nonneg (f := loss n) cover
    (fun p _ _ => by unfold loss; positivity)
  have no2 : 2 ∉ T ∪ V := by
    intro h
    rcases mem_union.mp h with h | h <;> exact (mem_erase.mp (mem_filter.mp h).1).1 rfl
  have dis : Disjoint T V := Finset.disjoint_left.mpr (fun p hT hV =>
    ((mem_filter.mp hT).2.2).not_ge (mem_filter.mp hV).2)
  rw [sum_insert no2, sum_union dis] at sm
  have mid := middle_shells (show O ⊆ n.primeFactors from erase_subset _ _) hJ (H := H) low
  have top := high_shells hn H
  change (∑ p ∈ T, loss n p) ≤ _ at mid
  change (∑ p ∈ V, loss n p) ≤ (B:ℝ)/(2:ℝ)^H at top
  have cr : (0:ℝ) < c := by exact_mod_cast cp
  have tr : (0:ℝ) < t := by exact_mod_cast tp
  have mr : ((H-L:ℕ):ℝ)*(6/(L+1:ℝ)) ≤ 1/(4*(c:ℝ)) := by
    have u : ((H-L:ℕ):ℝ) ≤ 3*t := by exact_mod_cast len
    have v : 72*(c:ℝ)*t ≤ L := by exact_mod_cast cap
    field_simp
    nlinarith only [v,mul_le_mul_of_nonneg_left u cr.le]
  have br : (B:ℝ)/(2:ℝ)^H ≤ 1/(8*(c:ℝ)) := by
    have hpow : B ≤ 2^m * 2 := by
      simpa [m,pow_succ] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B).le
    have combined : B*(8*c) ≤ 2^H := by
      dsimp [H]
      rw [pow_add]
      nlinarith only [Nat.mul_le_mul_right (8*c) hpow, Nat.mul_le_mul_left (2^m) kp]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    simpa only [one_mul] using (show (B:ℝ)*(8*c) ≤ (2:ℝ)^H by exact_mod_cast combined)
  have binary : loss n 2 < 1 / (8*(c:ℝ)) := by
    unfold loss power
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast (show 8*c < 2^n.factorization 2+1 by
      have h1 : 8*c ≤ n.factorization 2 := (Nat.le_add_left _ _).trans ha
      exact Nat.lt_succ_of_le (h1.trans (Nat.lt_two_pow_self (n := n.factorization 2)).le))
  change 1/(2*(c:ℝ)) ≤ _ at gap
  have add : (1:ℝ)/(8*c) + 1/(4*c) + 1/(8*c) = 1/(2*c) := by field_simp; ring
  linarith only [gap, sm, mid, top, mr, br, binary, add]

#print axioms many_power_saving_components

end Erdos1052Accumulation
