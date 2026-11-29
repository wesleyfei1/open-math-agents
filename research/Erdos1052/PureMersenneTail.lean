import PureArithmetic

/-! The dyadic part of the finite ordinary-prefix certificate. -/
namespace Erdos1052Pure

open Finset

private theorem half_pow_sum_le_two (S : Finset ℕ) :
    (∑ e ∈ S, (1/2:ℚ)^e) ≤ 2 := by
  obtain ⟨k, hk⟩ := exists_nat_subset_range S
  have hgeom := geom_sum_mul (1/2:ℚ) k
  have hnon := pow_nonneg (by norm_num : (0:ℚ) ≤ 1/2) k
  calc
    _ ≤ ∑ e ∈ range k, (1/2:ℚ)^e :=
      sum_le_sum_of_subset_of_nonneg hk (fun _ _ _ => by positivity)
    _ ≤ _ := by linarith only [hgeom, hnon]

private theorem far_mersenne_loss_le (M : Finset ℕ)
    (hM : ∀ p ∈ M, leafLimit < p ∧ ∃ e : ℕ, p+1 = 2^e) :
    (∑ p ∈ M, 2 / ((p:ℚ)+1)) ≤ 1 / (2:ℚ)^45 := by
  let exponent (p : ℕ) := (p+1).log2 - 47
  have he (p : ℕ) (hp : p ∈ M) : p+1 = 2^(47+exponent p) := by
    obtain ⟨hfar, e, hpow⟩ := hM p hp
    have he : 47 ≤ e := by
      by_contra! h
      have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ 46 by omega)
      norm_num [leafLimit] at hle hfar
      omega
    have hlog : (p+1).log2 = e := by rw [hpow, Nat.log2_two_pow]
    have h : 47+exponent p = e := by dsimp [exponent]; omega
    rw [h]
    exact hpow
  have hinj : Set.InjOn exponent (M : Set ℕ) := by
    intro p hp q hq h
    have hp' := he p hp
    rw [h, ← he q hq] at hp'
    omega
  have hrewrite : (∑ p ∈ M, 2 / ((p:ℚ)+1)) =
      (1/(2:ℚ)^46) * ∑ k ∈ M.image exponent, (1/2:ℚ)^k := by
    rw [sum_image hinj, mul_sum]
    apply sum_congr rfl
    intro p hp
    have hcast : (p:ℚ)+1 = (2:ℚ)^(47+exponent p) := by exact_mod_cast he p hp
    rw [hcast, pow_add, div_pow, one_pow]
    norm_num
    ring
  rw [hrewrite]
  exact (mul_le_mul_of_nonneg_left (half_pow_sum_le_two _) (by positivity)).trans_eq
    (by norm_num)

/-- All pure Mersenne terminals above the prefix are covered by the listed
candidates through the certificate limit and the dyadic geometric tail. -/
theorem mersenne_loss_le_cap (D : ℕ → ℕ) (B : ℕ) (M : Finset ℕ)
    (hM : ∀ p ∈ M, p.Prime ∧ B < p ∧ ∃ e : ℕ, p+1 = 2^e) :
    (∑ p ∈ M, 2 / ((p:ℚ)+1)) ≤ mersenneCap D B := by
  let L := M.filter (· ≤ leafLimit)
  let H := M.filter (leafLimit < ·)
  have hL : L ⊆ (candidates D B []).toFinset := by
    intro p hp
    obtain ⟨hm, hL⟩ := mem_filter.mp hp
    obtain ⟨hpr, hB, e, he⟩ := hM p hm
    have epos : 1 ≤ e := by
      by_contra! h
      have eq : e = 0 := by omega
      rw [eq, pow_zero] at he
      have := hpr.two_le
      omega
    exact List.mem_toFinset.mpr
      (mem_candidates hpr hB hL (by simp) epos (by simpa using he))
  have hsmall : (∑ p ∈ L, 2 / ((p:ℚ)+1)) ≤ mersenneHead D B :=
    sum_le_sum_of_subset_of_nonneg hL (fun _ _ _ => by positivity)
  have hlarge := far_mersenne_loss_le H (fun p hp => by
    obtain ⟨hm, hlt⟩ := mem_filter.mp hp
    exact ⟨hlt, (hM p hm).2.2⟩)
  have heq : (∑ p ∈ L, 2 / ((p:ℚ)+1)) + (∑ p ∈ H, 2 / ((p:ℚ)+1)) =
      ∑ p ∈ M, 2 / ((p:ℚ)+1) := by
    simp only [L, H, ← not_le, sum_filter_add_sum_filter_not]
  unfold mersenneCap
  linarith only [hsmall, hlarge, heq]

#print axioms mersenne_loss_le_cap

end Erdos1052Pure
