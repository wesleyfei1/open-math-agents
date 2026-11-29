import SmoothLeaves

/-! A terminal in the complement of an ordinary prefix may have both repeated
prime factors and free ordinary children in its shift. The latter contribute
a *single* factor at most the prefix abundance. -/
namespace Erdos1052Leaves
open Finset

theorem mixed_prefix_loss {R A L : Finset ℕ} (s u : ℕ → ℕ) (C : ℕ → Finset ℕ)
    (shape : ∀ p ∈ L, p+1 = 2^s p * u p * ∏ q ∈ C p, q)
    (cost : ∀ p ∈ L, 1 ≤ s p ∧ 1 < u p ∧ smooth R (u p) ∧ C p ⊆ A)
    (hA : (∏ p ∈ A, (1 + 1/(p:ℝ))) ≤ 2)
    (ht : (∑ r ∈ R, (1:ℝ)/r) < 1) :
    ∑ p ∈ L, (2:ℝ)/(p+1) ≤ 4*(∑ r ∈ R, (1:ℝ)/r)/(1-∑ r ∈ R, (1:ℝ)/r) := by
  classical
  let tag := fun p => (s p, u p, C p)
  let U := L.image u
  let T := L.image s
  let t := ∑ r ∈ R, (1:ℝ)/r
  let w := fun z : ℕ × ℕ × Finset ℕ =>
    2*(1/2:ℝ)^z.1 * ((1/(z.2.1:ℝ)) * ∏ q ∈ z.2.2, (1:ℝ)/q)
  have inj : Set.InjOn tag (↑L : Set ℕ) := by
    intro x hx y hy eq
    have h : 2^s x * u x * (∏ q ∈ C x,q) = 2^s y * u y * (∏ q ∈ C y,q) :=
      congrArg (fun z : ℕ × ℕ × Finset ℕ => 2^z.1 * z.2.1 * ∏ q ∈ z.2.2,q) eq
    rw [← shape x hx, ← shape y hy] at h
    omega
  have into : L.image tag ⊆ T ×ˢ (U ×ˢ A.powerset) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_product.mpr
      ⟨mem_image_of_mem _ hp, mem_powerset.mpr (cost p hp).2.2.2⟩⟩
  have sumT : ∑ j ∈ T, (1/2:ℝ)^j ≤ 1 := by
    have g := geom_mass (1/2:ℝ) (by norm_num) (by norm_num) T 1 (fun j hj => by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
      exact (cost p hp).1)
    norm_num at g
    exact g
  have sumU : (∑ v ∈ U, (1:ℝ)/v) ≤ t/(1-t) :=
    smooth_mass (R := R) (F := U) (fun v hv => by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      exact ⟨(cost p hp).2.1,(cost p hp).2.2.1⟩) ht
  have nnU : 0 ≤ ∑ v ∈ U, (1:ℝ)/v := sum_nonneg (fun _ _ => by positivity)
  have nnA : 0 ≤ ∏ p ∈ A, (1 + 1/(p:ℝ)) := prod_nonneg (fun _ _ => by positivity)
  have grid : (∑ z ∈ T ×ˢ (U ×ˢ A.powerset), w z) =
      2*(∑ j ∈ T,(1/2:ℝ)^j) * ((∑ v ∈ U,(1:ℝ)/v) * ∏ p ∈ A, (1+1/(p:ℝ))) := by
    simp only [sum_product, w, prod_one_add, ← mul_sum, ← sum_mul]
  calc
    _ = ∑ z ∈ L.image tag, w z := by
      rw [sum_image inj]
      refine sum_congr rfl (fun p hp => ?_)
      have sh : (p:ℝ)+1 = 2^s p * (u p:ℝ) * (∏ q ∈ C p,(q:ℝ)) := by
        have e := congrArg (fun v : ℕ => (v:ℝ)) (shape p hp)
        push_cast at e
        exact e
      change 2/((p:ℝ)+1) = 2*(1/2:ℝ)^(s p)*((1/(u p:ℝ))*∏ q ∈ C p, (1:ℝ)/q)
      rw [sh]
      simp only [div_eq_mul_inv, one_mul, prod_inv_distrib, mul_inv_rev, inv_pow]
      ring
    _ ≤ ∑ z ∈ T ×ˢ (U ×ˢ A.powerset), w z :=
      sum_le_sum_of_subset_of_nonneg into (fun z _ _ => by dsimp [w]; positivity)
    _ = _ := grid
    _ ≤ 2*1*((t/(1-t))*2) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left sumT (by norm_num))
        (mul_le_mul sumU hA nnA (nnU.trans sumU)) (mul_nonneg nnU nnA) (by norm_num)
    _ = _ := by dsimp [t]; ring

/-- Exact rational interface for the finite arithmetic certificate. -/
theorem mixed_prefix_loss_rat {R A L : Finset ℕ} (s u : ℕ → ℕ) (C : ℕ → Finset ℕ)
    (shape : ∀ p ∈ L, p+1 = 2^s p * u p * ∏ q ∈ C p, q)
    (cost : ∀ p ∈ L, 1 ≤ s p ∧ 1 < u p ∧ smooth R (u p) ∧ C p ⊆ A)
    (hA : (∏ p ∈ A, (1 + 1/(p:ℚ))) ≤ 2)
    (ht : (∑ r ∈ R, (1:ℚ)/r) < 1) :
    ∑ p ∈ L, (2:ℚ)/(p+1) ≤ 4*(∑ r ∈ R, (1:ℚ)/r)/(1-∑ r ∈ R, (1:ℚ)/r) := by
  rw [← Rat.cast_le (K := ℝ)] at hA ⊢
  rw [← Rat.cast_lt (K := ℝ)] at ht
  push_cast at hA ht ⊢
  exact mixed_prefix_loss s u C shape cost hA ht

#print axioms mixed_prefix_loss_rat

/-- Split a shifted value into its binary block, its repeated-prime part, and
a squarefree subproduct of the free ordinary primes. -/
theorem mixed_factorization {m : ℕ} (hm : m ≠ 0) (even : 2 ∣ m)
    {R A : Finset ℕ} (dis : Disjoint A R) (two : 2 ∉ R)
    (support : m.primeFactors ⊆ insert 2 (R ∪ A))
    (once : ∀ q ∈ A, m.factorization q ≤ 1)
    (mixed : ∃ q ∈ m.primeFactors, q ∈ R) :
    ∃ s u : ℕ, ∃ C : Finset ℕ, m = 2^s*u*∏ q ∈ C,q ∧
      1 ≤ s ∧ 1 < u ∧ smooth R u ∧ C ⊆ A := by
  classical
  let O := m.primeFactors.erase 2
  let C := O.filter (· ∈ A)
  let V := O \ C
  let u := ∏ q ∈ V, q^m.factorization q
  have hm2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,hm⟩
  have vc : V ⊆ R := by
    intro q hq
    obtain ⟨ho,hnot⟩ := mem_sdiff.mp hq
    obtain ⟨hn2,hpf⟩ := mem_erase.mp ho
    rcases mem_insert.mp (support hpf) with h | h
    · exact (hn2 h).elim
    rcases mem_union.mp h with hr | ha
    · exact hr
    · exact (hnot (mem_filter.mpr ⟨ho,ha⟩)).elim
  have cf : ∏ q ∈ C, q^m.factorization q = ∏ q ∈ C,q := by
    refine prod_congr rfl (fun q hq => ?_)
    obtain ⟨ho,ha⟩ := mem_filter.mp hq
    have hf := (mem_erase.mp ho).2
    have hp := Nat.prime_of_mem_primeFactors hf
    have he := hp.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hf)
    rw [show m.factorization q = 1 from Nat.le_antisymm (once q ha) he,pow_one]
  have split : (∏ q ∈ O, q^m.factorization q) = u * ∏ q ∈ C,q := by
    rw [← cf]
    exact (prod_sdiff (show C ⊆ O from filter_subset _ _) (f := fun q => q^m.factorization q)).symm
  have full := mul_prod_erase m.primeFactors (fun q => q^m.factorization q) hm2
  change 2^m.factorization 2 * (∏ q ∈ O,q^m.factorization q) = _ at full
  rw [split, ← Nat.prod_primeFactors_pow_factorization hm] at full
  have hpow (q : ℕ) (hq : q ∈ V) : 1 < q^m.factorization q := by
    have hf := (mem_erase.mp (mem_sdiff.mp hq).1).2
    have hp := Nat.prime_of_mem_primeFactors hf
    exact one_lt_pow₀ hp.one_lt (hp.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hf)).ne'
  have up : 1 < u := by
    obtain ⟨r,hpf,hr⟩ := mixed
    have h2 : r ≠ 2 := by rintro rfl; exact two hr
    have ha : r ∉ A := fun h => Finset.disjoint_left.mp dis h hr
    have rv : r ∈ V := mem_sdiff.mpr ⟨mem_erase.mpr ⟨h2,hpf⟩, fun h => ha (mem_filter.mp h).2⟩
    have upos : 0 < u := prod_pos (fun q hq => zero_lt_one.trans (hpow q hq))
    have dr : r^m.factorization r ∣ u := dvd_prod_of_mem _ rv
    exact (hpow r rv).trans_le (Nat.le_of_dvd upos dr)
  have smoothU : smooth R u := by
    intro r hr hd
    obtain ⟨q,hq,hdiv⟩ := (hr.prime.dvd_finsetProd_iff (fun q => q^m.factorization q)).mp hd
    have hp := Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_sdiff.mp hq).1).2
    have equ := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hdiv)
    exact equ ▸ vc hq
  exact ⟨m.factorization 2,u,C,by simpa [mul_assoc] using full.symm,
    Nat.prime_two.factorization_pos_of_dvd hm even,up,smoothU,
    fun q hq => (mem_filter.mp hq).2⟩

#print axioms mixed_factorization

end Erdos1052Leaves
