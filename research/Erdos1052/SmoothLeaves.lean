import Mathlib

/-! Reciprocal mass of the possible leaves in the forest of ordinary primes.
Only finite sums are used, so no convergence theorem on smooth numbers is required. -/
namespace Erdos1052Leaves
open Finset

def smooth (R : Finset ℕ) (u : ℕ) : Prop := ∀ q, q.Prime → q ∣ u → q ∈ R

private noncomputable def box (R : Finset ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (smooth R)

private theorem mem_box {R : Finset ℕ} {N u : ℕ} :
    u ∈ box R N ↔ 1 ≤ u ∧ u ≤ N ∧ smooth R u := by
  classical
  simp [box, and_assoc]

/-- The reciprocal mass of the positive nontrivial R-smooth integers in any
finite set is at most t/(1-t), t = sum_{q∈R} 1/q. -/
theorem smooth_mass {R F : Finset ℕ} (hs : ∀ u ∈ F, 1 < u ∧ smooth R u)
    (ht : (∑ q ∈ R, (1:ℝ)/q) < 1) :
    ∑ u ∈ F, (1:ℝ)/u ≤ (∑ q ∈ R, (1:ℝ)/q)/(1-∑ q ∈ R, (1:ℝ)/q) := by
  classical
  let N := (F.sum id)+1
  let B := box R N
  let A := B.erase 1
  let t := ∑ q ∈ R, (1:ℝ)/q
  let g := fun u : ℕ => (u.minFac, u/u.minFac)
  have one : 1 ∈ B := mem_box.mpr ⟨le_rfl,by dsimp [N]; omega,by
    intro q hp hd
    exact False.elim (hp.not_dvd_one hd)⟩
  have cover : F ⊆ A := by
    intro u hu
    obtain ⟨h1,hsm⟩ := hs u hu
    have bound : u ≤ F.sum id := by simpa using (single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hu)
    exact mem_erase.mpr ⟨h1.ne',mem_box.mpr ⟨h1.le,by dsimp [N]; omega,hsm⟩⟩
  have decode (u : ℕ) : (g u).1*(g u).2 = u :=
    Nat.mul_div_cancel' (Nat.minFac_dvd u)
  have inj : Set.InjOn g (↑A : Set ℕ) := by
    intro x hx y hy hxy
    simpa [decode] using congrArg (fun a : ℕ × ℕ => a.1*a.2) hxy
  have into : A.image g ⊆ R ×ˢ B := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨hne,hh⟩ := mem_erase.mp hu
    obtain ⟨hu1,huN,hsm⟩ := mem_box.mp hh
    have pr := Nat.minFac_prime hne
    have hq := Nat.minFac_dvd u
    have hu' : 0 < u/u.minFac := Nat.div_pos (Nat.le_of_dvd hu1 hq) pr.pos
    have d := Nat.div_dvd_of_dvd hq
    exact mem_product.mpr ⟨hsm _ pr hq, mem_box.mpr ⟨hu',(Nat.div_le_self ..).trans huN,
      fun q hqpr hd => hsm q hqpr (hd.trans d)⟩⟩
  let w := fun z : ℕ × ℕ => (1:ℝ)/z.1 * (1/z.2)
  have via : (∑ u ∈ A, (1:ℝ)/u) ≤ t * (∑ v ∈ B, (1:ℝ)/v) := by
    calc
      _ = ∑ z ∈ A.image g, w z := by
        rw [sum_image inj]
        refine sum_congr rfl (fun u hu => ?_)
        dsimp [w]
        rw [one_div_mul_one_div, ← Nat.cast_mul, decode]
      _ ≤ ∑ z ∈ R ×ˢ B, w z :=
        sum_le_sum_of_subset_of_nonneg into (fun _ _ _ => by dsimp [w]; positivity)
      _ = _ := by
        simp [sum_product, w, t, mul_sum, sum_mul]
        exact sum_comm
  have decomp : (∑ u ∈ A, (1:ℝ)/u) + 1 = ∑ u ∈ B, (1:ℝ)/u := by
    simpa [A] using sum_erase_add B (fun u => (1:ℝ)/u) one
  have p : 0 < 1-t := by dsimp [t]; linarith
  apply (sum_le_sum_of_subset_of_nonneg cover (fun i _ _ => by positivity)).trans
  change (∑ u ∈ A, (1:ℝ)/u) ≤ t/(1-t)
  apply (le_div_iff₀ p).2
  rw [← decomp] at via
  linarith only [show (∑ u ∈ A, (1:ℝ)/u)*(1-t) ≤ t by nlinarith only [via]]

#print axioms smooth_mass

theorem geom_mass (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (S : Finset ℕ) :
    ∀ k, (∀ j ∈ S, k ≤ j) → (∑ j ∈ S, r^j) ≤ r^k/(1-r) := by
  induction S using Finset.induction_on_min with
  | empty => intro k _; simp; positivity
  | insert p S hm ih =>
    intro k hk
    have small := hk p (mem_insert_self ..)
    have h := ih (p+1) (fun q hq => hm q hq)
    have hn : p ∉ S := fun h => lt_irrefl _ (hm p h)
    rw [sum_insert hn]
    calc
      _ ≤ r^p + r^(p+1)/(1-r) := add_le_add_right h _
      _ = r^p/(1-r) := by rw [pow_succ]; field_simp [sub_ne_zero.mpr h1.ne']; ring
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_of_le_one h0 h1.le small) (by linarith)

/-- If each leaf's odd part is nontrivial and has only factors from R, the
total loss over these leaves is bounded solely in terms of reciprocal mass
of R. The supplied decompositions need not be maximal 2-adic decompositions. -/
theorem smooth_leaf_loss {R L : Finset ℕ} (s u : ℕ → ℕ)
    (shape : ∀ p ∈ L, p+1 = 2^(s p)*u p)
    (cost : ∀ p ∈ L, 1 ≤ s p ∧ 1 < u p ∧ smooth R (u p))
    (ht : (∑ q ∈ R, (1:ℝ)/q) < 1) :
    ∑ p ∈ L, (2:ℝ)/(p+1) ≤ 2*(∑ q ∈ R, (1:ℝ)/q)/(1-∑ q ∈ R, (1:ℝ)/q) := by
  classical
  let a := fun p => (s p,u p)
  let U := L.image u
  let T := L.image s
  let w := fun z : ℕ × ℕ => 2*(1/2:ℝ)^z.1*(1/z.2)
  have inj : Set.InjOn a (↑L : Set ℕ) := by
    intro x hx y hy eq
    have h : 2^(s x)*u x = 2^(s y)*u y :=
      congrArg (fun z : ℕ × ℕ => 2^z.1*z.2) eq
    rw [← shape x hx, ← shape y hy] at h
    omega
  have into : L.image a ⊆ T ×ˢ U := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩
  have sumT : ∑ j ∈ T, (1/2:ℝ)^j ≤ 1 := by
    have g := geom_mass (1/2:ℝ) (by norm_num) (by norm_num) T 1 (fun j hj => by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
      exact (cost p hp).1)
    norm_num at g
    exact g
  have sumU := smooth_mass (R := R) (F := U) (fun j hj => by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact (cost p hp).2) ht
  have un : 0 ≤ ∑ v ∈ U, (1:ℝ)/v := sum_nonneg (fun v _ => by positivity)
  calc
    _ = ∑ z ∈ L.image a, w z := by
      rw [sum_image inj]
      refine sum_congr rfl (fun p hp => ?_)
      have sh : (p:ℝ)+1 = 2^s p * (u p:ℝ) := by exact_mod_cast shape p hp
      simp only [a,w,sh,div_pow,one_pow]
      ring
    _ ≤ ∑ z ∈ T ×ˢ U, w z :=
      sum_le_sum_of_subset_of_nonneg into (fun z _ _ => by dsimp [w]; positivity)
    _ = 2*(∑ j ∈ T, (1/2:ℝ)^j)*(∑ v ∈ U, (1:ℝ)/v) := by
      rw [sum_product]
      simp only [w, ← mul_sum, ← sum_mul]
    _ ≤ 2*1*(∑ v ∈ U, (1:ℝ)/v) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sumT (by norm_num)) un
    _ ≤ _ := by rw [mul_one,mul_div_assoc]; exact mul_le_mul_of_nonneg_left sumU (by norm_num)

#print axioms smooth_leaf_loss


/-- Mersenne leaves other than 3 have odd exponent at least three. Their
combined loss is at most one third, regardless of how many such primes exist. -/
theorem mersenne_leaf_loss {L : Finset ℕ} (k : ℕ → ℕ)
    (shape : ∀ p ∈ L, p+1 = 2^(2*k p+3)) :
    ∑ p ∈ L, (2:ℝ)/(p+1) ≤ 1/3 := by
  classical
  have inj : Set.InjOn k (↑L : Set ℕ) := by
    intro x hx y hy he
    have eq := shape x hx
    rw [he, ← shape y hy] at eq
    omega
  let T := L.image k
  have g := geom_mass (1/4:ℝ) (by norm_num) (by norm_num) T 0 (fun _ _ => Nat.zero_le _)
  norm_num at g
  have each p (hp : p ∈ L) : (2:ℝ)/(p+1) = (1/4:ℝ)*(1/4:ℝ)^(k p) := by
    have e : (p:ℝ)+1 = 2^(2*k p+3) := by exact_mod_cast shape p hp
    rw [e,pow_add,pow_mul,div_pow]
    norm_num
    ring
  calc
    _ = ∑ j ∈ T, (1/4:ℝ)*(1/4:ℝ)^j := by
      rw [sum_image inj]
      exact sum_congr rfl each
    _ = (1/4:ℝ)*∑ j ∈ T,(1/4:ℝ)^j := (mul_sum ..).symm
    _ ≤ _ := by linarith

#print axioms mersenne_leaf_loss

end Erdos1052Leaves
