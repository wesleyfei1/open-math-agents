import Mathlib

/-! A finite geometric bound on losses from non-Mersenne leaves whose odd
prime factors after adding one belong to a fixed set. -/
namespace Erdos1052Leaf

open Finset

private def words (R : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => (R ×ˢ words R k).image (fun x => x.1 :: x.2)

private theorem mem_words {R : Finset ℕ} {w : List ℕ} {k : ℕ} :
    w ∈ words R k ↔ w.length = k ∧ ∀ p ∈ w, p ∈ R := by
  induction k generalizing w with
  | zero => cases w <;> simp [words]
  | succ k ih => cases w <;> simp [words, ih, Prod.exists, and_assoc, and_left_comm]

private def weight (w : List ℕ) : ℚ := 1/(w.prod : ℚ)

private theorem weight_nonneg (w : List ℕ) : 0 ≤ weight w := by unfold weight; positivity

private theorem weight_cons (p : ℕ) (w : List ℕ) :
    weight (p::w) = (1/(p:ℚ))*weight w := by
  simp [weight, one_div, mul_comm]

private theorem sum_words (R : Finset ℕ) (k : ℕ) :
    (∑ w ∈ words R k, weight w) = (∑ p ∈ R, (1:ℚ)/p)^k := by
  induction k with
  | zero => simp [words, weight]
  | succ k ih =>
    rw [words, sum_image (fun a _ b _ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2),
      sum_product]
    simp_rw [weight_cons, ← mul_sum, ih]
    rw [← sum_mul, pow_succ']

private theorem sum_geometric_le {r : ℚ} (hr : 0 ≤ r) (hlt : r < 1) (k : ℕ) :
    (∑ j ∈ range k, r^j) ≤ 1/(1-r) := by
  have he : (∑ j ∈ range k, r^j) * (1-r) = 1-r^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, add_mul, ih, pow_succ]
      ring
  apply (le_div_iff₀ (sub_pos.mpr hlt)).mpr
  rw [he]
  exact sub_le_self _ (pow_nonneg hr _)

private theorem split_twos (l : List ℕ) :
    l.prod = 2^(l.count 2) * (l.filter (· ≠ 2)).prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    by_cases e : p = 2
    · subst p
      simp [ih, pow_succ']
      ring
    · simp [ih, e, mul_left_comm]

/-- An odd leaf with an odd factor in its shift is encoded by a positive power
of 2 and a nonempty word of odd prime factors. Enlarging to all words gives
the product of two finite geometric sums. -/
theorem smooth_leaf_loss_le (R L : Finset ℕ)
    (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2)
    (hL : ∀ p ∈ L, Odd p ∧ (p+1).primeFactors ⊆ insert 2 R ∧
      ∃ r ∈ R, r ∣ p+1)
    (ht : (∑ r ∈ R, (1:ℚ)/r) < 1) :
    (∑ p ∈ L, (2:ℚ)/((p:ℚ)+1)) ≤
      2 * (∑ r ∈ R, (1:ℚ)/r) / (1 - ∑ r ∈ R, (1:ℚ)/r) := by
  let t := ∑ r ∈ R, (1:ℚ)/r
  let e (p : ℕ) := (p+1).primeFactorsList.count 2
  let oddFactors (p : ℕ) := (p+1).primeFactorsList.filter (· ≠ 2)
  let k := L.sup (fun p => e p + (oddFactors p).length)
  let W := (range k).biUnion (fun j => words R (j+1))
  let encode (p : ℕ) : ℕ × List ℕ := (e p-1, oddFactors p)
  let w (x : ℕ × List ℕ) := (1/2:ℚ)^x.1 * weight x.2
  have ht0 : 0 ≤ t := sum_nonneg (fun p _ => by positivity)
  have heq (p : ℕ) : p+1 = 2^e p * (oddFactors p).prod :=
    (Nat.prod_primeFactorsList (by omega : p+1 ≠ 0)).symm.trans (split_twos _)
  have hepos (p : ℕ) (hp : p ∈ L) : 0 < e p := by
    have hd : 2 ∣ p+1 := even_iff_two_dvd.mp (hL p hp).1.add_one
    apply List.count_pos_iff.mpr
    exact (Nat.mem_primeFactorsList_iff_dvd (by omega : p+1 ≠ 0) Nat.prime_two).mpr hd
  have hlpos (p : ℕ) (hp : p ∈ L) : 0 < (oddFactors p).length := by
    obtain ⟨r, hr, hd⟩ := (hL p hp).2.2
    have h := (Nat.mem_primeFactorsList_iff_dvd (by omega : p+1 ≠ 0) (hR r hr).1).mpr hd
    have hm : r ∈ oddFactors p := List.mem_filter.mpr ⟨h, by simpa using (hR r hr).2⟩
    exact List.length_pos_of_mem hm
  have hwR (p : ℕ) (hp : p ∈ L) : ∀ a ∈ oddFactors p, a ∈ R := by
    intro a ha
    obtain ⟨hab, hne⟩ := List.mem_filter.mp ha
    have hm := (hL p hp).2.1 (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hab)
    exact (mem_insert.mp hm).resolve_left (by simpa using hne)
  have hmem (p : ℕ) (hp : p ∈ L) : encode p ∈ (range k ×ˢ W) := by
    have hk : e p + (oddFactors p).length ≤ k :=
      le_sup (f := fun p => e p + (oddFactors p).length) hp
    have he := hepos p hp
    have hl := hlpos p hp
    apply mem_product.mpr
    refine ⟨mem_range.mpr (by dsimp [encode]; omega), mem_biUnion.mpr ?_⟩
    exact ⟨(oddFactors p).length-1, mem_range.mpr (by omega),
      mem_words.mpr ⟨by change (oddFactors p).length = (oddFactors p).length - 1 + 1; omega, hwR p hp⟩⟩
  have hinj : (L : Set ℕ).InjOn encode := by
    intro p hp q hq h
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    change e p-1 = e q-1 at e1
    change oddFactors p = oddFactors q at e2
    have ee : e p = e q := by
      have h₁ := hepos p hp
      have h₂ := hepos q hq
      omega
    have h₁ := heq p
    rw [ee, e2, ← heq q] at h₁
    omega
  have hweight (p : ℕ) (hp : p ∈ L) : w (encode p) = (2:ℚ)/((p:ℚ)+1) := by
    have hP : (p:ℚ)+1 = (2:ℚ)^e p * ((oddFactors p).prod:ℚ) := by exact_mod_cast heq p
    have hnz : ((oddFactors p).prod:ℚ) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hP
      exact (show 0 < (p:ℚ)+1 by positivity).ne' hP
    have he : e p = e p - 1 + 1 := by have := hepos p hp; omega
    have hpowe : (2:ℚ)^e p = (2:ℚ)^(e p-1)*2 := by
      conv_lhs => rw [he, pow_succ]
    dsimp [w, encode, weight]
    rw [hP, hpowe, div_pow, one_pow]
    field_simp
  have hn (x : ℕ × List ℕ) : 0 ≤ w x := mul_nonneg (by positivity) (weight_nonneg x.2)
  have hW : (∑ l ∈ W, weight l) = ∑ j ∈ range k, t^(j+1) := by
    unfold W
    rw [sum_biUnion]
    · apply sum_congr rfl
      intro j _
      exact sum_words R (j+1)
    · intro a _ b _ hab
      apply disjoint_left.mpr
      intro l ha hb
      exact hab (by have e1 := (mem_words.mp ha).1; have e2 := (mem_words.mp hb).1; omega)
  have hWle : (∑ l ∈ W, weight l) ≤ t/(1-t) := by
    rw [hW]
    simp_rw [pow_succ, ← sum_mul]
    exact (mul_le_mul_of_nonneg_right (sum_geometric_le ht0 ht k) ht0).trans_eq (by ring)
  have hg : (∑ j ∈ range k, (1/2:ℚ)^j) ≤ 2 :=
    (sum_geometric_le (by norm_num) (by norm_num) k).trans_eq (by norm_num)
  calc
    _ = ∑ p ∈ L, w (encode p) := sum_congr rfl (fun p hp => (hweight p hp).symm)
    _ = ∑ x ∈ L.image encode, w x := (sum_image (fun p hp q hq h => hinj hp hq h)).symm
    _ ≤ ∑ x ∈ (range k ×ˢ W), w x :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmem) (fun x _ _ => hn x)
    _ = (∑ j ∈ range k, (1/2:ℚ)^j) * ∑ l ∈ W, weight l := by
      rw [sum_product]
      simp_rw [w, ← mul_sum]
      rw [← sum_mul]
    _ ≤ 2 * (t/(1-t)) := mul_le_mul hg hWle (sum_nonneg (fun p _ => weight_nonneg p)) (by norm_num)
    _ = _ := by change 2 * (t/(1-t)) = 2*t/(1-t); ring

theorem smooth_leaf_loss_le_two_div_sixty_three (R L : Finset ℕ)
    (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2)
    (hL : ∀ p ∈ L, Odd p ∧ (p+1).primeFactors ⊆ insert 2 R ∧ ∃ r ∈ R, r ∣ p+1)
    (ht : (∑ r ∈ R, (1:ℚ)/r) ≤ 1/64) :
    (∑ p ∈ L, (2:ℚ)/((p:ℚ)+1)) ≤ 2/63 := by
  let t := ∑ r ∈ R, (1:ℚ)/r
  have ht1 : t < 1 := by change t ≤ 1/64 at ht; linarith
  apply (smooth_leaf_loss_le R L hR hL ht1).trans
  change (2:ℚ)*t/(1-t) ≤ 2/63
  apply (div_le_iff₀ (sub_pos.mpr ht1)).mpr
  change t ≤ 1/64 at ht
  linarith

#print axioms smooth_leaf_loss_le
#print axioms smooth_leaf_loss_le_two_div_sixty_three

end Erdos1052Leaf
