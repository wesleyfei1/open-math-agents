import TwoAnchorMass
import ImprovedWeights

/-! Finite exponent boxes for ordinary terminals on any specified set of
repeated bases. The hypotheses concern only finite sets. -/
namespace Erdos1052LeafWeights

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_primeFactors_pow_self)

def eulerFactor (q : ℕ) : ℚ := (q:ℚ)/((q:ℚ)-1)

def boxTail (A : Finset ℕ) : ℚ :=
  (2/(2:ℚ)^8 + ∑ q ∈ A, (2:ℚ)/(q:ℚ)^4) * ∏ q ∈ A, eulerFactor q

theorem improvedTerminalFactor_ge (p : ℕ) : terminalFactor p ≤ improvedTerminalFactor p := by
  by_cases h : p=7
  · subst p
    norm_num [terminalFactor,improvedTerminalFactor]
  · simp [improvedTerminalFactor,h]

theorem shift_factorization_of_supported {p : ℕ} (A : Finset ℕ) (h2 : 2 ∉ A)
    (hsub : (p+1).primeFactors ⊆ insert 2 A) :
    p+1 = 2^(p+1).factorization 2 * ∏ q ∈ A, q^(p+1).factorization q := by
  have h : (∏ q ∈ insert 2 A, q^(p+1).factorization q) = p+1 := by
    rw [← prod_subset hsub (f := fun q => q^(p+1).factorization q)
      (fun q _ hq => by
        have hz : (p+1).factorization q = 0 := Finsupp.notMem_support_iff.mp
          (by simpa [Nat.support_factorization] using hq)
        simp [hz])]
    exact prod_primeFactors_pow_self (by omega)
  rw [prod_insert h2] at h
  exact h.symm

/-- Divisor families cover the tail. Multiple memberships are allowed and
only increase the sum used as an upper bound. -/
private theorem divisibility_cover_loss (B D U : Finset ℕ)
    (hB : ∀ q ∈ B, q.Prime) (hd : ∀ d ∈ D, 0 < d)
    (hU : ∀ p ∈ U, (p+1).primeFactors ⊆ B ∧ ∃ d ∈ D, d ∣ p+1) :
    (∑ p ∈ U, (2:ℚ)/((p:ℚ)+1)) ≤
      (∑ d ∈ D, (2:ℚ)/d) * ∏ q ∈ B, eulerFactor q := by
  classical
  let z (p : ℕ) := (2:ℚ)/((p:ℚ)+1)
  have hnonneg (p : ℕ) : 0 ≤ z p := by dsimp [z]; positivity
  calc
    _ ≤ ∑ p ∈ U, ∑ d ∈ D, if d ∣ p+1 then z p else 0 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨d,hm,hdiv⟩ := (hU p hp).2
      have h := single_le_sum (s := D) (f := fun d => if d ∣ p+1 then z p else 0)
        (fun q _ => by split <;> simp [hnonneg]) hm
      simpa only [if_pos hdiv] using h
    _ = ∑ d ∈ D, ∑ p ∈ U.filter (fun p => d ∣ p+1), z p := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ d ∈ D, ((2:ℚ)/d) * ∏ q ∈ B, eulerFactor q := by
      apply sum_le_sum
      intro d hd'
      apply smooth_terminal_loss_of_divisibility B _ d (hd d hd') hB
      intro p hp
      obtain ⟨hp',hdiv⟩ := mem_filter.mp hp
      exact ⟨hdiv,(hU p hp').1⟩
    _ = _ := by rw [sum_mul]

theorem improved_product_ge_from_outside_loss (L H : Finset ℕ) (u : ℚ)
    (hL : ∀ p ∈ L, 1 ≤ p) (hH : ∀ p ∈ H, 1 ≤ p)
    (hLoss : (∑ p ∈ L \ H, 2/((p:ℚ)+1)) ≤ u) :
    (∏ p ∈ H, improvedTerminalFactor p)*(1-u) ≤ ∏ p ∈ L, improvedTerminalFactor p := by
  let U := L \ H
  have hU : 1-u ≤ ∏ p ∈ U, improvedTerminalFactor p := by
    have hh := terminal_deficit U (fun p hp => hL p (mem_sdiff.mp hp).1)
    unfold terminalLoss at hh
    have h := prod_le_prod (s := U) (f := terminalFactor) (g := improvedTerminalFactor)
      (fun p hp => by
        have hh : (1:ℚ) ≤ p := by exact_mod_cast hL p (mem_sdiff.mp hp).1
        unfold terminalFactor
        positivity) (fun p _ => improvedTerminalFactor_ge p)
    linarith only [hh,h,hLoss]
  have hHprod : (∏ p ∈ H, improvedTerminalFactor p) ≤
      ∏ p ∈ L∩H, improvedTerminalFactor p :=
    prod_le_prod_of_subset_of_le_one inter_subset_right
      (fun p hp => improvedTerminalFactor_nonneg (hH p hp))
      (fun p _ _ => improvedTerminalFactor_le_one p)
  calc
    _ ≤ (∏ p ∈ H, improvedTerminalFactor p)*∏ p ∈ U, improvedTerminalFactor p :=
      mul_le_mul_of_nonneg_left hU (prod_nonneg (fun p hp => improvedTerminalFactor_nonneg (hH p hp)))
    _ ≤ (∏ p ∈ L∩H, improvedTerminalFactor p)*∏ p ∈ U, improvedTerminalFactor p :=
      mul_le_mul_of_nonneg_right hHprod
        (prod_nonneg (fun p hp => improvedTerminalFactor_nonneg (hL p (mem_sdiff.mp hp).1)))
    _ = _ := by
      have hdis : Disjoint (L∩H) U := disjoint_left.mpr (fun p hp hu =>
        (mem_sdiff.mp hu).2 (mem_inter.mp hp).2)
      rw [← prod_union hdis, union_comm, sdiff_union_inter]

/-- The finite head contains the terminals whose binary exponent is at
most eight and all other exponents are at most three. -/
theorem improved_product_ge_of_box (A L H : Finset ℕ)
    (hA : ∀ r ∈ A, r.Prime ∧ 5 ≤ r)
    (hL : ∀ p ∈ L, 1 ≤ p ∧ Odd p ∧ (p+1).primeFactors ⊆ insert 2 A)
    (hH : ∀ p ∈ H, 1 ≤ p)
    (hhead : ∀ p ∈ L, (p+1).factorization 2 ≤ 8 →
      (∀ r ∈ A, (p+1).factorization r ≤ 3) → p ∈ H) :
    (∏ p ∈ H, improvedTerminalFactor p)*(1-boxTail A) ≤
      ∏ p ∈ L, improvedTerminalFactor p := by
  let V := A.image (fun r => 2*r^4)
  let D := insert (2^9) V
  let B := insert 2 A
  let U := L \ H
  have h2 : 2 ∉ A := fun h => by have := (hA 2 h).2; omega
  have hb (q : ℕ) (hq : q ∈ B) : q.Prime := by
    rcases mem_insert.mp hq with rfl|h
    · exact Nat.prime_two
    · exact (hA q h).1
  have hd (d : ℕ) (hm : d ∈ D) : 0 < d := by
    rcases mem_insert.mp hm with rfl|hm
    · norm_num
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp hm
      have := (hA r hr).1.pos
      positivity
  have hn : (2:ℕ)^9 ∉ V := by
    intro h
    obtain ⟨r,hr,hpow⟩ := mem_image.mp h
    have h := Nat.pow_le_pow_left (hA r hr).2 4
    omega
  have hinj : Set.InjOn (fun r : ℕ => 2*r^4) ↑A := by
    intro r hr s hs he
    change 2*r^4 = 2*s^4 at he
    have eq : r^4 = s^4 := by omega
    exact (Nat.pow_left_inj (by decide : 4 ≠ 0)).mp eq
  have hcov (p : ℕ) (hp : p ∈ U) :
      (p+1).primeFactors ⊆ B ∧ ∃ d ∈ D, d ∣ p+1 := by
    obtain ⟨hpL,hpH⟩ := mem_sdiff.mp hp
    obtain ⟨_,hodd, hsub⟩ := hL p hpL
    refine ⟨hsub,?_⟩
    by_cases he : 9 ≤ (p+1).factorization 2
    · exact ⟨2^9,mem_insert_self ..,
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mpr he⟩
    · by_contra! hz
      apply hpH (hhead p hpL (by omega) ?_)
      intro r hr
      by_contra! h
      have h5 := (hA r hr).2
      have hc : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd =>
        (by omega : r ≠ 2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hA r hr).1).mp hd).symm)
      have hrdiv := ((hA r hr).1.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mpr h
      have hm : 2*r^4 ∈ D := mem_insert_of_mem (mem_image_of_mem _ hr)
      exact hz _ hm ((hc.pow_right 4).mul_dvd_of_dvd_of_dvd
        (even_iff_two_dvd.mp hodd.add_one) hrdiv)
  have h := divisibility_cover_loss B D U hb hd hcov
  have hCoeff : (∑ d ∈ D, (2:ℚ)/d) * (∏ q ∈ B, eulerFactor q) = boxTail A := by
    rw [show D = insert (2^9) V from rfl, sum_insert hn, show V = A.image _ from rfl, sum_image hinj,
      show B = insert 2 A from rfl, prod_insert h2]
    unfold boxTail
    have hEq : ∀ q ∈ A, (2:ℚ)/((2*q^4:ℕ):ℚ) = (1:ℚ)/(q:ℚ)^4 := by
      intro q hq
      have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast (hA q hq).1.ne_zero
      push_cast
      field_simp
    rw [sum_congr rfl hEq]
    rw [show eulerFactor 2 = 2 by norm_num [eulerFactor], ← mul_assoc, add_mul, sum_mul]
    congr 1
    rw [show (2:ℚ)/↑((2:ℕ)^9)*2 = 2/(2:ℚ)^8 by norm_num]
    congr 1
    apply sum_congr rfl
    intro q hq
    ring
  rw [hCoeff] at h
  exact improved_product_ge_from_outside_loss L H (boxTail A) (fun p hp => (hL p hp).1) hH h

#print axioms improved_product_ge_of_box

end Erdos1052LeafWeights
