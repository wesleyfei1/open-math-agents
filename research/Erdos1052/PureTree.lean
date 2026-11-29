import PureArithmetic

/-! Soundness of an arithmetic tree excluding compatible ordinary prefixes. -/

namespace Erdos1052Pure

open Finset

def headOrdinary (P : Finset ℕ) (B : ℕ) : Finset ℕ := P.filter (· ≤ B)

noncomputable def freeOrdinary (P : Finset ℕ) (B : ℕ) : Finset ℕ := by
  classical
  exact (headOrdinary P B).filter (fun q => ¬ ∃ p ∈ headOrdinary P B, q ∣ p+1)

theorem mem_freeOrdinary {P : Finset ℕ} {B q : ℕ} :
    q ∈ freeOrdinary P B ↔ q ∈ headOrdinary P B ∧
      ∀ p ∈ headOrdinary P B, ¬ q ∣ p+1 := by
  classical
  simp [freeOrdinary]

def headProduct (P : Finset ℕ) (B : ℕ) : ℚ :=
  ∏ p ∈ headOrdinary P B, (1 + 1/(p:ℚ))

def afterCandidate (F : List ℕ) (p : ℕ) : List ℕ :=
  (F.filter (fun q => decide (¬ q ∣ p+1))) ++ [p]

def OddPrimes (P : Finset ℕ) : Prop := ∀ p ∈ P, p.Prime ∧ p ≠ 2

def NoEarlier (P : Finset ℕ) (B p : ℕ) : Prop :=
  ∀ q ∈ P, B < q → q < p → False

/-- Arithmetic decomposition of the next actual ordinary factor. -/
def PrefixShape (P : Finset ℕ) : Prop :=
  ∀ B p, B < p → p ≤ prefixCutoff → p ∈ P → NoEarlier P B p →
    ∀ F : List ℕ, F.Nodup → F.toFinset = freeOrdinary P B →
      ∃ (C : List ℕ) (e : ℕ), List.Sublist C F ∧ 0 < C.prod ∧
        1 ≤ e ∧ p+1 = 2^e * C.prod

def UpperHead (P : Finset ℕ) : Prop :=
  ∀ B ≤ prefixCutoff, headProduct P B ≤ 2

def LowerHead (D : ℕ → ℕ) (P : Finset ℕ) : Prop :=
  ∀ B ≤ prefixCutoff, ∀ (F : List ℕ), F.Nodup → F.toFinset = freeOrdinary P B →
    1 - headProduct P B / 2 < outsideCap D B F + margin

theorem before_exclude {P : Finset ℕ} {B p : ℕ} (hBp : B < p)
    (hn : NoEarlier P B p) (hp : p ∉ P) :
    headOrdinary P p = headOrdinary P B := by
  ext q
  simp only [headOrdinary, mem_filter]
  constructor
  · rintro ⟨hq,hqp⟩
    refine ⟨hq,?_⟩
    by_contra! hBq
    rcases lt_or_eq_of_le hqp with hlt | rfl
    · exact hn q hq hBq hlt
    · exact hp hq
  · exact fun h => ⟨h.1, h.2.trans hBp.le⟩

theorem before_include {P : Finset ℕ} {B p : ℕ} (hBp : B < p)
    (hn : NoEarlier P B p) (hp : p ∈ P) :
    headOrdinary P p = insert p (headOrdinary P B) := by
  ext q
  simp only [headOrdinary, mem_filter, mem_insert]
  constructor
  · rintro ⟨hq,hqp⟩
    rcases lt_or_eq_of_le hqp with hlt | hEq
    · exact Or.inr ⟨hq, by by_contra! hBq; exact hn q hq hBq hlt⟩
    · exact Or.inl hEq
  · rintro (rfl | ⟨hq,hqB⟩)
    · exact ⟨hp, le_rfl⟩
    · exact ⟨hq,hqB.trans hBp.le⟩

theorem free_exclude {P : Finset ℕ} {B p : ℕ} (hBp : B < p)
    (hn : NoEarlier P B p) (hp : p ∉ P) :
    freeOrdinary P p = freeOrdinary P B := by
  ext q
  simp only [mem_freeOrdinary, before_exclude hBp hn hp]

theorem free_include {P : Finset ℕ} {B p : ℕ} (hOdd : OddPrimes P) (hBp : B < p)
    (hn : NoEarlier P B p) (hp : p ∈ P) :
    freeOrdinary P p = insert p ((freeOrdinary P B).filter (fun q => ¬ q ∣ p+1)) := by
  have hpOdd := (hOdd p hp).1.odd_of_ne_two (hOdd p hp).2
  have hNoSelf : ¬ p ∣ p+1 := by
    intro hd
    have h := Nat.dvd_sub hd (dvd_refl p)
    have hs : p+1-p = 1 := by omega
    exact (hOdd p hp).1.ne_one (Nat.dvd_one.mp (hs ▸ h))
  have hNoEarly : ∀ r ∈ headOrdinary P B, ¬ p ∣ r+1 := by
    intro r hr hd
    obtain ⟨hrP,hrB⟩ := mem_filter.mp hr
    have hrOdd := (hOdd r hrP).1.odd_of_ne_two (hOdd r hrP).2
    have hPr := Nat.le_of_dvd (by omega) hd
    obtain ⟨k,hk⟩ := hpOdd
    obtain ⟨j,hj⟩ := hrOdd
    omega
  ext q
  rw [mem_freeOrdinary, before_include hBp hn hp]
  by_cases eq : q=p
  · subst q
    simp only [mem_insert, true_or, true_and]
    apply iff_true_intro
    intro r hr
    rcases hr with rfl | hr
    · exact hNoSelf
    · exact hNoEarly r hr
  · simp only [mem_insert, eq, false_or, mem_filter, mem_freeOrdinary]
    constructor
    · rintro ⟨hq,hd⟩
      exact ⟨⟨hq,fun r hr => hd r (Or.inr hr)⟩,hd p (Or.inl rfl)⟩
    · rintro ⟨⟨hq,hOld⟩,hNew⟩
      refine ⟨hq,?_⟩
      rintro r (rfl | hr)
      · exact hNew
      · exact hOld r hr

theorem after_toFinset {P : Finset ℕ} {B p : ℕ} {F : List ℕ}
    (hOdd : OddPrimes P) (hBp : B < p) (hn : NoEarlier P B p) (hp : p ∈ P)
    (hF : F.toFinset = freeOrdinary P B) :
    (afterCandidate F p).toFinset = freeOrdinary P p := by
  rw [free_include hOdd hBp hn hp, ← hF]
  ext q
  simp [afterCandidate]

theorem after_nodup {P : Finset ℕ} {B p : ℕ} {F : List ℕ}
    (hBp : B < p) (hN : F.Nodup) (hF : F.toFinset = freeOrdinary P B) :
    (afterCandidate F p).Nodup := by
  have hNot : p ∉ F := by
    intro hp
    have hFree := hF ▸ List.mem_toFinset.mpr hp
    have hPB := (mem_filter.mp (mem_freeOrdinary.mp hFree).1).2
    omega
  unfold afterCandidate
  rw [List.nodup_append]
  exact ⟨hN.filter _,by simp,fun q hq r hr he => by
    simp only [List.mem_singleton] at hr
    subst r
    subst q
    exact hNot (List.mem_of_mem_filter hq)⟩

theorem noEarlier_of_next {P : Finset ℕ} {D : ℕ → ℕ} {B p : ℕ} {F : List ℕ}
    (hOdd : OddPrimes P) (hShape : PrefixShape P) (hp : p ≤ prefixCutoff)
    (hN : F.Nodup) (hF : F.toFinset = freeOrdinary P B) (hNext : nextCandidate D B F = p) :
    NoEarlier P B p := by
  intro q hq hBq hqp
  let Q := P.filter (fun r => B < r ∧ r < p)
  have hQ : Q.Nonempty := ⟨q,mem_filter.mpr ⟨hq,hBq,hqp⟩⟩
  let r := Q.min' hQ
  obtain ⟨hr,hrB,hrp⟩ := mem_filter.mp (Q.min'_mem hQ)
  have hn : NoEarlier P B r := by
    intro t ht hBt htr
    have htQ : t ∈ Q := mem_filter.mpr ⟨ht,hBt,htr.trans hrp⟩
    have hm : r ≤ t := Q.min'_le t htQ
    exact (not_le_of_gt htr) hm
  have hrC : r ≤ prefixCutoff := hrp.le.trans hp
  obtain ⟨C,e,hCF,hC,he,heq⟩ := hShape B r hrB hrC hr hn F hN hF
  have hlimit : prefixCutoff ≤ leafLimit := by decide
  have bad := next_le_of_leaf (D := D) hCF (hOdd r hr).1 hrB (hrC.trans hlimit) hC he heq
  rw [hNext] at bad
  exact (not_le_of_gt hrp) bad

/-- Each constructor asks only for a finite arithmetic check and its subtrees. -/
inductive Checked (D : ℕ → ℕ) : ℕ → List ℕ → ℚ → Prop where
  | overshoot {B F H} (h : 2 < H) : Checked D B F H
  | deficit {B F H} (h : outsideCap D B F + margin ≤ 1-H/2) : Checked D B F H
  | split {B F H} (p : ℕ) (F' : List ℕ) (H' : ℚ) (hBp : B < p) (hCut : p ≤ prefixCutoff)
      (hNext : nextCandidate D B F = p) (hF' : F' = afterCandidate F p)
      (hH' : H' = H*(1+1/(p:ℚ))) (skip : Checked D p F H) (take : Checked D p F' H') :
      Checked D B F H

theorem checked_impossible {D : ℕ → ℕ} {P : Finset ℕ} (hOdd : OddPrimes P)
    (hShape : PrefixShape P) (hUpper : UpperHead P) (hLower : LowerHead D P)
    {B : ℕ} {F : List ℕ} {H : ℚ} (tree : Checked D B F H) :
    B ≤ prefixCutoff → F.Nodup → F.toFinset = freeOrdinary P B →
      H = headProduct P B → False := by
  induction tree with
  | overshoot h =>
    intro hB _ _ hH
    rw [hH] at h
    exact (not_lt_of_ge (hUpper _ hB)) h
  | deficit h =>
    intro hB hN hF hH
    rw [hH] at h
    exact (not_lt_of_ge h) (hLower _ hB _ hN hF)
  | @split B F H p F' H' hBp hCut hNext hF' hH' skip take ihSkip ihTake =>
    intro hB hN hF hH
    have hn := noEarlier_of_next hOdd hShape hCut hN hF hNext
    by_cases hp : p ∈ P
    · subst F'
      have hHead := before_include hBp hn hp
      have hNot : p ∉ headOrdinary P B := fun h => (not_le_of_gt hBp) (mem_filter.mp h).2
      apply ihTake hCut (after_nodup hBp hN hF) (after_toFinset hOdd hBp hn hp hF)
      unfold headProduct
      rw [hHead, prod_insert hNot, hH', hH, mul_comm]
      rfl
    · apply ihSkip hCut hN (hF.trans (free_exclude hBp hn hp).symm)
      unfold headProduct at hH ⊢
      rwa [before_exclude hBp hn hp]

theorem checked_root_impossible {D : ℕ → ℕ} {P : Finset ℕ}
    (tree : Checked D 2 [] 1) (hOdd : OddPrimes P) (hShape : PrefixShape P)
    (hUpper : UpperHead P) (hLower : LowerHead D P) : False := by
  have hn : headOrdinary P 2 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hm,hle⟩ := mem_filter.mp hp
    obtain ⟨hpr,hp2⟩ := hOdd p hm
    have := hpr.two_le
    omega
  apply checked_impossible hOdd hShape hUpper hLower tree (by decide) (by simp)
  · classical
    simp [freeOrdinary, hn]
  · simp [headProduct, hn]

end Erdos1052Pure
