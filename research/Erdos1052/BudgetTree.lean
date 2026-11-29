import BudgetNumerics

/-! Soundness of the budgeted prefix tree. -/
namespace Erdos1052Budget
open Finset
open Erdos1052Pure (OddPrimes headOrdinary freeOrdinary headProduct
  NoEarlier before_include before_exclude free_include free_exclude mem_freeOrdinary)

def spend (K : Config) (p : ℕ) : ℕ := (p+1).factorization K.base

def child (P : Finset ℕ) (p : ℕ) : Finset ℕ := P.filter (· ∣ p+1)

noncomputable def available (K : Config) (P : Finset ℕ) (B : ℕ) : Finset ℕ :=
  freeOrdinary P B \ K.locked.toFinset

def remaining (K : Config) (P : Finset ℕ) (B : ℕ) : ℕ :=
  K.budget - ∑ p ∈ headOrdinary P B, spend K p

structure Model (K : Config) (P : Finset ℕ) : Prop where
  primes : OddPrimes P
  not_excluded : ∀ p ∈ P, p ∉ K.excluded
  must_include : ∀ p ∈ K.locked, p ∈ P
  locked_no_donor : ∀ p ∈ P, ∀ q ∈ K.locked, ¬ q ∣ p+1
  unique_donor : ∀ p ∈ P, ∀ r ∈ P, ∀ q ∈ P, q ∣ p+1 → q ∣ r+1 → p = r
  shift_shape : ∀ p ∈ P, ∃ s, 1 ≤ s ∧ p+1 = 2^s * (K.base^spend K p * ∏ q ∈ child P p, q)
  budget_le : (∑ p ∈ P, spend K p) ≤ K.budget

def Upper (K : Config) (P : Finset ℕ) : Prop :=
  ∀ B, headProduct P B ≤ K.target

def Lower (K : Config) (P : Finset ℕ) : Prop :=
  ∀ B F, F.Nodup → F.toFinset = available K P B →
    1-headProduct P B/K.target < tail K B F (remaining K P B)+K.margin

theorem child_lt {K : Config} {P : Finset ℕ} (h : Model K P)
    {p q : ℕ} (hp : p ∈ P) (hq : q ∈ child P p) : q < p := by
  obtain ⟨hqP,hdiv⟩ := mem_filter.mp hq
  obtain ⟨pr,n2⟩ := h.primes q hqP
  have hcop : Nat.Coprime 2 q :=
    (pr.coprime_iff_not_dvd.mpr
      (fun hd => n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp hd))).symm
  have he := even_iff_two_dvd.mp (((h.primes p hp).1.odd_of_ne_two (h.primes p hp).2).add_one)
  have hle := Nat.le_of_dvd (Nat.succ_pos _) (hcop.mul_dvd_of_dvd_of_dvd he hdiv)
  have := pr.two_le
  omega

theorem spend_le_remaining {K : Config} {P : Finset ℕ} (h : Model K P)
    {p B : ℕ} (hp : p ∈ P) (hB : B < p) : spend K p ≤ remaining K P B := by
  have hNot : p ∉ headOrdinary P B := fun h => (not_le_of_gt hB) (mem_filter.mp h).2
  have hsub : insert p (headOrdinary P B) ⊆ P := insert_subset hp (filter_subset _ _)
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (f := spend K) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hNot] at hsum
  have := h.budget_le
  unfold remaining
  omega

theorem children_available {K : Config} {P : Finset ℕ} (h : Model K P)
    {p B : ℕ} (hp : p ∈ P) (hB : B < p)
    (hsmall : ∀ q ∈ child P p, q ≤ B) : child P p ⊆ available K P B := by
  intro q hq
  obtain ⟨hqP, hdiv⟩ := mem_filter.mp hq
  apply mem_sdiff.mpr
  refine ⟨mem_freeOrdinary.mpr ⟨mem_filter.mpr ⟨hqP,hsmall q hq⟩,?_⟩,?_⟩
  · intro r hrB hd
    have hr := mem_filter.mp hrB
    have hrp := h.unique_donor p hp r hr.1 q hqP hdiv hd
    omega
  · intro hqL
    exact h.locked_no_donor p hp q (List.mem_toFinset.mp hqL) hdiv

theorem factorization_of_small_children {K : Config} {P : Finset ℕ} (h : Model K P)
    {B p : ℕ} (hp : p ∈ P) (hB : B < p)
    (hsmall : ∀ q ∈ child P p, q ≤ B) {F : List ℕ} (hN : F.Nodup)
    (hF : F.toFinset = available K P B) :
    ∃ C : List ℕ, List.Sublist C F ∧ C = F.filter (fun q => decide (q ∣ p+1)) ∧
      C.toFinset = child P p ∧
      ∃ s, 1 ≤ s ∧ 0 < K.base^spend K p*C.prod ∧ p+1 = 2^s*(K.base^spend K p*C.prod) := by
  let C := F.filter (fun q => decide (q ∣ p+1))
  have hC : C.toFinset = child P p := by
    ext q
    simp only [C,child,List.toFinset_filter,List.mem_toFinset,mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨hq,hdiv⟩
      have hfree := (mem_sdiff.mp (hF ▸ List.mem_toFinset.mpr hq)).1
      exact ⟨(mem_filter.mp (mem_freeOrdinary.mp hfree).1).1,hdiv⟩
    · intro hq
      have hqc : q ∈ child P p := mem_filter.mpr hq
      exact ⟨List.mem_toFinset.mp (hF.symm ▸ children_available h hp hB hsmall hqc),hq.2⟩
  obtain ⟨s,hs,he⟩ := h.shift_shape p hp
  have hprod : (∏ q ∈ child P p, q) = C.prod := by
    rw [← hC]
    have hNC : C.Nodup := hN.filter _
    simpa using List.prod_toFinset id hNC
  rw [hprod] at he
  refine ⟨C,List.filter_sublist,rfl,hC,s,hs,?_,he⟩
  by_contra! hzero
  have hz : K.base^spend K p*C.prod = 0 := by omega
  rw [hz,mul_zero] at he
  omega

theorem no_earlier_of_next {K : Config} {P : Finset ℕ} (h : Model K P)
    {B p : ℕ} {F : List ℕ} (hq : p ≤ next K B F (remaining K P B))
    (hp : p ≤ limit+1) (hN : F.Nodup)
    (hF : F.toFinset = available K P B) : NoEarlier P B p := by
  intro r hr hBr hrp
  let Q := P.filter (fun u => B < u ∧ u < p)
  have hQ : Q.Nonempty := ⟨r,mem_filter.mpr ⟨hr,hBr,hrp⟩⟩
  let v := Q.min' hQ
  obtain ⟨hv,hBv,hvp⟩ := mem_filter.mp (Q.min'_mem hQ)
  have hsmall : ∀ q ∈ child P v, q ≤ B := by
    intro q hq
    by_contra! hBq
    have hqP := (mem_filter.mp hq).1
    have hlt := child_lt h hv hq
    have hqQ : q ∈ Q := mem_filter.mpr ⟨hqP,hBq,hlt.trans hvp⟩
    exact (not_le_of_gt hlt) (Q.min'_le q hqQ)
  obtain ⟨C,hCF,_,_,s,hs,hprod,heq⟩ := factorization_of_small_children h hv hBv hsmall hN hF
  have hnext := next_le_of_factorization hCF (h.primes v hv).1 hBv
    (show v ≤ limit by omega) (h.not_excluded v hv) hprod hs heq
    (spend_le_remaining h hv hBv)
  omega

def after (K : Config) (F : List ℕ) (p : ℕ) : List ℕ :=
  (F.filter (fun q => decide (¬q ∣ p+1))) ++ if p ∈ K.locked then [] else [p]

theorem after_nodup {K : Config} {P : Finset ℕ} {B p : ℕ} {F : List ℕ}
    (hBp : B < p) (hN : F.Nodup) (hF : F.toFinset = available K P B) :
    (after K F p).Nodup := by
  have hNot : p ∉ F := by
    intro hp
    have hFree := (mem_sdiff.mp (hF ▸ List.mem_toFinset.mpr hp)).1
    have hPB := (mem_filter.mp (mem_freeOrdinary.mp hFree).1).2
    omega
  unfold after
  split
  · simpa using hN.filter _
  · rw [List.nodup_append]
    exact ⟨hN.filter _,by simp,fun q hq r hr he => by
      simp only [List.mem_singleton] at hr
      subst r
      subst q
      exact hNot (List.mem_of_mem_filter hq)⟩

theorem after_toFinset {K : Config} {P : Finset ℕ} {B p : ℕ} {F : List ℕ}
    (hOdd : OddPrimes P) (hBp : B < p) (hn : NoEarlier P B p) (hp : p ∈ P)
    (hF : F.toFinset = available K P B) :
    (after K F p).toFinset = available K P p := by
  ext q
  have hq : q ∈ F ↔ q ∈ freeOrdinary P B ∧ q ∉ K.locked := by
    rw [← List.mem_toFinset, hF]
    simp [available]
  simp only [available, free_include hOdd hBp hn hp, mem_sdiff, mem_insert, mem_filter,
    List.mem_toFinset, after, List.mem_append, List.mem_filter, decide_eq_true_eq, hq]
  by_cases h : p ∈ K.locked
  · simp [h]
    aesop
  · simp [h]
    aesop

theorem remaining_include {K : Config} {P : Finset ℕ} {B p : ℕ}
    (hBp : B < p) (hn : NoEarlier P B p) (hp : p ∈ P) :
    remaining K P p = remaining K P B - spend K p := by
  have hNot : p ∉ headOrdinary P B := fun h => (not_le_of_gt hBp) (mem_filter.mp h).2
  simp only [remaining, before_include hBp hn hp, sum_insert hNot]
  omega

inductive Tree (K : Config) : ℕ → List ℕ → ℚ → ℕ → Prop where
  | high {B F H k} (h : K.target < H) : Tree K B F H k
  | low {B F H k} (h : tail K B F k + K.margin ≤ 1-H/K.target) : Tree K B F H k
  | blocked {B F H k} (q : ℕ) (hq : q ∈ K.locked) (hB : B < q)
      (hnext : q < next K B F k) (hlimit : q ≤ limit) : Tree K B F H k
  | split {B F H k} (p : ℕ) (hBp : B < p) (hCut : p ≤ limit)
      (hNext : next K B F k = p)
      (skip : p ∉ K.locked → Tree K p F H k)
      (take : Tree K p (after K F p) (H*(1+1/(p:ℚ))) (k-spend K p)) : Tree K B F H k

theorem tree_impossible {K : Config} {P : Finset ℕ} (h : Model K P)
    (hU : Upper K P) (hL : Lower K P) {B F H k} (tree : Tree K B F H k) :
    F.Nodup → F.toFinset = available K P B → H = headProduct P B →
      k = remaining K P B → False := by
  induction tree with
  | high hgt =>
      intro _ _ hH _
      exact (not_lt_of_ge (hU _)) (hH ▸ hgt)
  | low hle =>
      intro hN hF hH hk
      rw [hH,hk] at hle
      exact (not_lt_of_ge hle) (hL _ _ hN hF)
  | @blocked B F H k q hq hB hnext hlimit =>
      intro hN hF _ hk
      rw [hk] at hnext
      have hno := no_earlier_of_next h (p := q+1) (by omega) (by omega) hN hF
      exact hno q (h.must_include q hq) hB (by omega)
  | @split B F H k p hBp hCut hNext skip take ihSkip ihTake =>
      intro hN hF hH hk
      have hnp : p ≤ next K B F (remaining K P B) := by rw [← hk,hNext]
      have hn := no_earlier_of_next h hnp (by omega) hN hF
      by_cases hp : p ∈ P
      · have hNot : p ∉ headOrdinary P B := fun h => (not_le_of_gt hBp) (mem_filter.mp h).2
        apply ihTake (after_nodup hBp hN hF) (after_toFinset h.primes hBp hn hp hF)
        · unfold headProduct
          rw [before_include hBp hn hp, prod_insert hNot, hH, mul_comm]
          rfl
        · rw [hk, remaining_include hBp hn hp]
      · have hlock : p ∉ K.locked := fun hf => hp (h.must_include p hf)
        apply ihSkip hlock hN
        · simpa [available,free_exclude hBp hn hp] using hF
        · simpa [headProduct,before_exclude hBp hn hp] using hH
        · simpa [remaining,before_exclude hBp hn hp] using hk

theorem tree_root_impossible {K : Config} {P : Finset ℕ} (h : Model K P)
    (hU : Upper K P) (hL : Lower K P) (tree : Tree K 2 [] 1 K.budget) : False := by
  have hsmall : headOrdinary P 2 = ∅ := eq_empty_iff_forall_notMem.mpr (by
    intro p hp
    obtain ⟨hin,hle⟩ := mem_filter.mp hp
    have hpr := h.primes p hin
    have := hpr.1.two_le
    exact hpr.2 (by omega))
  apply tree_impossible h hU hL tree (by simp)
  · classical
    simp [available,freeOrdinary,hsmall]
  · simp [headProduct,hsmall]
  · simp [remaining,hsmall]

end Erdos1052Budget
