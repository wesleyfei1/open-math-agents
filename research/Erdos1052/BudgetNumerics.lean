import PureTree
import ResidueHead

/-! Numerical caps for ordinary forests with a bounded budget at one odd base. -/
namespace Erdos1052Budget
open Finset
open Erdos1052Pure (OddPrimes headOrdinary freeOrdinary headProduct min_le_of_mem')

def limit : ℕ := 10^8

def fallback : ℚ := 2/((limit:ℚ)+1)

def loss (p : ℕ) : ℚ := 2/((p:ℚ)+1)

structure Config where
  base : ℕ
  budget : ℕ
  excluded : List ℕ
  locked : List ℕ
  target : ℚ
  margin : ℚ

def candidate (K : Config) (B x s : ℕ) : Option ℕ :=
  let p := 2^s*x-1
  if B < p ∧ p ≤ limit ∧ p ∉ K.excluded ∧ Erdos1052Residue.primeCandidate p = true
  then some p else none

def candidates (K : Config) (B x : ℕ) : List ℕ :=
  (List.range' 1 26).filterMap (candidate K B x)

def rows (K : Config) (B : ℕ) (F : List ℕ) (j : ℕ) : List (ℕ × List ℕ) :=
  F.sublists.filterMap fun C => ((candidates K B (K.base^j*C.prod)).min?).map (·, C)

def next (K : Config) (B : ℕ) (F : List ℕ) (k : ℕ) : ℕ :=
  (((List.range (k+1)).flatMap (rows K B F)).map Prod.fst).min?.getD (limit+1)

def share (p : ℕ) (C : List ℕ) : ℚ := loss p / (C.length:ℚ)

def charge (K : Config) (B : ℕ) (F : List ℕ) (q : ℕ) : ℚ :=
  ((rows K B F 0).map fun (p,C) => if q ∈ C then share p C else 0).foldr max fallback

def mixed (K : Config) (B : ℕ) (F : List ℕ) (k : ℕ) : ℚ :=
  ((List.range' 1 k).flatMap fun j =>
    (rows K B F j).map fun (p,_) => loss p/(j:ℚ)).foldr max fallback

def mersenne (K : Config) (B : ℕ) : ℚ :=
  (∑ p ∈ (candidates K B 1).toFinset, loss p) + 1/(2:ℚ)^25

def tail (K : Config) (B : ℕ) (F : List ℕ) (k : ℕ) : ℚ :=
  mersenne K B + (F.map (charge K B F)).sum + k*mixed K B F k

theorem loss_nonneg (p : ℕ) : 0 ≤ loss p := by unfold loss; positivity

theorem loss_antitone {p q : ℕ} (h : p ≤ q) : loss q ≤ loss p := by
  unfold loss
  gcongr

theorem mem_candidates {K : Config} {B x s p : ℕ}
    (hpr : p.Prime) (hB : B < p) (hL : p ≤ limit) (hn : p ∉ K.excluded)
    (hx : 0 < x) (hs : 1 ≤ s) (he : p+1 = 2^s*x) : p ∈ candidates K B x := by
  have hsMax : s ≤ 26 := by
    by_contra! h
    have h0 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 27 ≤ s by omega)
    have h1 := Nat.le_mul_of_pos_right (2^s) hx
    norm_num [limit] at h0 hL
    omega
  have hp : 2^s*x-1 = p := by omega
  exact List.mem_filterMap.mpr ⟨s, List.mem_range'_1.mpr (by omega), by
    simp [candidate, hp, hB, hL, hn, Erdos1052Residue.primeCandidate_of_prime hpr]⟩

theorem row_of_factorization {K : Config} {B p s j : ℕ} {F C : List ℕ}
    (hCF : List.Sublist C F) (hpr : p.Prime) (hB : B < p) (hp : p ≤ limit)
    (hn : p ∉ K.excluded) (hx : 0 < K.base^j*C.prod) (hs : 1 ≤ s)
    (he : p+1 = 2^s*(K.base^j*C.prod)) : ∃ q ≤ p, (q,C) ∈ rows K B F j := by
  obtain ⟨q,hq,hqp⟩ := min_le_of_mem' (mem_candidates (K := K) hpr hB hp hn hx hs he)
  refine ⟨q,hqp,List.mem_filterMap.mpr ⟨C,List.mem_sublists.mpr hCF,?_⟩⟩
  simp [hq]

theorem next_le_of_factorization {K : Config} {B p s j k : ℕ} {F C : List ℕ}
    (hCF : List.Sublist C F) (hpr : p.Prime) (hB : B < p) (hp : p ≤ limit)
    (hn : p ∉ K.excluded) (hx : 0 < K.base^j*C.prod) (hs : 1 ≤ s)
    (he : p+1 = 2^s*(K.base^j*C.prod)) (hj : j ≤ k) : next K B F k ≤ p := by
  obtain ⟨q,hqp,hrow⟩ := row_of_factorization hCF hpr hB hp hn hx hs he
  have hmem : q ∈ ((List.range (k+1)).flatMap (rows K B F)).map Prod.fst := by
    apply List.mem_map.mpr
    exact ⟨(q,C),List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),hrow⟩,rfl⟩
  obtain ⟨r,hr,hrq⟩ := min_le_of_mem' hmem
  simpa [next,hr] using hrq.trans hqp

theorem base_le_foldMax (b : ℚ) (L : List ℚ) : b ≤ L.foldr max b := by
  induction L with
  | nil => simp
  | cons a L ih => exact ih.trans (le_max_right ..)

theorem le_foldMax_of_mem {x b : ℚ} {L : List ℚ} (hx : x ∈ L) :
    x ≤ L.foldr max b := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left .. 
    · exact (ih h).trans (le_max_right ..)

theorem charge_ge_fallback (K : Config) (B : ℕ) (F : List ℕ) (q : ℕ) :
    fallback ≤ charge K B F q := base_le_foldMax _ _

theorem charge_nonneg (K : Config) (B : ℕ) (F : List ℕ) (q : ℕ) :
    0 ≤ charge K B F q := (by unfold fallback; positivity : 0 ≤ fallback).trans
      (charge_ge_fallback K B F q)

theorem mixed_ge_fallback (K : Config) (B : ℕ) (F : List ℕ) (k : ℕ) :
    fallback ≤ mixed K B F k := base_le_foldMax _ _

theorem mixed_nonneg (K : Config) (B : ℕ) (F : List ℕ) (k : ℕ) :
    0 ≤ mixed K B F k := (by unfold fallback; positivity : 0 ≤ fallback).trans
      (mixed_ge_fallback K B F k)

theorem charge_ge_of_row {K : Config} {B p : ℕ} {F C : List ℕ}
    (h : (p,C) ∈ rows K B F 0) {q : ℕ} (hq : q ∈ C) :
    share p C ≤ charge K B F q := by
  apply le_foldMax_of_mem
  exact List.mem_map.mpr ⟨(p,C),h,by simp [hq]⟩

theorem mixed_ge_of_row {K : Config} {B p j k : ℕ} {F C : List ℕ}
    (h : (p,C) ∈ rows K B F j) (hj : 1 ≤ j) (hk : j ≤ k) :
    loss p/(j:ℚ) ≤ mixed K B F k := by
  apply le_foldMax_of_mem
  exact List.mem_flatMap.mpr ⟨j,List.mem_range'_1.mpr (by omega),
    List.mem_map.mpr ⟨(p,C),h,rfl⟩⟩

end Erdos1052Budget
