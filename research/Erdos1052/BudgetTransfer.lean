import BudgetTree
import OutsidePrefix

/-! The budgeted numerical caps bound the reciprocal abundancy of the omitted primes. -/
namespace Erdos1052Budget
open Finset
open Erdos1052Pure (headOrdinary headProduct)
open Erdos1052Prefix (terminalsIn childrenIn inverseFactor)

private theorem half_pow_sum_le_two (S : Finset ℕ) :
    (∑ e ∈ S, (1/2:ℚ)^e) ≤ 2 := by
  obtain ⟨k,hk⟩ := exists_nat_subset_range S
  have hgeom := geom_sum_mul (1/2:ℚ) k
  have hnon := pow_nonneg (by norm_num : (0:ℚ) ≤ 1/2) k
  calc
    _ ≤ ∑ e ∈ range k, (1/2:ℚ)^e := sum_le_sum_of_subset_of_nonneg hk (fun _ _ _ => by positivity)
    _ ≤ _ := by linarith only [hgeom, hnon]

private theorem far_mersenne_loss (M : Finset ℕ)
    (hM : ∀ p ∈ M, limit < p ∧ ∃ e : ℕ, p+1 = 2^e) :
    (∑ p ∈ M, loss p) ≤ 1/(2:ℚ)^25 := by
  let e (p : ℕ) := (p+1).log2-27
  have he (p : ℕ) (hp : p ∈ M) : p+1 = 2^(27+e p) := by
    obtain ⟨hfar,k,hpow⟩ := hM p hp
    have hk : 27 ≤ k := by
      by_contra! h
      have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 26 by omega)
      norm_num [limit] at hle hfar
      omega
    have hlog : (p+1).log2 = k := by rw [hpow,Nat.log2_two_pow]
    have h : 27+e p = k := by dsimp [e]; omega
    rwa [h]
  have hinj : Set.InjOn e (M : Set ℕ) := by
    intro p hp q hq h
    have heq := he p hp
    rw [h, ← he q hq] at heq
    omega
  have hsum : (∑ p ∈ M, loss p) = (1/(2:ℚ)^26) * ∑ k ∈ M.image e, (1/2:ℚ)^k := by
    rw [sum_image hinj, mul_sum]
    apply sum_congr rfl
    intro p hp
    have hcast : (p:ℚ)+1 = (2:ℚ)^(27+e p) := by exact_mod_cast he p hp
    unfold loss
    rw [hcast,pow_add,div_pow,one_pow]
    norm_num
    ring
  rw [hsum]
  exact (mul_le_mul_of_nonneg_left (half_pow_sum_le_two _) (by positivity)).trans_eq
    (by norm_num)

theorem mersenne_loss (K : Config) (B : ℕ) (M : Finset ℕ)
    (hM : ∀ p ∈ M, p.Prime ∧ B < p ∧ p ∉ K.excluded ∧ ∃ e, p+1 = 2^e) :
    (∑ p ∈ M, loss p) ≤ mersenne K B := by
  let L := M.filter (· ≤ limit)
  let H := M.filter (limit < ·)
  have hsub : L ⊆ (candidates K B 1).toFinset := by
    intro p hp
    obtain ⟨hpM,hpL⟩ := mem_filter.mp hp
    obtain ⟨hpr,hB,hn,s,hs⟩ := hM p hpM
    have hsp : 1 ≤ s := by
      by_contra! h
      have hz : s = 0 := by omega
      rw [hz,pow_zero] at hs
      have := hpr.two_le
      omega
    exact List.mem_toFinset.mpr (mem_candidates hpr hB hpL hn (by decide) hsp
      (by simpa using hs))
  have hL := sum_le_sum_of_subset_of_nonneg hsub (f:=loss) (fun p _ _ => loss_nonneg p)
  have hH := far_mersenne_loss H (fun p hp => ⟨(mem_filter.mp hp).2,(hM p (mem_filter.mp hp).1).2.2.2⟩)
  have heq : (∑ p ∈ L, loss p) + (∑ p ∈ H, loss p) = ∑ p ∈ M, loss p := by
    simp only [L,H,← not_le,sum_filter_add_sum_filter_not]
  unfold mersenne
  linarith only [hL,hH,heq]

def beyond (P : Finset ℕ) (B : ℕ) : Finset ℕ := P.filter (B < ·)

private theorem terminal_info {K : Config} {P : Finset ℕ} (_h : Model K P)
    {B p : ℕ} (hp : p ∈ terminalsIn (beyond P B)) :
    p ∈ P ∧ B < p ∧ ∀ q ∈ child P p, q ≤ B := by
  obtain ⟨hpB,hterm⟩ := mem_filter.mp hp
  obtain ⟨hpP,hBp⟩ := mem_filter.mp hpB
  refine ⟨hpP,hBp,?_⟩
  intro q hq
  obtain ⟨hqP,hdiv⟩ := mem_filter.mp hq
  by_contra! hqB
  exact hterm ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨hqP,hqB⟩,hdiv⟩⟩

private theorem far_loss {p : ℕ} (hp : limit < p) : loss p ≤ fallback := by
  unfold fallback
  exact loss_antitone hp.le

private theorem child_charge {K : Config} {P : Finset ℕ} (h : Model K P)
    {B p : ℕ} {F : List ℕ} (hN : F.Nodup) (hF : F.toFinset = available K P B)
    (hp : p ∈ terminalsIn (beyond P B)) (hz : spend K p = 0) (hne : (child P p).Nonempty) :
    loss p ≤ ∑ q ∈ child P p, charge K B F q := by
  obtain ⟨hpP,hpB,hsmall⟩ := terminal_info h hp
  obtain ⟨C,hCF,hC,hCs,s,hs,hprod,heq⟩ := factorization_of_small_children h hpP hpB hsmall hN hF
  have hcN := hCF.nodup hN
  have hcard : ((child P p).card:ℚ) = (C.length:ℚ) := by rw [← hCs,List.toFinset_card_of_nodup hcN]
  have hpos : (0:ℚ) < C.length := by
    rw [← hcard]
    exact_mod_cast hne.card_pos
  have hb (q : ℕ) (hq : q ∈ child P p) : share p C ≤ charge K B F q := by
    by_cases hl : p ≤ limit
    · rw [hz] at hprod heq
      obtain ⟨r,hrp,hr⟩ := row_of_factorization hCF (h.primes p hpP).1 hpB hl
        (h.not_excluded p hpP) hprod hs heq
      have hqC := List.mem_toFinset.mp (hCs.symm ▸ hq)
      have hmono : share p C ≤ share r C := div_le_div_of_nonneg_right (loss_antitone hrp) hpos.le
      exact hmono.trans (charge_ge_of_row hr hqC)
    · have hlen : (1:ℚ) ≤ C.length := by
        exact_mod_cast (show 1 ≤ C.length by exact_mod_cast hpos)
      have hfrac : share p C ≤ loss p := by
        exact div_le_self (loss_nonneg p) hlen
      exact hfrac.trans ((far_loss (by omega)).trans (charge_ge_fallback K B F q))
  calc
    loss p = (child P p).card * share p C := by
      rw [hcard]
      unfold share
      field_simp
    _ = ∑ q ∈ child P p, share p C := by simp
    _ ≤ _ := sum_le_sum hb

private theorem mixed_charge {K : Config} {P : Finset ℕ} (h : Model K P)
    {B p : ℕ} {F : List ℕ} (hN : F.Nodup) (hF : F.toFinset = available K P B)
    (hp : p ∈ terminalsIn (beyond P B)) (hj : 0 < spend K p) :
    loss p ≤ spend K p*mixed K B F (remaining K P B) := by
  let j := spend K p
  let k := remaining K P B
  have hjq : (0:ℚ) < j := by exact_mod_cast hj
  have hM : loss p/(j:ℚ) ≤ mixed K B F k := by
    obtain ⟨hpP,hpB,hsmall⟩ := terminal_info h hp
    by_cases hl : p ≤ limit
    · obtain ⟨C,hCF,_,_,s,hs,hprod,heq⟩ := factorization_of_small_children h hpP hpB hsmall hN hF
      obtain ⟨r,hrp,hr⟩ := row_of_factorization hCF (h.primes p hpP).1 hpB hl
        (h.not_excluded p hpP) hprod hs heq
      exact (div_le_div_of_nonneg_right (loss_antitone hrp) hjq.le).trans
        (mixed_ge_of_row hr hj (spend_le_remaining h hpP hpB))
    · have hj1 : (1:ℚ) ≤ j := by exact_mod_cast hj
      exact (div_le_self (loss_nonneg p) hj1).trans
        ((far_loss (by omega)).trans (mixed_ge_fallback K B F k))
  linarith only [(div_le_iff₀ hjq).mp hM]

theorem terminal_loss_le_tail {K : Config} {P : Finset ℕ} (h : Model K P)
    {B : ℕ} {F : List ℕ} (hN : F.Nodup) (hF : F.toFinset = available K P B) :
    (∑ p ∈ terminalsIn (beyond P B), loss p) ≤ tail K B F (remaining K P B) := by
  classical
  let T := terminalsIn (beyond P B)
  let U := T.filter (fun p => spend K p = 0)
  let X := U.filter (fun p => child P p = ∅)
  let Y := U.filter (fun p => child P p ≠ ∅)
  let Z := T.filter (fun p => spend K p ≠ 0)
  have hX : (∑ p ∈ X, loss p) ≤ mersenne K B := by
    apply mersenne_loss
    intro p hp
    obtain ⟨hpU,hchild⟩ := mem_filter.mp hp
    obtain ⟨hpT,hs0⟩ := mem_filter.mp hpU
    obtain ⟨hpP,hpB,_⟩ := terminal_info h hpT
    obtain ⟨s,_,heq⟩ := h.shift_shape p hpP
    exact ⟨(h.primes p hpP).1,hpB,h.not_excluded p hpP,s,by
      simpa [hs0,hchild] using heq⟩
  have hY : (∑ p ∈ Y, loss p) ≤ (F.map (charge K B F)).sum := by
    have hdisj : (Y : Set ℕ).PairwiseDisjoint (child P) := by
      intro p hp q hq hpq
      apply disjoint_left.mpr
      intro v hv hw
      obtain ⟨hpP,_,_⟩ := terminal_info h (mem_filter.mp (mem_filter.mp hp).1).1
      obtain ⟨hqP,_,_⟩ := terminal_info h (mem_filter.mp (mem_filter.mp hq).1).1
      exact hpq (h.unique_donor p hpP q hqP v (mem_filter.mp hv).1
        (mem_filter.mp hv).2 (mem_filter.mp hw).2)
    have hus : Y.biUnion (child P) ⊆ available K P B := by
      intro q hq
      obtain ⟨p,hp,hqp⟩ := mem_biUnion.mp hq
      obtain ⟨hpP,hpB,hsmall⟩ := terminal_info h (mem_filter.mp (mem_filter.mp hp).1).1
      exact children_available h hpP hpB hsmall hqp
    calc
      _ ≤ ∑ p ∈ Y, ∑ q ∈ child P p, charge K B F q := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpU,hn⟩ := mem_filter.mp hp
        obtain ⟨hpT,hz⟩ := mem_filter.mp hpU
        exact child_charge h hN hF hpT hz (nonempty_iff_ne_empty.mpr hn)
      _ = ∑ q ∈ Y.biUnion (child P), charge K B F q := (sum_biUnion hdisj).symm
      _ ≤ ∑ q ∈ available K P B, charge K B F q :=
        sum_le_sum_of_subset_of_nonneg hus (fun q _ _ => charge_nonneg K B F q)
      _ = _ := by rw [← hF,List.sum_toFinset (charge K B F) hN]
  have hZ : (∑ p ∈ Z, loss p) ≤ remaining K P B * mixed K B F (remaining K P B) := by
    have hd : Disjoint (headOrdinary P B) Z := by
      apply disjoint_left.mpr
      intro p hp hz
      have hle := (mem_filter.mp hp).2
      have hgt := (terminal_info h (mem_filter.mp hz).1).2.1
      omega
    have hu : headOrdinary P B ∪ Z ⊆ P := by
      intro p hp
      rcases mem_union.mp hp with hp | hp
      · exact (mem_filter.mp hp).1
      · exact (terminal_info h (mem_filter.mp hp).1).1
    have hsum := sum_le_sum_of_subset_of_nonneg hu (f:=spend K) (fun _ _ _ => Nat.zero_le _)
    rw [sum_union hd] at hsum
    have hk : (∑ p ∈ Z, spend K p) ≤ remaining K P B := by
      have := h.budget_le
      unfold remaining
      omega
    calc
      _ ≤ ∑ p ∈ Z, spend K p * mixed K B F (remaining K P B) := by
        apply sum_le_sum
        intro p hp
        exact mixed_charge h hN hF (mem_filter.mp hp).1
          (Nat.pos_of_ne_zero (mem_filter.mp hp).2)
      _ ≤ _ := by
        rw [← sum_mul,← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (mixed_nonneg K B F _)
  have hxy : (∑ p ∈ X, loss p) + (∑ p ∈ Y, loss p) = (∑ p ∈ U, loss p) := by
    simp only [X,Y,sum_filter_add_sum_filter_not]
  have huz : (∑ p ∈ U, loss p) + (∑ p ∈ Z, loss p) = (∑ p ∈ T, loss p) := by
    simp only [U,Z,sum_filter_add_sum_filter_not]
  change (∑ p ∈ T, loss p) ≤ _
  unfold tail
  linarith only [hX,hY,hZ,hxy,huz]

theorem upper_lower {K : Config} {P : Finset ℕ} (h : Model K P)
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hP : P ⊆ Erdos1052Four.ordinary n)
    (hK : 0 < K.target) {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hgap : 1-x < K.margin)
    (hbal : K.target*x*(∏ p ∈ P, inverseFactor p) = 1) :
    Upper K P ∧ Lower K P := by
  have rel (B : ℕ) :
      headProduct P B/K.target = x*(∏ p ∈ beyond P B, inverseFactor p) := by
    have hd : Disjoint (headOrdinary P B) (beyond P B) := by
      apply disjoint_left.mpr
      intro p h1 h2
      exact (not_lt_of_ge (mem_filter.mp h1).2) (mem_filter.mp h2).2
    have hu : headOrdinary P B ∪ beyond P B = P := by
      ext p
      simp only [headOrdinary,beyond,mem_union,mem_filter]
      constructor
      · exact fun h => h.elim And.left And.left
      · intro hp
        rcases le_or_gt p B with h | h
        · exact Or.inl ⟨hp,h⟩
        · exact Or.inr ⟨hp,h⟩
    have hcan : headProduct P B * (∏ p ∈ headOrdinary P B, inverseFactor p) = 1 := by
      unfold headProduct
      rw [← prod_mul_distrib]
      apply prod_eq_one
      intro p hp
      have hpos : (0:ℚ) < p := by exact_mod_cast (h.primes p (mem_filter.mp hp).1).1.pos
      unfold inverseFactor
      field_simp
    rw [← hu,prod_union hd] at hbal
    apply (div_eq_iff hK.ne').2
    calc
      headProduct P B = headProduct P B * 1 := by simp
      _ = headProduct P B * (K.target*x*((∏ p ∈ headOrdinary P B,inverseFactor p) *
          ∏ p ∈ beyond P B,inverseFactor p)) := by rw [hbal]
      _ = ((headProduct P B) * (∏ p ∈ headOrdinary P B,inverseFactor p)) *
          (x*(∏ p ∈ beyond P B,inverseFactor p))*K.target := by ring
      _ = _ := by rw [hcan,one_mul]
  have nn (B : ℕ) : 0 ≤ ∏ p ∈ beyond P B, inverseFactor p := by unfold inverseFactor; positivity
  have le (B : ℕ) : (∏ p ∈ beyond P B,inverseFactor p) ≤ 1 := by
    apply prod_le_one
    · intro p hp
      unfold inverseFactor
      positivity
    · intro p hp
      unfold inverseFactor
      apply (div_le_one (by positivity)).mpr
      linarith
  constructor
  · intro B
    apply (div_le_one hK).mp
    rw [rel B]
    exact mul_le_one₀ hx1 (nn B) (le B)
  · intro B F hN hF
    have hout : beyond P B ⊆ Erdos1052Four.ordinary n := (filter_subset _ _).trans hP
    have hb := Erdos1052Prefix.inverse_ge_terminal_deficit hn (beyond P B) hout
    have htail := terminal_loss_le_tail h hN hF
    have htot : 1-tail K B F (remaining K P B) ≤ ∏ p ∈ beyond P B, inverseFactor p := by
      change 1-(∑ p ∈ terminalsIn (beyond P B),loss p) ≤ _ at hb
      linarith only [hb,htail]
    rw [rel B]
    have hcross := mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr (le B))
    nlinarith only [hgap,htot,hcross]

#print axioms terminal_loss_le_tail
#print axioms upper_lower
end Erdos1052Budget
