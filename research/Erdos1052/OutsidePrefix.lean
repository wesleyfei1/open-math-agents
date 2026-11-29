import FourExclusion
import LeafWeights
import SmoothLeafLoss

/-! Ordinary-prime losses beyond an arbitrary prefix. Small children of
different outside terminals are disjoint and have no supplier in the prefix. -/
namespace Erdos1052Prefix

open Finset Erdos1052Four
open OMA.R_Erdos1052_erdos_1052_R1

def headOrdinary (n B : ℕ) : Finset ℕ := (ordinary n).filter (· ≤ B)
def outside (n B : ℕ) : Finset ℕ := (ordinary n).filter (B < ·)
def childrenIn (S : Finset ℕ) (p : ℕ) : Finset ℕ := S.filter (· ∣ p+1)
def terminalsIn (S : Finset ℕ) : Finset ℕ := S.filter (fun p => ¬(childrenIn S p).Nonempty)
def free (n B : ℕ) : Finset ℕ :=
  (headOrdinary n B).filter (fun q => ¬(∃ p ∈ headOrdinary n B, q ∣ p+1))

def terminalLoss (p : ℕ) : ℚ := 2 / ((p:ℚ)+1)
def inverseFactor (p : ℕ) : ℚ := (p:ℚ) / ((p:ℚ)+1)
def boundaryTerminals (n B : ℕ) : Finset ℕ :=
  (terminalsIn (outside n B)).filter (fun p => (childrenIn (headOrdinary n B) p).Nonempty)
def emptyTerminals (n B : ℕ) : Finset ℕ :=
  (terminalsIn (outside n B)).filter (fun p => ¬(childrenIn (headOrdinary n B) p).Nonempty)
def pureTerminals (n B : ℕ) : Finset ℕ :=
  (emptyTerminals n B).filter (fun p => (p+1).primeFactors ⊆ {2})
def mixedTerminals (n B : ℕ) : Finset ℕ :=
  (emptyTerminals n B).filter (fun p => ¬(p+1).primeFactors ⊆ {2})

private theorem terminalLoss_nonneg (p : ℕ) : 0 ≤ terminalLoss p := by
  unfold terminalLoss
  positivity

private theorem ordinary_prime_odd {n p : ℕ} (hp : p ∈ ordinary n) :
    p.Prime ∧ p ≠ 2 :=
  ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩

private theorem odd_child_double {p q : ℕ} (hp : Odd p)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p+1) : 2*q ≤ p+1 := by
  have he : 2 ∣ p+1 := even_iff_two_dvd.mp hp.add_one
  have hcop : Nat.Coprime 2 q :=
    ((hq.coprime_iff_not_dvd).mpr (by
      intro hd2
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2))).symm
  exact Nat.le_of_dvd (Nat.succ_pos _) (hcop.mul_dvd_of_dvd_of_dvd he hd)

theorem ordinary_child_double {n p q : ℕ} (hp : p ∈ ordinary n)
    (hq : q ∈ ordinary n) (hd : q ∣ p+1) : 2*q ≤ p+1 := by
  obtain ⟨hp', hp2⟩ := ordinary_prime_odd hp
  obtain ⟨hq', hq2⟩ := ordinary_prime_odd hq
  exact odd_child_double (hp'.odd_of_ne_two hp2) hq' hq2 hd

theorem same_ordinary_donor {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ ordinary n) (hq : q ∈ ordinary n) (hr : r ∈ ordinary n)
    (hdp : r ∣ p+1) (hdq : r ∣ q+1) : p = q := by
  obtain ⟨hpf, _, ep⟩ := mem_filter.mp hp
  obtain ⟨hqf, _, eq⟩ := mem_filter.mp hq
  obtain ⟨hrf, hr2, er⟩ := mem_filter.mp hr
  exact single_donor hn (Nat.prime_of_mem_primeFactors hrf) hr2 er hpf hqf
    (by simpa [ep, Nat.add_comm] using hdp) (by simpa [eq, Nat.add_comm] using hdq)

/-- The product bound applies to any subset of ordinary primes, choosing only
children inside that subset. -/
theorem inverse_ge_terminal_deficit {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : S ⊆ ordinary n) :
    1 - ∑ p ∈ terminalsIn S, terminalLoss p ≤ ∏ p ∈ S, inverseFactor p := by
  classical
  let c (p : ℕ) := if h : (childrenIn S p).Nonempty then h.choose else 0
  have h0 : 0 ∉ S := by
    intro hz
    exact (ordinary_prime_odd (hS hz)).1.ne_zero rfl
  have hc (p : ℕ) : c p ∈ S ↔ (childrenIn S p).Nonempty := by
    by_cases h : (childrenIn S p).Nonempty
    · have hs := (mem_filter.mp h.choose_spec).1
      simp only [c, dif_pos h]
      exact ⟨fun _ => h, fun _ => hs⟩
    · simp [c, h, h0]
  have hcd (p : ℕ) (hp : c p ∈ S) : c p ∣ p+1 := by
    have h := (hc p).mp hp
    simpa only [c, dif_pos h] using (mem_filter.mp h.choose_spec).2
  have hprod := Erdos1052LeafWeights.product_ge_terminals S c
    (fun p hp => (ordinary_prime_odd (hS hp)).1.one_lt)
    (fun p hp hq => ordinary_child_double (hS hp) (hS hq) (hcd p hq))
    (fun p hp q hq hcp he => by
      have hcq : c q ∈ S := he ▸ hcp
      exact same_ordinary_donor hn (hS hp) (hS hq) (hS hcp)
        (hcd p hcp) (he ▸ hcd q hcq))
  change (∏ p ∈ S.filter (fun p => c p ∉ S), ((p:ℚ)-1)/((p:ℚ)+1)) ≤
    ∏ p ∈ S, inverseFactor p at hprod
  have ht : S.filter (fun p => c p ∉ S) = terminalsIn S := by
    ext p
    simp only [terminalsIn, mem_filter, hc]
  rw [ht] at hprod
  let f (p : ℕ) : ℚ := if p ∈ terminalsIn S then terminalLoss p else 0
  have hf0 (p : ℕ) : 0 ≤ f p := by dsimp [f]; split <;> simp [terminalLoss_nonneg]
  have hf1 (p : ℕ) : f p ≤ 1 := by
    by_cases hp : p ∈ terminalsIn S
    · have hp' : (1:ℚ) ≤ p := by
        exact_mod_cast (ordinary_prime_odd (hS (mem_filter.mp hp).1)).1.one_lt.le
      simp only [f, if_pos hp, terminalLoss]
      exact (div_le_one (by positivity)).mpr (by linarith)
    · simp [f, hp]
  have hdef := product_deficit (terminalsIn S) f hf0 hf1
  have hsum : (∑ p ∈ terminalsIn S, f p) = ∑ p ∈ terminalsIn S, terminalLoss p :=
    sum_congr rfl (fun p hp => if_pos hp)
  have hprod' : (∏ p ∈ terminalsIn S, (1 - f p)) =
      ∏ p ∈ terminalsIn S, ((p:ℚ)-1)/((p:ℚ)+1) := by
    apply prod_congr rfl
    intro p hp
    simp only [f, if_pos hp, terminalLoss]
    field_simp
    ring
  rw [hsum, hprod'] at hdef
  exact hdef.trans hprod

theorem outside_inverse_ge_deficit {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (B : ℕ) :
    1 - ∑ p ∈ terminalsIn (outside n B), terminalLoss p ≤
      ∏ p ∈ outside n B, inverseFactor p :=
  inverse_ge_terminal_deficit hn _ (filter_subset _ _)

/-- An outside supplier cannot supply a target already supplied in the prefix. -/
theorem small_children_subset_free {n B p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ outside n B) : childrenIn (headOrdinary n B) p ⊆ free n B := by
  intro q hq
  obtain ⟨hqp, hd⟩ := mem_filter.mp hq
  apply mem_filter.mpr
  refine ⟨hqp, ?_⟩
  rintro ⟨r, hr, hrd⟩
  have hp' := mem_filter.mp hp
  have hq' := mem_filter.mp hqp
  have hr' := mem_filter.mp hr
  have he := same_ordinary_donor hn hp'.1 hr'.1 hq'.1 hd hrd
  omega

theorem children_head_eq_free {n B p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ outside n B) :
    childrenIn (headOrdinary n B) p = childrenIn (free n B) p := by
  apply subset_antisymm
  · intro q hq
    exact mem_filter.mpr ⟨small_children_subset_free hn hp hq, (mem_filter.mp hq).2⟩
  · intro q hq
    obtain ⟨hfree, hd⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp hfree).1, hd⟩

theorem children_product_eq_list {S : Finset ℕ} (p : ℕ) (F : List ℕ)
    (hn : F.Nodup) (hF : F.toFinset = S) :
    (∏ q ∈ childrenIn S p, q) = (F.filter (fun q => decide (q ∣ p+1))).prod := by
  have h := List.prod_toFinset id (hn.filter (fun q => decide (q ∣ p+1)))
  simpa [List.toFinset_filter, hF, childrenIn] using h

/-- Fractional charges can be summed over the free prefix vertices. Each such
vertex can be charged by at most one outside supplier. -/
theorem sum_charged_terminals_le {n B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (L : Finset ℕ) (hL : L ⊆ outside n B) (c : ℕ → ℚ)
    (hc : ∀ q ∈ free n B, 0 ≤ c q)
    (hcharge : ∀ p ∈ L, terminalLoss p ≤ ∑ q ∈ childrenIn (headOrdinary n B) p, c q) :
    (∑ p ∈ L, terminalLoss p) ≤ ∑ q ∈ free n B, c q := by
  let C := childrenIn (headOrdinary n B)
  have hdisj : (L : Set ℕ).PairwiseDisjoint C := by
    intro p hp q hq hpq
    apply disjoint_left.mpr
    intro r hr hs
    obtain ⟨hrp, hd⟩ := mem_filter.mp hr
    have hds := (mem_filter.mp hs).2
    apply hpq
    exact same_ordinary_donor hn (mem_filter.mp (hL hp)).1 (mem_filter.mp (hL hq)).1
      (mem_filter.mp hrp).1 hd hds
  have hsubset : L.biUnion C ⊆ free n B := by
    intro q hq
    obtain ⟨p, hp, hchild⟩ := mem_biUnion.mp hq
    exact small_children_subset_free hn (hL hp) hchild
  calc
    _ ≤ ∑ p ∈ L, ∑ q ∈ C p, c q := sum_le_sum hcharge
    _ = ∑ q ∈ L.biUnion C, c q := (sum_biUnion hdisj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsubset (fun q hq _ => hc q hq)

theorem equal_share_suffices (C : Finset ℕ) (hC : C.Nonempty) (x : ℚ) (c : ℕ → ℚ)
    (hc : ∀ q ∈ C, x/(C.card:ℚ) ≤ c q) :
    x ≤ ∑ q ∈ C, c q := by
  have hpos : (0:ℚ) < C.card := by exact_mod_cast card_pos.mpr hC
  calc
    x = ∑ _ ∈ C, x/(C.card:ℚ) := by simp; field_simp
    _ ≤ _ := sum_le_sum hc

private theorem odd_shift_prime_mem {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ ordinary n) (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p+1) :
    q ∈ n.primeFactors := by
  obtain ⟨hpf, _, he⟩ := mem_filter.mp hp
  have hdp : q ∣ block n p := by simpa [block, he, Nat.add_comm] using hd
  have ht := hdp.trans (dvd_prod_of_mem (block n) hpf)
  change q ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) at ht
  rw [prod_eq_two_mul hn] at ht
  have hnq := (hq.dvd_mul.mp ht).resolve_left (fun d =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d))
  exact Nat.mem_primeFactors.mpr ⟨hq, hnq, hn.2.ne'⟩

private theorem shift_prime_ordinary_or_repeated {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ ordinary n) (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p+1) :
    q ∈ ordinary n ∨ q ∈ Erdos1052LeafWeights.repeated n := by
  have hqN := odd_shift_prime_mem hn hp hq hq2 hd
  by_cases eq : n.factorization q = 1
  · exact Or.inl (mem_filter.mpr ⟨hqN, hq2, eq⟩)
  · have hpos := hq.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hqN)
    apply Or.inr
    apply (Erdos1052LeafWeights.mem_repeated hn.2.ne').mpr
    exact ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩

theorem terminal_shift_support_subset {n B p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ terminalsIn (outside n B)) :
    (p+1).primeFactors ⊆ insert 2 (headOrdinary n B ∪ Erdos1052LeafWeights.repeated n) := by
  obtain ⟨hout, hlarge⟩ := mem_filter.mp hp
  have hpOrd := (mem_filter.mp hout).1
  intro q hq
  have hq' := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  by_cases hq2 : q = 2
  · exact mem_insert.mpr (Or.inl hq2)
  · apply mem_insert_of_mem
    rcases shift_prime_ordinary_or_repeated hn hpOrd hq' hq2 hd with ho | hr
    · apply mem_union_left
      have hle : q ≤ B := by
        by_contra! h
        exact hlarge ⟨q, mem_filter.mpr ⟨mem_filter.mpr ⟨ho, h⟩, hd⟩⟩
      exact mem_filter.mpr ⟨ho, hle⟩
    · exact mem_union_right _ hr

/-- A prime above the prefix can occur in a terminal shift only as a
repeated base. -/
theorem terminal_shift_avoids_prime {n B p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ terminalsIn (outside n B))
    (hq : q.Prime) (hq2 : q ≠ 2) (hBq : B < q)
    (hnq : q ∉ Erdos1052LeafWeights.repeated n) : ¬q ∣ p+1 := by
  intro hd
  have hP := Nat.mem_primeFactors.mpr ⟨hq, hd, (by omega : p+1 ≠ 0)⟩
  rcases mem_insert.mp (terminal_shift_support_subset hn hp hP) with heq | hu
  · exact hq2 heq
  · rcases mem_union.mp hu with ho | hr
    · exact (not_le_of_gt hBq) (mem_filter.mp ho).2
    · exact hnq hr

theorem empty_terminal_shift_subset {n B p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ emptyTerminals n B) :
    (p+1).primeFactors ⊆ insert 2 (Erdos1052LeafWeights.repeated n) := by
  obtain ⟨ht, hsmall⟩ := mem_filter.mp hp
  have hsub := terminal_shift_support_subset hn ht
  intro q hq
  rcases mem_insert.mp (hsub hq) with h2 | hqr
  · exact mem_insert.mpr (Or.inl h2)
  · rcases mem_union.mp hqr with hhead | hrep
    · exact (hsmall ⟨q, mem_filter.mpr ⟨hhead, Nat.dvd_of_mem_primeFactors hq⟩⟩).elim
    · exact mem_insert_of_mem hrep

theorem pure_shift_support_subset_free {n B p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ outside n B) (hsub : (p+1).primeFactors ⊆ insert 2 (headOrdinary n B)) :
    (p+1).primeFactors ⊆ insert 2 (free n B) := by
  intro q hq
  rcases mem_insert.mp (hsub hq) with h2 | hhead
  · exact mem_insert.mpr (Or.inl h2)
  · exact mem_insert_of_mem (small_children_subset_free hn hp
      (mem_filter.mpr ⟨hhead, Nat.dvd_of_mem_primeFactors hq⟩))

theorem short_terminal_shift_subset_free {n B K p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ q ∈ Erdos1052LeafWeights.repeated n, K < q)
    (hp : p ∈ terminalsIn (outside n B)) (hK : p ≤ K) :
    (p+1).primeFactors ⊆ insert 2 (free n B) := by
  have hpOut := (mem_filter.mp hp).1
  have hpOrd := (mem_filter.mp hpOut).1
  obtain ⟨hpr, hp2⟩ := ordinary_prime_odd hpOrd
  apply pure_shift_support_subset_free hn hpOut
  intro q hq
  rcases mem_insert.mp (terminal_shift_support_subset hn hp hq) with h2 | hqR
  · exact mem_insert.mpr (Or.inl h2)
  · rcases mem_union.mp hqR with hhead | hre
    · exact mem_insert_of_mem hhead
    · obtain ⟨hprime, hne, _⟩ := (Erdos1052LeafWeights.mem_repeated hn.2.ne').mp hre
      have hdouble := odd_child_double (hpr.odd_of_ne_two hp2) hprime hne
        (Nat.dvd_of_mem_primeFactors hq)
      have hqK := hrep q hre
      omega

theorem next_ordinary_is_terminal {n B p : ℕ} (hp : p ∈ outside n B)
    (hmin : ∀ q ∈ outside n B, p ≤ q) :
    p ∈ terminalsIn (outside n B) := by
  apply mem_filter.mpr
  refine ⟨hp, ?_⟩
  rintro ⟨q, hq⟩
  obtain ⟨hqOut, hd⟩ := mem_filter.mp hq
  have hdouble := ordinary_child_double (mem_filter.mp hp).1 (mem_filter.mp hqOut).1 hd
  have hqpos := (ordinary_prime_odd (mem_filter.mp hqOut).1).1.two_le
  have h := hmin q hqOut
  omega

theorem ordinary_shift_factorization_le {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ ordinary n) (hq : q ∈ ordinary n) : (p+1).factorization q ≤ 1 := by
  obtain ⟨hpf, _, ep⟩ := mem_filter.mp hp
  obtain ⟨hqf, hq2, eq⟩ := mem_filter.mp hq
  have hprime := Nat.prime_of_mem_primeFactors hqf
  by_contra! h
  have hd : q^2 ∣ p+1 := (hprime.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  have hdp : q^2 ∣ block n p := by simpa [block, ep, Nat.add_comm] using hd
  have ht := hdp.trans (dvd_prod_of_mem (block n) hpf)
  change q^2 ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) at ht
  rw [prod_eq_two_mul hn] at ht
  have hh := (hprime.pow_dvd_iff_le_factorization
    (Nat.mul_ne_zero (by decide : (2:ℕ) ≠ 0) hn.2.ne')).mp ht
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add, eq] at hh
  omega

theorem pure_shift_factorization {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ ordinary n) (S : Finset ℕ) (hS : S ⊆ ordinary n)
    (hsub : (p+1).primeFactors ⊆ insert 2 S) :
    ∃ a : ℕ, 0 < a ∧ p+1 = 2^a * ∏ q ∈ childrenIn S p, q := by
  let C := childrenIn S p
  have hS' : C ⊆ ordinary n := fun q hq => hS (mem_filter.mp hq).1
  have h2n : 2 ∉ C := by
    intro h
    exact (ordinary_prime_odd (hS' h)).2 rfl
  obtain ⟨hp', hp2⟩ := ordinary_prime_odd hp
  have hd2 : 2 ∣ p+1 := even_iff_two_dvd.mp (hp'.odd_of_ne_two hp2).add_one
  have h2 : 2 ∈ (p+1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd2, by omega⟩
  have hEq : (p+1).primeFactors = insert 2 C := by
    apply subset_antisymm
    · intro q hq
      rcases mem_insert.mp (hsub hq) with hq2 | hs
      · exact mem_insert.mpr (Or.inl hq2)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hs, Nat.dvd_of_mem_primeFactors hq⟩)
    · intro q hq
      rcases mem_insert.mp hq with rfl | hC
      · exact h2
      · exact Nat.mem_primeFactors.mpr ⟨(ordinary_prime_odd (hS' hC)).1,
          (mem_filter.mp hC).2, by omega⟩
  have he (q : ℕ) (hq : q ∈ C) : (p+1).factorization q = 1 := by
    have hpr := (ordinary_prime_odd (hS' hq)).1
    have hpos := hpr.factorization_pos_of_dvd (by omega) (mem_filter.mp hq).2
    have hle := ordinary_shift_factorization_le hn hp (hS' hq)
    omega
  refine ⟨(p+1).factorization 2,
    Nat.prime_two.factorization_pos_of_dvd (by omega) hd2, ?_⟩
  calc
    _ = ∏ q ∈ (p+1).primeFactors, q^(p+1).factorization q :=
      Nat.prod_primeFactors_pow_factorization (n := p+1) (by omega)
    _ = 2 ^ (p+1).factorization 2 * ∏ q ∈ C, q := by
      rw [hEq, prod_insert h2n]
      congr 1
      exact prod_congr rfl (fun q hq => by rw [he q hq, pow_one])

/-- The minimal ordinary prime above the current threshold is an admissible
next candidate when no repeated prime is below the certificate bound. -/
theorem next_ordinary_shift_product {n B K p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ q ∈ Erdos1052LeafWeights.repeated n, K < q)
    (hp : p ∈ outside n B) (hK : p ≤ K)
    (hmin : ∀ q ∈ outside n B, p ≤ q) :
    ∃ a : ℕ, 0 < a ∧ p+1 = 2^a * ∏ q ∈ childrenIn (free n B) p, q := by
  apply pure_shift_factorization hn (mem_filter.mp hp).1
    (free n B) (fun q hq => (mem_filter.mp (mem_filter.mp hq).1).1)
  exact short_terminal_shift_subset_free hn hrep (next_ordinary_is_terminal hp hmin) hK

theorem pure_terminal_is_mersenne {n B p : ℕ} (hp : p ∈ pureTerminals n B) :
    ∃ a : ℕ, p+1 = 2^a := by
  obtain ⟨hE, hsub⟩ := mem_filter.mp hp
  have ho : p ∈ ordinary n :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hE).1).1).1
  obtain ⟨hpr, hp2⟩ := ordinary_prime_odd ho
  have hd : 2 ∣ p+1 := even_iff_two_dvd.mp (hpr.odd_of_ne_two hp2).add_one
  have h2 : 2 ∈ (p+1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, by omega⟩
  have he : (p+1).primeFactors = {2} :=
    subset_antisymm hsub (singleton_subset_iff.mpr h2)
  refine ⟨(p+1).factorization 2, ?_⟩
  have h := Nat.prod_primeFactors_pow_factorization (n := p+1) (by omega)
  simpa only [he, prod_singleton] using h

theorem mixed_terminal_loss_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (B : ℕ)
    (ht : (∑ r ∈ Erdos1052LeafWeights.repeated n, (1:ℚ)/r) < 1) :
    (∑ p ∈ mixedTerminals n B, terminalLoss p) ≤
      2*(∑ r ∈ Erdos1052LeafWeights.repeated n, (1:ℚ)/r) /
        (1 - ∑ r ∈ Erdos1052LeafWeights.repeated n, (1:ℚ)/r) := by
  apply Erdos1052Leaf.smooth_leaf_loss_le _ _
  · intro r hr
    have h := (Erdos1052LeafWeights.mem_repeated hn.2.ne').mp hr
    exact ⟨h.1, h.2.1⟩
  · intro p hp
    obtain ⟨hE, hnot⟩ := mem_filter.mp hp
    have ho : p ∈ ordinary n :=
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hE).1).1).1
    obtain ⟨hpr, hp2⟩ := ordinary_prime_odd ho
    have hsub := empty_terminal_shift_subset hn hE
    refine ⟨hpr.odd_of_ne_two hp2, hsub, ?_⟩
    have hex : ∃ r ∈ (p+1).primeFactors, r ≠ 2 := by
      by_contra! h
      exact hnot (fun r hr => mem_singleton.mpr (h r hr))
    obtain ⟨r, hr, hr2⟩ := hex
    exact ⟨r, (mem_insert.mp (hsub hr)).resolve_left hr2, Nat.dvd_of_mem_primeFactors hr⟩
  · exact ht

/-- The whole outside loss consists of pure Mersenne terminals, mixed
terminals with no small children, and charges to the free prefix vertices. -/
theorem outside_inverse_ge_charged {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (B : ℕ)
    (t : ℚ) (ht : t = ∑ r ∈ Erdos1052LeafWeights.repeated n, (1:ℚ)/r) (ht1 : t < 1)
    (c : ℕ → ℚ) (hc : ∀ q ∈ free n B, 0 ≤ c q)
    (hcharge : ∀ p ∈ boundaryTerminals n B,
      terminalLoss p ≤ ∑ q ∈ childrenIn (headOrdinary n B) p, c q) :
    1 - (∑ p ∈ pureTerminals n B, terminalLoss p) - 2*t/(1-t) -
        (∑ q ∈ free n B, c q) ≤ ∏ p ∈ outside n B, inverseFactor p := by
  have hboundary := sum_charged_terminals_le hn (boundaryTerminals n B)
    (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1) c hc hcharge
  have hmixed := mixed_terminal_loss_le hn B (ht ▸ ht1)
  rw [← ht] at hmixed
  have hsplit :
      (∑ p ∈ boundaryTerminals n B, terminalLoss p) +
        (∑ p ∈ emptyTerminals n B, terminalLoss p) =
      ∑ p ∈ terminalsIn (outside n B), terminalLoss p :=
    sum_filter_add_sum_filter_not _ _ _
  have hsplit' :
      (∑ p ∈ pureTerminals n B, terminalLoss p) +
        (∑ p ∈ mixedTerminals n B, terminalLoss p) =
      ∑ p ∈ emptyTerminals n B, terminalLoss p :=
    sum_filter_add_sum_filter_not _ _ _
  linarith only [outside_inverse_ge_deficit hn B, hboundary, hmixed, hsplit, hsplit']

/-- Outside terminals whose odd factors all lie in the prefix. -/
def closedTerminals (n B : ℕ) : Finset ℕ :=
  (terminalsIn (outside n B)).filter (fun p => (p+1).primeFactors ⊆ insert 2 (headOrdinary n B))

def pureBoundary (n B : ℕ) : Finset ℕ :=
  (closedTerminals n B).filter (fun p => (childrenIn (headOrdinary n B) p).Nonempty)

def mixedWithRepeated (n B : ℕ) : Finset ℕ :=
  (terminalsIn (outside n B)).filter (fun p => ¬(p+1).primeFactors ⊆ insert 2 (headOrdinary n B))

theorem pure_boundary_shift_product {n B p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ pureBoundary n B) :
    ∃ a : ℕ, 0 < a ∧ p+1 = 2^a * ∏ q ∈ childrenIn (free n B) p, q := by
  obtain ⟨hc, _⟩ := mem_filter.mp hp
  obtain ⟨ht, hs⟩ := mem_filter.mp hc
  have hOut := (mem_filter.mp ht).1
  apply pure_shift_factorization hn (mem_filter.mp hOut).1
    (free n B) (fun q hq => (mem_filter.mp (mem_filter.mp hq).1).1)
  exact pure_shift_support_subset_free hn hOut hs

theorem repeated_boundary_support {n B p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ mixedWithRepeated n B) :
    (p+1).primeFactors ⊆ insert 2 (free n B ∪ Erdos1052LeafWeights.repeated n) ∧
      ∃ r ∈ Erdos1052LeafWeights.repeated n, r ∣ p+1 := by
  obtain ⟨ht, hnot⟩ := mem_filter.mp hp
  have hOut := (mem_filter.mp ht).1
  have hsup := terminal_shift_support_subset hn ht
  constructor
  · intro r hr
    rcases mem_insert.mp (hsup hr) with h2 | hu
    · exact mem_insert.mpr (Or.inl h2)
    · rcases mem_union.mp hu with hh | hR
      · exact mem_insert_of_mem (mem_union_left _
          (small_children_subset_free hn hOut (mem_filter.mpr ⟨hh, Nat.dvd_of_mem_primeFactors hr⟩)))
      · exact mem_insert_of_mem (mem_union_right _ hR)
  · by_contra! h
    apply hnot
    intro r hr
    rcases mem_insert.mp (hsup hr) with h2 | hu
    · exact mem_insert.mpr (Or.inl h2)
    · rcases mem_union.mp hu with hh | hR
      · exact mem_insert_of_mem hh
      · exact (h r hR (Nat.dvd_of_mem_primeFactors hr)).elim

private theorem pure_terminals_eq_closed_no_small (n B : ℕ) :
    pureTerminals n B = (closedTerminals n B).filter
      (fun p => ¬(childrenIn (headOrdinary n B) p).Nonempty) := by
  ext p
  constructor
  · intro hp
    obtain ⟨he, hsub⟩ := mem_filter.mp hp
    obtain ⟨ht, hs⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨ht, ?_⟩, hs⟩
    intro q hq
    exact mem_insert.mpr (Or.inl (mem_singleton.mp (hsub hq)))
  · intro hp
    obtain ⟨hc, hs⟩ := mem_filter.mp hp
    obtain ⟨ht, hsub⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨ht, hs⟩, ?_⟩
    intro q hq
    rcases mem_insert.mp (hsub hq) with h2 | hh
    · exact mem_singleton.mpr h2
    · exact (hs ⟨q, mem_filter.mpr ⟨hh, Nat.dvd_of_mem_primeFactors hq⟩⟩).elim

/-- An independently supplied bound on all mixed terminals can be used
together with charges on the closed non-Mersenne terminals. -/
theorem outside_inverse_ge_pure_charged {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (B : ℕ)
    (M : ℚ) (hmixed : (∑ p ∈ mixedWithRepeated n B, terminalLoss p) ≤ M)
    (c : ℕ → ℚ) (hc : ∀ q ∈ free n B, 0 ≤ c q)
    (hcharge : ∀ p ∈ pureBoundary n B,
      terminalLoss p ≤ ∑ q ∈ childrenIn (headOrdinary n B) p, c q) :
    1 - (∑ p ∈ pureTerminals n B, terminalLoss p) - M -
        (∑ q ∈ free n B, c q) ≤ ∏ p ∈ outside n B, inverseFactor p := by
  have hboundary := sum_charged_terminals_le hn (pureBoundary n B)
    (fun p hp => (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1) c hc hcharge
  have hsplit :
      (∑ p ∈ closedTerminals n B, terminalLoss p) +
        (∑ p ∈ mixedWithRepeated n B, terminalLoss p) =
      ∑ p ∈ terminalsIn (outside n B), terminalLoss p :=
    sum_filter_add_sum_filter_not _ _ _
  have hsplit' :
      (∑ p ∈ pureBoundary n B, terminalLoss p) +
        (∑ p ∈ pureTerminals n B, terminalLoss p) =
      ∑ p ∈ closedTerminals n B, terminalLoss p := by
    rw [pure_terminals_eq_closed_no_small]
    exact sum_filter_add_sum_filter_not _ _ _
  linarith only [outside_inverse_ge_deficit hn B, hboundary, hmixed, hsplit, hsplit']

#print axioms outside_inverse_ge_deficit
#print axioms sum_charged_terminals_le
#print axioms outside_inverse_ge_charged
#print axioms next_ordinary_shift_product
#print axioms outside_inverse_ge_pure_charged

end Erdos1052Prefix
