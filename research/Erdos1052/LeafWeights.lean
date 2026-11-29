import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasLehmer

/-! A product bound for a finite ordinary-prime forest. The weights at the
chosen children cancel by injectivity, leaving only terminal losses. -/
namespace Erdos1052LeafWeights

open Finset

private def weight (p : ℕ) : ℚ := ((p : ℚ) - 1) / p
def terminalLoss (p : ℕ) : ℚ := 2 / ((p : ℚ) + 1)
def terminalFactor (p : ℕ) : ℚ := ((p : ℚ) - 1) / ((p : ℚ) + 1)

/-- An injective choice of child cancels its weight against the product of
all vertex weights. The remaining lower bound charges only terminals. -/
theorem product_ge_weighted_terminals (S : Finset ℕ) (child : ℕ → ℕ) (w : ℕ → ℚ)
    (hw : ∀ p ∈ S, 0 < w p ∧ w p ≤ 1)
    (hstep : ∀ p ∈ S, child p ∈ S → w (child p) ≤ w p * ((p:ℚ)/((p:ℚ)+1)))
    (hinj : ∀ p ∈ S, ∀ q ∈ S, child p ∈ S → child p = child q → p = q) :
    (∏ p ∈ S.filter (fun p => child p ∉ S), w p * ((p:ℚ)/((p:ℚ)+1))) ≤
      ∏ p ∈ S, (p:ℚ)/((p:ℚ)+1) := by
  let A := S.filter (fun p => child p ∈ S)
  let L := S.filter (fun p => child p ∉ S)
  let g (p : ℕ) := w p * ((p:ℚ)/((p:ℚ)+1))
  let f (p : ℕ) := if child p ∈ S then w (child p) else g p
  have hg (p : ℕ) (hp : p ∈ S) : 0 ≤ g p := mul_nonneg (hw p hp).1.le (by positivity)
  have hpoint (p : ℕ) (hp : p ∈ S) : f p ≤ g p := by
    by_cases hc : child p ∈ S
    · simpa [f,hc,g] using hstep p hp hc
    · simp [f,hc]
  have hnonneg (p : ℕ) (hp : p ∈ S) : 0 ≤ f p := by
    by_cases hc : child p ∈ S
    · simpa [f,hc] using (hw _ hc).1.le
    · simpa [f,hc] using hg p hp
  have himage : A.image child ⊆ S := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hq).2
  have heq : ∏ p ∈ A.image child, w p = ∏ p ∈ A, w (child p) :=
    prod_image (fun p hp q hq eq =>
      hinj p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 (mem_filter.mp hp).2 eq)
  have wsub : (∏ p ∈ S, w p) ≤ ∏ p ∈ A.image child, w p :=
    prod_le_prod_of_subset_of_le_one himage
      (fun p hp => (hw p hp).1.le) (fun p hp _ => (hw p hp).2)
  have hfactor : (∏ p ∈ A, w (child p)) * (∏ p ∈ L, g p) =
      ∏ p ∈ S, f p := by
    rw [← prod_filter_mul_prod_filter_not S (fun p => child p ∈ S) f]
    congr 1
    · apply prod_congr rfl
      intro p hp
      simp [f,(mem_filter.mp hp).2]
    · apply prod_congr rfl
      intro p hp
      simp [f,(mem_filter.mp hp).2]
  have hL : 0 ≤ ∏ p ∈ L, g p := prod_nonneg (fun p hp => hg p (mem_filter.mp hp).1)
  apply le_of_mul_le_mul_left ?_ (prod_pos (fun p hp => (hw p hp).1))
  calc
    _ ≤ (∏ p ∈ A.image child, w p) * ∏ p ∈ L, g p := mul_le_mul_of_nonneg_right wsub hL
    _ = ∏ p ∈ S, f p := by rw [heq,hfactor]
    _ ≤ ∏ p ∈ S, g p := prod_le_prod hnonneg hpoint
    _ = _ := prod_mul_distrib

/-- With the weights (p-1)/p, only the terminal factors (p-1)/(p+1)
remain. The proof has no bound on the depth or number of branches. -/
theorem product_ge_terminals (S : Finset ℕ) (child : ℕ → ℕ)
    (hp : ∀ p ∈ S, 1 < p)
    (hdouble : ∀ p ∈ S, child p ∈ S → 2 * child p ≤ p + 1)
    (hinj : ∀ p ∈ S, ∀ q ∈ S, child p ∈ S → child p = child q → p = q) :
    (∏ p ∈ S.filter (fun p => child p ∉ S), terminalFactor p) ≤
      ∏ p ∈ S, (p : ℚ) / ((p : ℚ) + 1) := by
  have hpos (p : ℕ) (h : p ∈ S) : (1 : ℚ) < p := by exact_mod_cast hp p h
  have hw (p : ℕ) (h : p ∈ S) : 0 < weight p ∧ weight p ≤ 1 := by
    have hh := hpos p h
    unfold weight
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have heq (p : ℕ) (h : p ∈ S) :
      weight p * ((p : ℚ) / ((p : ℚ) + 1)) = terminalFactor p := by
    have hh := hpos p h
    unfold weight terminalFactor
    field_simp
  have hstep (p : ℕ) (h : p ∈ S) (hc : child p ∈ S) :
      weight (child p) ≤ weight p * ((p : ℚ) / ((p : ℚ) + 1)) := by
    rw [heq p h]
    have hq0 : (0:ℚ) < child p := by have := hpos _ hc; linarith
    have hineq : 2 * (child p : ℚ) ≤ p + 1 := by exact_mod_cast hdouble p h hc
    unfold weight terminalFactor
    apply (div_le_div_iff₀ hq0 (by positivity)).mpr
    nlinarith only [hineq]
  have h := product_ge_weighted_terminals S child weight hw hstep hinj
  have hL : (∏ p ∈ S.filter (fun p => child p ∉ S), terminalFactor p) =
      ∏ p ∈ S.filter (fun p => child p ∉ S), weight p * ((p:ℚ)/((p:ℚ)+1)) :=
    prod_congr rfl (fun p hp => (heq p (mem_filter.mp hp).1).symm)
  exact hL.le.trans h

def ordinary (n : ℕ) := (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)

def repeated (n : ℕ) := (n.primeFactors.erase 2).filter (fun p => p^2 ∣ n)

def terminals (n : ℕ) := (ordinary n).filter (fun p => (p+1).primeFactors ⊆ insert 2 (repeated n))

theorem mem_ordinary {n p : ℕ} : p ∈ ordinary n ↔
    p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 := by
  simp only [ordinary, mem_filter, mem_erase]
  tauto

theorem mem_repeated {n p : ℕ} (hn : n ≠ 0) : p ∈ repeated n ↔
    p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n := by
  simp only [repeated, mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨hp2, hpf⟩, hd⟩
    exact ⟨Nat.prime_of_mem_primeFactors hpf, hp2, hd⟩
  · rintro ⟨hp, hp2, hd⟩
    exact ⟨⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd, hn⟩⟩, hd⟩

theorem terminal_deficit (L : Finset ℕ) (hpos : ∀ p ∈ L, 1 ≤ p) :
    1 - ∑ p ∈ L, terminalLoss p ≤ ∏ p ∈ L, terminalFactor p := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L hq ih =>
    rw [prod_insert hq, sum_insert hq]
    have hl (p : ℕ) : 0 ≤ terminalLoss p := by unfold terminalLoss; positivity
    have hL := sum_nonneg (s := L) (fun p _ => hl p)
    have hqpos : (1 : ℚ) ≤ q := by exact_mod_cast hpos q (mem_insert_self ..)
    have eq : terminalFactor q = 1 - terminalLoss q := by
      unfold terminalFactor terminalLoss
      field_simp
      ring
    rw [eq]
    have h0 : 0 ≤ 1 - terminalLoss q := by
      unfold terminalLoss
      have hm := (div_le_one (by positivity : 0 < (q : ℚ) + 1)).mpr
        (by linarith : (2 : ℚ) ≤ q + 1)
      linarith
    have hh := ih (fun p hp => hpos p (mem_insert_of_mem hp))
    nlinarith only [mul_le_mul_of_nonneg_left hh h0, mul_nonneg (hl q) hL]

/-- For the ordinary prime factors, all losses can be charged to those
whose shifted values have prime factors only among 2 and the repeated bases. -/
theorem inverse_ordinary_ge_terminal_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ terminals n, terminalFactor p) ≤
      ∏ p ∈ ordinary n, (p : ℚ) / ((p : ℚ) + 1) := by
  have ht : 2 ∣ n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  obtain ⟨g, f, _⟩ := Erdos1052PathCount.forest hn (fun p => mem_repeated (p := p) hn.2.ne') ht (n+1)
  obtain ⟨fprime, froots, finj, fdouble, _⟩ := f
  have same : ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p < n+1)) = ordinary n := by
    ext p
    simp only [ordinary, mem_filter]
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · intro h
      have hle := Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors (mem_erase.mp h.1).2)
      exact ⟨h.1, h.2, by omega⟩
  let P := (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p < n+1)
  let L := P.filter (fun p => g p ∉ P)
  change P = ordinary n at same
  have hsub : L ⊆ terminals n := by
    intro p hp
    have h := froots hp
    change p ∈ P.filter (fun q => (q+1).primeFactors ⊆ insert 2 (repeated n)) at h
    simpa [terminals, ← same] using h
  have hprod := product_ge_terminals P g (fun p hp => (fprime p hp).1.one_lt) fdouble finj
  have hpos (p : ℕ) (hp : p ∈ terminals n) : (1 : ℚ) ≤ p := by
    have hpf := (mem_ordinary.mp (mem_filter.mp hp).1).1
    exact_mod_cast (Nat.prime_of_mem_primeFactors hpf).one_lt.le
  calc
    _ ≤ ∏ p ∈ L, terminalFactor p := by
      apply prod_le_prod_of_subset_of_le_one hsub
      · intro p hp
        have h := hpos p hp
        unfold terminalFactor
        positivity
      · intro p hp _
        unfold terminalFactor
        exact (div_le_one (by positivity)).mpr (by linarith)
    _ ≤ _ := by simpa [L, ← same] using hprod

theorem inverse_ordinary_ge_terminal_deficit {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 - ∑ p ∈ terminals n, 2 / ((p : ℚ) + 1) ≤
      ∏ p ∈ ordinary n, (p : ℚ) / ((p : ℚ) + 1) := by
  refine (terminal_deficit (terminals n) ?_).trans (inverse_ordinary_ge_terminal_product hn)
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (mem_ordinary.mp (mem_filter.mp hp).1).1).one_lt.le

#print axioms inverse_ordinary_ge_terminal_deficit

private theorem odd_mersenne_exponent {p : ℕ} (hp : p.Prime) (hne : p ≠ 3)
    (hpow : ∃ a : ℕ, p + 1 = 2^a) : ∃ j : ℕ, p + 1 = 2^(2*j+3) := by
  obtain ⟨a, ha⟩ := hpow
  have hme : mersenne a = p := by unfold mersenne; omega
  have hap : a.Prime := Nat.Prime.of_mersenne (hme ▸ hp)
  have hn2 : a ≠ 2 := by
    intro he
    have hp3 : p = 3 := by rw [he] at ha; omega
    exact hne hp3
  obtain ⟨k, hk⟩ := hap.odd_of_ne_two hn2
  have ha2 := hap.two_le
  exact ⟨k-1, by rw [ha]; congr 1; omega⟩

private theorem shifted_geometric_loss (L : Finset ℕ) (b : ℕ)
    (hex : ∀ p ∈ L, ∃ j : ℕ, p+1 = 2^(2*j+b)) :
    (∑ p ∈ L, 2 / ((p : ℚ) + 1)) ≤ (2 / (2 : ℚ)^b) * (4/3) := by
  classical
  let index (p : ℕ) := if hp : p ∈ L then (hex p hp).choose else 0
  have hindex (p : ℕ) (hp : p ∈ L) : p + 1 = 2^(2*index p+b) := by
    simpa only [index, dif_pos hp] using (hex p hp).choose_spec
  have hi : Set.InjOn index ↑L := by
    intro p hp q hq eq
    have ep := hindex p hp
    have eq' := hindex q hq
    rw [eq, ← eq'] at ep
    omega
  have hb := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.geom_inv_le
    (z := 4) (by decide) (L.image index)
  calc
    _ = (2 / (2:ℚ)^b) * ∑ j ∈ L.image index, (1 / (4 : ℚ))^j := by
      rw [sum_image hi, mul_sum]
      apply sum_congr rfl
      intro p hp
      have hq : (p : ℚ) + 1 = (2:ℚ)^(2*index p+b) := by exact_mod_cast hindex p hp
      rw [hq, pow_add, pow_mul, div_pow, one_pow]
      norm_num
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hb (by positivity)).trans (by norm_num)

/-- Pure Mersenne terminals other than 3 have odd binary exponent at least
three, which gives a finite geometric bound on their total loss. -/
theorem pure_mersenne_loss_le (L : Finset ℕ)
    (hprime : ∀ p ∈ L, p.Prime) (hthree : 3 ∉ L)
    (hpure : ∀ p ∈ L, ∃ a : ℕ, p + 1 = 2^a) :
    (∑ p ∈ L, 2 / ((p : ℚ) + 1)) ≤ 1/3 := by
  have h := shifted_geometric_loss L 3 (fun p hp =>
    odd_mersenne_exponent (hprime p hp) (fun e => hthree (e ▸ hp)) (hpure p hp))
  norm_num at h ⊢
  exact h

/-- Isolating the leaf 7 sharpens the pure terminal product when 3 is absent. -/
theorem pure_mersenne_product_ge (L : Finset ℕ)
    (hprime : ∀ p ∈ L, p.Prime) (hthree : 3 ∉ L)
    (hpure : ∀ p ∈ L, ∃ a : ℕ, p + 1 = 2^a) :
    (11:ℚ)/16 ≤ ∏ p ∈ L, terminalFactor p := by
  let T := L.erase 7
  have hl (p : ℕ) (hp : p ∈ T) : p ∈ L := (mem_erase.mp hp).2
  have ht : (∑ p ∈ T, 2 / ((p : ℚ) + 1)) ≤ 1/12 := by
    have h := shifted_geometric_loss T 5 (fun p hp => by
      obtain ⟨j, hj⟩ := odd_mersenne_exponent (hprime p (hl p hp))
        (fun e => hthree (e ▸ hl p hp)) (hpure p (hl p hp))
      have hj0 : j ≠ 0 := by
        intro he
        rw [he] at hj
        have h7 : p = 7 := by norm_num at hj; omega
        exact (mem_erase.mp hp).1 h7
      exact ⟨j-1, by rw [hj]; congr 1; omega⟩)
    norm_num at h ⊢
    exact h
  have hdef := terminal_deficit T (fun p hp => (hprime p (hl p hp)).one_lt.le)
  unfold terminalLoss at hdef
  have hlo : (11:ℚ)/12 ≤ ∏ p ∈ T, terminalFactor p := by linarith
  by_cases h7 : 7 ∈ L
  · calc
      _ = ((11:ℚ)/12) * terminalFactor 7 := by norm_num [terminalFactor]
      _ ≤ (∏ p ∈ T, terminalFactor p) * terminalFactor 7 :=
        mul_le_mul_of_nonneg_right hlo (by norm_num [terminalFactor])
      _ = _ := prod_erase_mul _ _ h7
  · have he : T = L := erase_eq_of_notMem h7
    rw [he] at hlo
    linarith

#print axioms pure_mersenne_product_ge

end Erdos1052LeafWeights
