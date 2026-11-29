import LeafWeights
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-! A stronger terminal weight at 7 when 3 is absent. -/

namespace Erdos1052LeafWeights

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_none)

private def improvedWeight (p : ℕ) : ℚ :=
  if p = 7 then 51 / 56 else if p = 13 then 51 / 52 else ((p : ℚ) - 1) / p

def improvedTerminalFactor (p : ℕ) : ℚ :=
  if p = 7 then 51 / 64 else terminalFactor p

private theorem improvedWeight_bounds {p : ℕ} (hp : 1 < p) :
    0 < improvedWeight p ∧ improvedWeight p ≤ 1 := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  unfold improvedWeight
  split
  · norm_num
  · split
    · norm_num
    · exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

private theorem old_weight_le_improved (p : ℕ) : ((p : ℚ) - 1) / p ≤ improvedWeight p := by
  by_cases h7 : p = 7
  · subst p
    norm_num [improvedWeight]
  by_cases h13 : p = 13
  · subst p
    norm_num [improvedWeight]
  simp [improvedWeight, h7, h13]

private theorem terminalFactor_le_weighted {p : ℕ} (hp : 0 < p) :
    terminalFactor p ≤ improvedWeight p * ((p : ℚ) / ((p : ℚ) + 1)) := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  calc
    terminalFactor p = (((p : ℚ) - 1) / p) * ((p : ℚ) / ((p : ℚ) + 1)) := by
      unfold terminalFactor
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (old_weight_le_improved p) (by positivity)

private theorem improvedTerminalFactor_le_weighted {p : ℕ} (hp : 0 < p) :
    improvedTerminalFactor p ≤ improvedWeight p * ((p : ℚ) / ((p : ℚ) + 1)) := by
  by_cases h7 : p = 7
  · subst p
    norm_num [improvedTerminalFactor, improvedWeight]
  · simpa only [improvedTerminalFactor, if_neg h7] using terminalFactor_le_weighted hp

theorem improvedTerminalFactor_nonneg {p : ℕ} (hp : 1 ≤ p) :
    0 ≤ improvedTerminalFactor p := by
  have hpq : (1 : ℚ) ≤ p := by exact_mod_cast hp
  unfold improvedTerminalFactor
  split
  · norm_num
  · unfold terminalFactor
    positivity

theorem improvedTerminalFactor_le_one (p : ℕ) : improvedTerminalFactor p ≤ 1 := by
  unfold improvedTerminalFactor
  split
  · norm_num
  · unfold terminalFactor
    exact (div_le_one (by positivity)).mpr (by linarith)

private theorem parent_of_seven {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hmod : p % 3 = 1)
    (hd : 7 ∣ p + 1) : p = 13 ∨ 55 ≤ p := by
  have h2 := even_iff_two_dvd.mp (hp.odd_of_ne_two hp2).add_one
  have h14 : 14 ∣ p + 1 := (by decide : (2 : ℕ).Coprime 7).mul_dvd_of_dvd_of_dvd h2 hd
  obtain ⟨k, hk⟩ := h14
  omega

private theorem parent_of_thirteen {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hmod : p % 3 = 1)
    (hd : 13 ∣ p + 1) : 103 ≤ p := by
  have h2 := even_iff_two_dvd.mp (hp.odd_of_ne_two hp2).add_one
  have h26 : 26 ∣ p + 1 := (by decide : (2 : ℕ).Coprime 13).mul_dvd_of_dvd_of_dvd h2 hd
  obtain ⟨k, hk⟩ := h26
  have hcases : p = 25 ∨ 103 ≤ p := by omega
  refine hcases.resolve_left ?_
  rintro rfl
  norm_num at hp

private theorem improved_weight_step {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : p % 3 = 1) (hq : 1 < q) (hdouble : 2 * q ≤ p + 1) (hd : q ∣ p + 1) :
    improvedWeight q ≤ improvedWeight p * ((p : ℚ) / ((p : ℚ) + 1)) := by
  have hterminal := terminalFactor_le_weighted hp.pos
  by_cases h7 : q = 7
  · subst q
    rcases parent_of_seven hp hp2 hmod hd with rfl | hlo
    · norm_num [improvedWeight]
    · refine le_trans ?_ hterminal
      have hlq : (55 : ℚ) ≤ p := by exact_mod_cast hlo
      simp only [improvedWeight, terminalFactor]
      exact (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)
  by_cases h13 : q = 13
  · subst q
    have hlq : (103 : ℚ) ≤ p := by exact_mod_cast parent_of_thirteen hp hp2 hmod hd
    refine le_trans ?_ hterminal
    simp only [improvedWeight, show (13 : ℕ) ≠ 7 by decide, if_false, terminalFactor]
    exact (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hdq : 2 * (q : ℚ) ≤ p + 1 := by exact_mod_cast hdouble
  refine le_trans ?_ hterminal
  simp only [improvedWeight, if_neg h7, if_neg h13, terminalFactor]
  exact (div_le_div_iff₀ hqpos (by positivity)).mpr (by nlinarith only [hdq])

/-- If 3 is absent, the ordinary reciprocal product has a strengthened
terminal factor at 7. -/
theorem inverse_ordinary_ge_improved_terminal_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : ¬3 ∣ n) :
    (∏ p ∈ terminals n, improvedTerminalFactor p) ≤
      ∏ p ∈ ordinary n, (p : ℚ) / ((p : ℚ) + 1) := by
  have ht : 2 ∣ n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  obtain ⟨g, f, _⟩ := Erdos1052PathCount.forest hn (fun p => mem_repeated (p := p) hn.2.ne') ht (n+1)
  obtain ⟨fprime, froots, finj, fdouble, fdiv⟩ := f
  let P := (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p < n+1)
  let L := P.filter (fun p => g p ∉ P)
  have same : P = ordinary n := by
    ext p
    simp only [P, ordinary, mem_filter]
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · intro h
      have hle := Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors (mem_erase.mp h.1).2)
      exact ⟨h.1, h.2, by omega⟩
  have hsub : L ⊆ terminals n := by
    intro p hp
    have h := froots hp
    change p ∈ P.filter (fun q => (q+1).primeFactors ⊆ insert 2 (repeated n)) at h
    simpa [terminals, ← same] using h
  have hclass := branch_none hn (fun p => mem_repeated (p := p) hn.2.ne') hthree
  have hstep (p : ℕ) (hp : p ∈ P) (hq : g p ∈ P) :
      improvedWeight (g p) ≤ improvedWeight p * ((p : ℚ) / ((p : ℚ) + 1)) := by
    obtain ⟨hpf, hp2, he⟩ := mem_ordinary.mp (same ▸ hp : p ∈ ordinary n)
    exact improved_weight_step (fprime p hp).1 hp2 (hclass.2.2.1 p hpf hp2 he)
      (fprime _ hq).1.one_lt (fdouble p hp hq) (fdiv p hp)
  have hprod := product_ge_weighted_terminals P g improvedWeight
    (fun p hp => improvedWeight_bounds (fprime p hp).1.one_lt) hstep finj
  have hpos (p : ℕ) (hp : p ∈ terminals n) : 1 ≤ p := by
    have hpf := (mem_ordinary.mp (mem_filter.mp hp).1).1
    exact (Nat.prime_of_mem_primeFactors hpf).one_lt.le
  calc
    _ ≤ ∏ p ∈ L, improvedTerminalFactor p :=
      prod_le_prod_of_subset_of_le_one hsub
        (fun p hp => improvedTerminalFactor_nonneg (hpos p hp))
        (fun p _ _ => improvedTerminalFactor_le_one p)
    _ ≤ ∏ p ∈ L, improvedWeight p * ((p : ℚ) / ((p : ℚ) + 1)) := by
      apply prod_le_prod
      · exact fun p hp => improvedTerminalFactor_nonneg (hpos p (hsub hp))
      · exact fun p hp => improvedTerminalFactor_le_weighted (fprime p (mem_filter.mp hp).1).1.pos
    _ ≤ _ := by simpa [L, ← same] using hprod

#print axioms inverse_ordinary_ge_improved_terminal_product

end Erdos1052LeafWeights
