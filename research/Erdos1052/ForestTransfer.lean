import FourExclusion
import LeafWeights
import MixedLeaves

/-! Transfer finite pure-forest deficit certificates to the unitary product:
the binary shift and the repeated odd factors have small reciprocal losses. -/
namespace Erdos1052ForestTransfer
open Finset Erdos1052LeafWeights
open Erdos1052Four (abundance abundance_product abundance_pos product_deficit)

def repeatMass (n : ℕ) : ℚ := ∑ r ∈ repeated n, (1:ℚ)/r
def prefixAbundance (H : Finset ℕ) : ℚ := ∏ p ∈ H, (1+1/(p:ℚ))
def outerInverse (T : Finset ℕ) : ℚ := ∏ p ∈ T, (p:ℚ)/(p+1)
private def blockLoss (n p : ℕ) : ℚ := 1/(1+(p:ℚ)^n.factorization p)

private theorem atom {n p : ℕ} (hp : 0 < p) :
    (abundance n p)⁻¹ = 1 - blockLoss n p := by
  unfold abundance blockLoss
  have pp : (0:ℚ) < p := by exact_mod_cast hp
  field_simp
  ring

set_option maxHeartbeats 600000 in
private theorem rep_loss {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 - (repeatMass n)^2 ≤ ∏ r ∈ repeated n, (abundance n r)⁻¹ := by
  have tnn : 0 ≤ repeatMass n := sum_nonneg (fun _ _ => by positivity)
  have hsum : ∑ r ∈ repeated n, blockLoss n r ≤ (repeatMass n)^2 := by
    calc
      (∑ r ∈ repeated n, blockLoss n r) ≤ ∑ r ∈ repeated n, (1/(r:ℚ))*repeatMass n := by
        apply sum_le_sum
        intro r hr
        obtain ⟨pr,_,he⟩ := (mem_repeated hn.2.ne').mp hr
        have exponent := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp he
        have base : (0:ℚ) < r := by exact_mod_cast pr.pos
        have ub : (1:ℚ)/r ≤ repeatMass n := by
          unfold repeatMass
          exact single_le_sum (f := fun k : ℕ => (1:ℚ)/k)
            (fun k _ => div_nonneg zero_le_one (Nat.cast_nonneg k)) hr
        have pow : (r:ℚ)^2 ≤ r^n.factorization r := by exact_mod_cast Nat.pow_le_pow_right pr.pos exponent
        calc
          blockLoss n r ≤ 1/(r:ℚ)^2 := by
            unfold blockLoss
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
          _ = (1/(r:ℚ))*(1/r) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ub (by positivity)
      _ = _ := by rw [← sum_mul,pow_two]; rfl
  have exact := product_deficit (repeated n) (blockLoss n) (fun _ => by unfold blockLoss; positivity)
    (fun r => by
      unfold blockLoss
      apply (div_le_one (by positivity)).2
      exact le_add_of_nonneg_right (by positivity))
  rw [prod_congr rfl (fun r hr => (atom ((mem_repeated hn.2.ne').mp hr).1.pos).symm)] at exact
  linarith

private theorem inverse_le_one (n p : ℕ) : (abundance n p)⁻¹ ≤ 1 := by
  apply (inv_le_one₀ (abundance_pos n p)).2
  unfold abundance
  exact le_add_of_nonneg_right (by positivity)

private theorem partition {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors = insert 2 (ordinary n ∪ repeated n) := by
  ext p
  have even := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  by_cases eq : p = 2
  · subst p; simp [Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,hn.2.ne'⟩]
  simp only [mem_insert,eq,false_or,mem_union]
  constructor
  · intro h
    have pr := Nat.prime_of_mem_primeFactors h
    have e := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors h)
    by_cases es : n.factorization p = 1
    · exact Or.inl (mem_ordinary.mpr ⟨h,eq,es⟩)
    exact Or.inr ((mem_repeated hn.2.ne').mpr ⟨pr,eq,
      (pr.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩)
  · rintro (h|h)
    · exact (mem_ordinary.mp h).1
    · exact (mem_erase.mp (mem_filter.mp h).1).2

/-- Exact factorization of the prefix abundance relative to the target. -/
theorem prefix_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {H : Finset ℕ}
    (hs : H ⊆ ordinary n) :
    prefixAbundance H / 2 = (abundance n 2)⁻¹ *
      (∏ r ∈ repeated n, (abundance n r)⁻¹) * outerInverse (ordinary n \ H) := by
  have hsum := abundance_product hn
  rw [partition hn] at hsum
  have no2 : 2 ∉ ordinary n ∪ repeated n := by
    intro h
    rcases mem_union.mp h with h|h
    · exact (mem_ordinary.mp h).2.1 rfl
    · exact ((mem_repeated hn.2.ne').mp h).2.1 rfl
  have dis : Disjoint (ordinary n) (repeated n) := by
    apply Finset.disjoint_left.mpr
    intro p ho hr
    obtain ⟨pr,_,hd⟩ := (mem_repeated hn.2.ne').mp hr
    have he := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp hd
    rw [(mem_ordinary.mp ho).2.2] at he
    omega
  rw [prod_insert no2,prod_union dis, ← prod_sdiff hs] at hsum
  let T := ordinary n \ H
  let R := repeated n
  have sm : ∏ p ∈ H, abundance n p = prefixAbundance H := by
    refine prod_congr rfl (fun p hp => ?_)
    simp [abundance,(mem_ordinary.mp (hs hp)).2.2]
  rw [sm] at hsum
  have ir : outerInverse T = (∏ p ∈ T, abundance n p)⁻¹ := by
    rw [← prod_inv_distrib]
    refine prod_congr rfl (fun p hp => ?_)
    have hh := mem_ordinary.mp (mem_sdiff.mp hp).1
    have pp : (0:ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hh.1).pos
    simp only [abundance,hh.2.2,pow_one]
    field_simp
  rw [ir, prod_inv_distrib]
  have br := abundance_pos n 2
  have rr : (0:ℚ) < ∏ r ∈ R, abundance n r := prod_pos (fun r _ => abundance_pos n r)
  have tt : (0:ℚ) < ∏ p ∈ T, abundance n p := prod_pos (fun p _ => abundance_pos n p)
  change abundance n 2 * (((∏ p ∈ T, abundance n p) * prefixAbundance H) *
    ∏ r ∈ R, abundance n r) = 2 at hsum
  change prefixAbundance H / 2 = (abundance n 2)⁻¹ * (∏ r ∈ R, abundance n r)⁻¹ *
    (∏ p ∈ T, abundance n p)⁻¹
  field_simp
  linarith only [show prefixAbundance H * (abundance n 2 * (∏ r ∈ R, abundance n r) *
    ∏ p ∈ T, abundance n p) = 2 by nlinarith only [hsum]]

private theorem outer_nn (S : Finset ℕ) : 0 ≤ outerInverse S :=
  prod_nonneg (fun p _ => div_nonneg (Nat.cast_nonneg p) (by positivity))

private theorem outer_le (S : Finset ℕ) : outerInverse S ≤ 1 := by
  apply prod_le_one (fun p _ => div_nonneg (Nat.cast_nonneg p) (by positivity))
  intro p _
  exact (div_le_one (by positivity)).2 (le_add_of_nonneg_right zero_le_one)

private theorem mul_deficit {x y : ℚ} (hx : x ≤ 1) (hy : y ≤ 1) :
    1-x*y ≤ (1-x)+(1-y) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

/-- The three losses add. The binary factor contributes at most 2⁻ᵃ. -/
theorem deficit_transfer {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {H : Finset ℕ} (hs : H ⊆ ordinary n) {D M : ℚ}
    (ho : 1-D-M ≤ outerInverse (ordinary n \ H)) :
    1-prefixAbundance H/2 ≤ D + M + (repeatMass n)^2 + 1/(2:ℚ)^n.factorization 2 := by
  let X := (abundance n 2)⁻¹
  let Y := ∏ r ∈ repeated n, (abundance n r)⁻¹
  let Z := outerInverse (ordinary n \ H)
  have xle : X ≤ 1 := inverse_le_one n 2
  have yle : Y ≤ 1 := prod_le_one (fun r _ => (inv_pos.mpr (abundance_pos n r)).le)
    (fun r _ => inverse_le_one n r)
  have zle : Z ≤ 1 := outer_le _
  have xyle : X*Y ≤ 1 := by
    calc
      _ ≤ 1*1 := mul_le_mul xle yle (prod_nonneg (fun r _ => (inv_pos.mpr (abundance_pos n r)).le)) zero_le_one
      _ = 1 := one_mul _
  have bin : 1-X ≤ 1/(2:ℚ)^n.factorization 2 := by
    change 1-(abundance n 2)⁻¹ ≤ _
    rw [atom (by decide : 0 < 2)]
    unfold blockLoss
    simp only [sub_sub_cancel, Nat.cast_ofNat]
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have rep : 1 - (repeatMass n)^2 ≤ Y := rep_loss hn
  have bal : prefixAbundance H/2 = X*Y*Z := prefix_balance hn hs
  change 1-D-M ≤ Z at ho
  linarith only [mul_deficit xyle zle, mul_deficit xle yle, rep, bin, bal, ho]

theorem small_loss {n : ℕ} (ha : 42 ≤ n.factorization 2)
    (ht : repeatMass n ≤ 1/10^13) :
    4*(repeatMass n)/(1-repeatMass n) + (repeatMass n)^2 + 1/(2:ℚ)^n.factorization 2 < 1/10^12 := by
  have tnn : 0 ≤ repeatMass n := sum_nonneg (fun k _ => div_nonneg zero_le_one (Nat.cast_nonneg k))
  have den : 0 < 1-repeatMass n := by linarith
  have frac : 4*(repeatMass n)/(1-repeatMass n) ≤ 4*(1/10^13)/(1-1/10^13) := by
    apply (div_le_div_iff₀ den (by norm_num)).2
    linarith only [ht]
  have sq : (repeatMass n)^2 ≤ (1/10^13:ℚ)^2 := pow_le_pow_left₀ tnn ht 2
  have hb : 1/(2:ℚ)^n.factorization 2 ≤ 1/(2:ℚ)^42 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) ha)
  linarith only [frac, sq, hb]

theorem prefixAbundance_le_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {H : Finset ℕ}
    (hs : H ⊆ ordinary n) : prefixAbundance H ≤ 2 := by
  have eq := prefix_balance hn hs
  have yy : (∏ r ∈ repeated n, (abundance n r)⁻¹) ≤ 1 :=
    prod_le_one (fun r _ => (inv_pos.mpr (abundance_pos n r)).le) (fun r _ => inverse_le_one n r)
  have y0 : 0 ≤ ∏ r ∈ repeated n, (abundance n r)⁻¹ :=
    prod_nonneg (fun r _ => (inv_pos.mpr (abundance_pos n r)).le)
  have xy := mul_le_mul (inverse_le_one n 2) yy y0 zero_le_one
  have h := mul_le_mul xy (outer_le (ordinary n \ H)) (outer_nn _) (by norm_num : (0:ℚ) ≤ 1*1)
  linarith only [eq, h]

#print axioms prefix_balance
#print axioms deficit_transfer
#print axioms small_loss
end Erdos1052ForestTransfer
