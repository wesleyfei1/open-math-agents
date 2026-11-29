import AdditionalRepeatMass

/-! The mod-3 condition fixes the parity of the binary exponent in each
odd-part fiber, giving a smaller geometric sum for mixed terminals. -/
namespace Erdos1052LeafWeights

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (pmod_two_even pmod_two_odd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  (geom_inv_le smooth_recip)

private theorem one_fiber_loss (L : Finset ℕ) (u b : ℕ) (hu : 0<u) (hb : 1≤b)
    (hL : ∀ p ∈ L, ∃ j : ℕ, p+1 = 2^(2*j+b)*u) :
    (∑ p ∈ L, 2/((p:ℚ)+1)) ≤ (4:ℚ)/3/u := by
  classical
  let j (p : ℕ) := if hp : p ∈ L then (hL p hp).choose else 0
  have he (p : ℕ) (hp : p ∈ L) : p+1 = 2^(2*j p+b)*u := by
    simpa only [j,dif_pos hp] using (hL p hp).choose_spec
  have hinj : Set.InjOn j ↑L := by
    intro p hp q hq h
    have hh := he p hp
    rw [h,← he q hq] at hh
    omega
  have hbase : (2:ℚ) ≤ (2:ℚ)^b := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) hb)
  have hgeom := geom_inv_le (z := 4) (by decide) (L.image j)
  have huq : (0:ℚ) < u := by exact_mod_cast hu
  calc
    _ = (2/((2:ℚ)^b*(u:ℚ))) * ∑ k ∈ L.image j, (1/(4:ℚ))^k := by
      rw [sum_image hinj,mul_sum]
      apply sum_congr rfl
      intro p hp
      have hq : (p:ℚ)+1 = (2:ℚ)^(2*j p+b)*u := by exact_mod_cast he p hp
      rw [hq,pow_add,pow_mul,div_pow,one_pow]
      norm_num
      field_simp
    _ ≤ (2/((2:ℚ)^b*(u:ℚ)))*(4/3) :=
      mul_le_mul_of_nonneg_left (hgeom.trans (by norm_num)) (by positivity)
    _ ≤ _ := by
      have h := div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤2)
        (by positivity : 0 < (2:ℚ)*(u:ℚ)) (mul_le_mul_of_nonneg_right hbase huq.le)
      have h' := mul_le_mul_of_nonneg_right h (by norm_num : (0:ℚ) ≤ (4:ℚ)/3)
      calc
        _ ≤ (2/((2:ℚ)*(u:ℚ)))*(4/3) := h'
        _ = _ := by ring

/-- If a mixed terminal is 1 modulo 3, at most one binary-exponent parity
is possible over each fixed odd part. -/
theorem mixed_terminal_loss_mod_three_le (R L : Finset ℕ)
    (hR : ∀ r ∈ R, r.Prime ∧ r≠2)
    (hL : ∀ p ∈ L, Odd p ∧ p%3=1 ∧ (p+1).primeFactors ⊆ insert 2 R ∧
      ∃ r ∈ R, r ∣ p+1)
    {b : ℚ} (hb : (∑ r ∈ R, (1:ℚ)/r) ≤ b) (hb1 : b<1) :
    (∑ p ∈ L, 2/((p:ℚ)+1)) ≤ (4:ℚ)/3*b/(1-b) := by
  let e (p : ℕ) := (p+1).factorization 2
  let u (p : ℕ) := (p+1) / 2^e p
  let U := L.image u
  have hf (p : ℕ) : 2^e p*u p = p+1 := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have u0 (p : ℕ) : 0<u p := Nat.ordCompl_pos 2 (by omega : p+1≠0)
  have uodd (p : ℕ) : ¬2∣u p := Nat.not_dvd_ordCompl Nat.prime_two (by omega : p+1≠0)
  have udvd (p : ℕ) : u p ∣ p+1 := by rw [← hf p]; exact dvd_mul_left _ _
  have u1 (p : ℕ) (hp : p ∈ L) : u p≠1 := by
    obtain ⟨r,hr,hd⟩ := (hL p hp).2.2.2
    have hpr := (hR r hr).1
    intro h
    rw [← hf p,h,mul_one] at hd
    exact (hR r hr).2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow hd))
  have hU (z : ℕ) (hz : z ∈ U) : z≠0 ∧ ∀ q : ℕ, q.Prime → q∣z → q ∈ R := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    refine ⟨(u0 p).ne',?_⟩
    intro q hq hd
    have hmem := (hL p hp).2.2.1 (Nat.mem_primeFactors.mpr
      ⟨hq,hd.trans (udvd p),by omega⟩)
    exact (mem_insert.mp hmem).resolve_left (fun eq => uodd p (eq ▸ hd))
  have hn1 : 1 ∉ U := by
    intro h
    obtain ⟨p,hp,he⟩ := mem_image.mp h
    exact u1 p hp he
  have hsmooth := smooth_recip R (fun r hr => (hR r hr).1) (insert 1 U) (fun z hz => by
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨by decide,fun q hq hd => (hq.not_dvd_one hd).elim⟩
    · exact hU z hz)
  rw [sum_insert hn1] at hsmooth
  norm_num only [Nat.cast_one,div_one] at hsmooth
  have hEU := euler_product_le R (fun r hr => (hR r hr).1) hb hb1
  have hsumU : (∑ z ∈ U, (1:ℚ)/z) ≤ b/(1-b) := by
    have h : (1:ℚ)/(1-b) = 1+b/(1-b) := by
      field_simp [(sub_pos.mpr hb1).ne']
      ring
    rw [h] at hEU
    linarith
  have hfib (z : ℕ) (hz : z ∈ U) :
      (∑ p ∈ L.filter (fun p => u p=z), 2/((p:ℚ)+1)) ≤ (4:ℚ)/3/z := by
    have hz0 : 0<z := Nat.pos_of_ne_zero (hU z hz).1
    let a : ℕ := if z%3=1 then 1 else 2
    have ha : 1≤a := by dsimp [a]; split <;> omega
    apply one_fiber_loss _ z a hz0 ha
    intro p hp
    obtain ⟨hpm,hpu⟩ := mem_filter.mp hp
    have epos : 0<e p := Nat.prime_two.factorization_pos_of_dvd (by omega)
      (even_iff_two_dvd.mp (hL p hpm).1.add_one)
    have hmul := hf p
    rw [hpu] at hmul
    have hpmod := (hL p hpm).2.1
    have hcon : ((2^(e p))%3*(z%3))%3=2 := by
      rw [← Nat.mul_mod,hmul,Nat.add_mod,hpmod]
    have hpar : e p = 2*(if z%3=1 then e p/2 else e p/2-1)+a := by
      by_cases hz' : z%3=1
      · have he' : e p%2=1 := by
          by_contra! hh
          have hpow := pmod_two_even (q := 2) (e := e p) (by decide) (by omega)
          rw [hpow,hz'] at hcon
          omega
        simp only [a,if_pos hz']
        omega
      · have he' : e p%2=0 := by
          by_contra! hh
          have hpow := pmod_two_odd (q := 2) (e := e p) (by decide) (by omega)
          rw [hpow] at hcon
          have hzlt := Nat.mod_lt z (by decide : 0<3)
          interval_cases h : z%3 <;> omega
        simp only [a,if_neg hz']
        omega
    refine ⟨if z%3=1 then e p/2 else e p/2-1,?_⟩
    rw [← hpar,hmul]
  calc
    _ = ∑ z ∈ U, ∑ p ∈ L.filter (fun p => u p=z), 2/((p:ℚ)+1) :=
      (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem u hp)
        (fun p => (2:ℚ)/((p:ℚ)+1))).symm
    _ ≤ ∑ z ∈ U, (4:ℚ)/3/z := sum_le_sum hfib
    _ = ((4:ℚ)/3)*(∑ z ∈ U, (1:ℚ)/z) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro z hz
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsumU (by norm_num)).trans (by
      rw [mul_div_assoc])

#print axioms mixed_terminal_loss_mod_three_le

end Erdos1052LeafWeights
