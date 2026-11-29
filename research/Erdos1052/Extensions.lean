import OMAReductions.R_Erdos1052_erdos_1052_R4

/-!
Can one generate infinitely many examples by raising the binary exponent and
adjoining just one new coprime odd prime power, preserving the old odd part?
The unitary sum identities below are those of the registered reduction R4.
-/

namespace Erdos1052Extension

open OMA.R_Erdos1052_erdos_1052_R4

private def sigmaU (n : ℕ) := ∑ d ∈ n.divisors, if Nat.Coprime d (n / d) then d else 0

/-- One proposed step, preserving every old odd prime power. -/
structure Step (a m b t : ℕ) : Prop where
  pos : 0 < a
  inc : a < b
  odd : Odd m
  old : Erdos1052.IsUnitaryPerfect (2^a * m)
  new : Erdos1052.IsUnitaryPerfect (2^b * t)
  adjoin : ∃ q e : ℕ, q.Prime ∧ q ≠ 2 ∧ 0 < e ∧ m.Coprime q ∧ t = m * q^e

private theorem two_balance {a m : ℕ} (ha : 0 < a) (hm : Odd m)
    (hn : Erdos1052.IsUnitaryPerfect (2^a*m)) :
    (1+2^a)*sigmaU m = 2*(2^a*m) := by
  have h := usig_of_perfect hn
  rw [usig_mul_of_coprime ((Nat.coprime_two_left.mpr hm).pow_left _),
    usig_prime_pow Nat.prime_two ha.ne'] at h
  exact h

/-- Cancellation of the common odd part fixes the entire new component. -/
theorem extension_equation {a m k q e : ℕ} (ha : 0 < a) (hk : 0 < k) (hm : Odd m)
    (hq : q.Prime) (hq2 : q ≠ 2) (he : 0 < e) (hc : m.Coprime q)
    (ho : Erdos1052.IsUnitaryPerfect (2^a*m))
    (hn : Erdos1052.IsUnitaryPerfect (2^(a+k)*(m*q^e))) :
    (2^k - 1) * q^e = 2^(a+k) + 1 := by
  have h₁ := two_balance ha hm ho
  have h₂ := two_balance (by omega : 0 < a+k) (hm.mul ((hq.odd_of_ne_two hq2).pow)) hn
  have hs : sigmaU (m*q^e) = sigmaU m * (1+q^e) := by
    unfold sigmaU
    rw [usig_mul_of_coprime (hc.pow_right e), usig_prime_pow hq he.ne']
  rw [hs] at h₂
  have heq : (2*(2^a*m))*((1+2^(a+k))*(1+q^e)) =
      (2*(2^a*m))*(2^k*q^e*(1+2^a)) := by
    calc
      _ = ((1+2^(a+k))*(sigmaU m*(1+q^e)))*(1+2^a) := by rw [← h₁]; ring
      _ = _ := by rw [h₂, pow_add]; ring
  have hmpos : 0 < m := hm.pos
  have h := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2*(2^a*m)) heq
  rw [pow_add] at h ⊢
  have z := Nat.sub_add_cancel (Nat.one_le_two_pow (n := k))
  nlinarith [congrArg (fun v : ℕ => v * q^e) z]

/-- No Mersenne divisor of a binary plus-one value has exponent ≥ 3. -/
theorem jump_le_two {b k : ℕ} (hd : 2^k-1 ∣ 2^b+1) : k ≤ 2 := by
  by_contra! h
  let M := 2^k-1
  have h1 : 1 ≡ 2^k [MOD M] := (Nat.modEq_iff_dvd' (Nat.one_le_two_pow (n := k))).2 dvd_rfl
  have hpow : 2^(b%k) ≡ 2^b [MOD M] := by
    have hx := (h1.pow (b/k)).mul_left (2^(b%k))
    simpa only [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] using hx
  have hdiv : M ∣ 2^(b%k)+1 :=
    Nat.modEq_zero_iff_dvd.mp ((hpow.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have hr : b % k ≤ k-1 := by have := Nat.mod_lt b (by omega : 0 < k); omega
  have hsmall := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hlarge := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k-1 by omega)
  have hk : 2^k = 2^(k-1)*2 := by rw [← pow_succ]; congr 1; omega
  have lower := Nat.le_of_dvd (by positivity : 0 < 2^(b%k)+1) hdiv
  dsimp [M] at lower
  omega

private theorem power_period {u N t : ℕ} (h : 1 ≡ u^t [MOD N]) (b : ℕ) :
    u^(b%t) ≡ u^b [MOD N] := by
  have hx := (h.pow (b/t)).mul_left (u^(b%t))
  simpa only [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] using hx

private theorem three_in_odd_part {a m : ℕ} (ha : 0 < a) (hm : Odd m)
    (hn : Erdos1052.IsUnitaryPerfect (2^a*m)) (ho : a%2 = 1) : 3 ∣ m := by
  have h := power_period (by decide : 1 ≡ 2^2 [MOD 3]) a
  rw [ho] at h
  have hs : 3 ∣ 1+2^a := Nat.modEq_zero_iff_dvd.mp
    ((h.symm.add_left 1).trans (by decide))
  have hd : 3 ∣ 2*(2^a*m) := (two_balance ha hm hn) ▸ (dvd_mul_of_dvd_left hs _)
  rcases Nat.prime_three.dvd_mul.mp hd with h2 | h₂
  · exact (by decide : ¬ 3 ∣ 2) h2 |>.elim
  rcases Nat.prime_three.dvd_mul.mp h₂ with h2 | h₃
  · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h2) |>.elim
  · exact h₃

/-- An integer between zero and four measuring the remaining length of this construction. -/
def extensionRank (a m : ℕ) : ℕ :=
  if 3 ∣ m then
    if a%2 = 0 then 0 else if a%6 = 3 then 3 else if a%6 = 5 then 2 else 1
  else 4

theorem rank_drops {a m b t : ℕ} (h : Step a m b t) :
    extensionRank b t < extensionRank a m := by
  obtain ⟨ha, hab, hm, ho, hn, q, e, hq, hq2, he, hcop, rfl⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab.le
  have hk : 0 < k := by omega
  have heq := extension_equation ha hk hm hq hq2 he hcop ho hn
  have hsmall := jump_le_two (show 2^k-1 ∣ 2^(a+k)+1 from ⟨q^e, heq.symm⟩)
  have h₂ : k = 2 → (a+k)%2 = 1 := by
    rintro rfl
    by_contra h
    have hz : (a+2)%2 = 0 := by omega
    have hp := power_period (by decide : 1 ≡ 2^2 [MOD 3]) (a+2)
    rw [hz] at hp
    change 1 % 3 = 2^(a+2) % 3 at hp
    norm_num at heq hp
    omega
  have hnewodd : (a+k)%2 = 1 → 3 ∣ m*q^e :=
    three_in_odd_part (by omega) (hm.mul (hq.odd_of_ne_two hq2).pow) hn
  by_cases h3 : 3 ∣ m
  · have h3' := dvd_mul_of_dvd_left (c := q^e) h3
    have hnx : ¬ 3 ∣ q^e := fun hd =>
      (by decide : ¬ 3 ∣ 1) (((hcop.pow_right e).gcd_eq_one) ▸ Nat.dvd_gcd h3 hd)
    have h₁ : k = 1 → (a+k)%2 = 0 := by
      rintro rfl
      by_contra h
      have hz : (a+1)%2 = 1 := by omega
      have hp := power_period (by decide : 1 ≡ 2^2 [MOD 3]) (a+1)
      rw [hz] at hp
      have hd := Nat.modEq_zero_iff_dvd.mp ((hp.symm.add_right 1).trans (by decide))
      norm_num at heq
      exact hnx (heq ▸ hd)
    have h₃ : k = 2 → (a+k)%6 ≠ 3 := by
      rintro rfl hz
      have hp := power_period (by decide : 1 ≡ 2^6 [MOD 9]) (a+2)
      rw [hz] at hp
      have hd := Nat.modEq_zero_iff_dvd.mp ((hp.symm.add_right 1).trans (by decide))
      norm_num at heq
      omega
    simp only [extensionRank, if_pos h3, if_pos h3']
    split_ifs <;> omega
  · have hae : a%2=0 := by
      by_contra h
      exact h3 (three_in_odd_part ha hm ho (by omega))
    have hbo : (a+k)%2 = 1 := by omega
    simp only [extensionRank, if_neg h3, if_pos (hnewodd hbo)]
    split_ifs <;> omega

/-- Even starting from an unknown solution, this recipe cannot make five successive steps. -/
theorem no_five_extensions (a m : ℕ → ℕ) :
    ¬ ∀ j < 5, Step (a j) (m j) (a (j+1)) (m (j+1)) := by
  intro h
  have d0 := rank_drops (h 0 (by decide))
  have d1 := rank_drops (h 1 (by decide))
  have d2 := rank_drops (h 2 (by decide))
  have d3 := rank_drops (h 3 (by decide))
  have d4 := rank_drops (h 4 (by decide))
  have first : extensionRank (a 0) (m 0) ≤ 4 := by unfold extensionRank; split_ifs <;> decide
  norm_num at d0 d1 d2 d3 d4
  omega

#print axioms no_five_extensions

end Erdos1052Extension
