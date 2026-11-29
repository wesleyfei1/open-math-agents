import PrimeWheel
import PrimeAPAnnulus

/-! Prime harmonic mass in a fixed-power annulus becomes arbitrarily small
when all allowed prime factors of the successors, beyond a fixed prefix, have
bounded reciprocal mass below the start of the annulus. -/
namespace Erdos1052Wheel
open Filter Finset

theorem sparse_shift_annulus (B : ℕ) (d ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ R S : Finset ℕ,
      (∑ r ∈ R.filter (fun r : ℕ => (r:ℝ) ≤ X), (1:ℝ)/r) ≤ 1 →
      (∀ p ∈ S, p.Prime ∧ X ≤ (p:ℝ) ∧ (p:ℝ) ≤ X^d ∧
        ∀ q, q.Prime → B < q → q ∣ p+1 → q ∈ R) →
      (∑ p ∈ S,(1:ℝ)/p) < ε := by
  classical
  let U := 2*Real.exp d/ε
  have up : 0 < U := div_pos (mul_pos (by norm_num) (Real.exp_pos _)) hε
  obtain ⟨W,hw,hW⟩ := exists_prime_wheel (max B 2) (U+1)
  let wheel (E : Finset ℕ) : Wheel := {
    primes := W \ E
    prime := fun q hq => (hw q (Finset.mem_sdiff.mp hq).1).1
    large := fun q hq => (le_max_right ..).trans_lt (hw q (Finset.mem_sdiff.mp hq).1).2 }
  let AP (E : Finset ℕ) (X : ℝ) := ∀ T : Finset ℕ,
    (∀ p ∈ T, p.Prime ∧ (p:ZMod (wheel E).modulus) ∈ (wheel E).allowed ∧
      X ≤ (p:ℝ) ∧ (p:ℝ) ≤ X^d) →
    (∑ p ∈ T, (1:ℝ)/p) ≤ 2*Real.exp d*(wheel E).allowed.card/(wheel E).modulus.totient
  have all : ∀ᶠ X : ℝ in atTop, ∀ E ∈ W.powerset, AP E X :=
    (eventually_all_finset _).mpr (fun E _ => Erdos1052PrimeAP.eventually_prime_reciprocal_annulus_le
      (wheel E).allowed (wheel E).allowed_units d)
  have high : ∀ᶠ X : ℝ in atTop, ∀ q ∈ W, (q:ℝ) < X :=
    (eventually_all_finset W).mpr (fun q _ => eventually_gt_atTop _)
  filter_upwards [all, high] with X hX bigger R S hmass hS
  let E := W ∩ R
  let w := wheel E
  have hE : E ∈ W.powerset := mem_powerset.mpr (inter_subset_left ..)
  have same : W \ E = W \ R := by ext; simp [E]
  have hb : (∑ q ∈ W.filter (· ∈ R),(1:ℝ)/q) ≤ 1 := by
    apply le_trans _ hmass
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => div_nonneg zero_le_one (Nat.cast_nonneg q))
    intro q hq
    obtain ⟨hq,hr⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hr,(bigger q hq).le⟩
  have sumBig : U < ∑ q ∈ w.primes, (1:ℝ)/q := by
    change U < ∑ q ∈ W \ E, (1:ℝ)/q
    rw [same]
    exact remaining_wheel_mass W R hW hb
  have hAP := hX E hE S (fun p hp => by
    obtain ⟨pr,hlo,hhi,succ⟩ := hS p hp
    refine ⟨pr,w.mem_allowed pr ?_ ?_,hlo,hhi⟩
    · intro q hq
      have hqt : q ∈ W \ E := hq
      exact_mod_cast ((bigger q (Finset.mem_sdiff.mp hqt).1).trans_le hlo)
    · intro q hq hd
      have hqt : q ∈ W \ E := hq
      rw [same] at hqt
      obtain ⟨hqW,hnot⟩ := Finset.mem_sdiff.mp hqt
      exact hnot (succ q (hw q hqW).1 ((le_max_left ..).trans_lt (hw q hqW).2) hd))
  apply hAP.trans_lt
  change 2*Real.exp d*(w.allowed.card:ℝ)/w.modulus.totient < ε
  rw [mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left w.density (by positivity)).trans_lt
  rw [mul_one_div]
  apply (div_lt_iff₀ (by linarith only [sumBig,up])).mpr
  have hu : 2*Real.exp d = U*ε := by dsimp [U]; field_simp
  nlinarith only [hu,mul_lt_mul_of_pos_right sumBig hε,hε]

#print axioms sparse_shift_annulus
end Erdos1052Wheel
