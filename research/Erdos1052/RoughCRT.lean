import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.QuotientRing

namespace Erdos1052Rough

open scoped BigOperators

noncomputable def badClasses (bad : (q : ℕ) → Finset (ZMod q)) (d : ℕ) [NeZero d] :
    Finset (ZMod d) := by
  classical
  exact Finset.univ.filter fun z ↦ ∀ q ∈ d.primeFactors, (z.val : ZMod q) ∈ bad q

@[simp] theorem mem_badClasses (bad : (q : ℕ) → Finset (ZMod q)) (d : ℕ) [NeZero d]
    (z : ZMod d) : z ∈ badClasses bad d ↔ ∀ q ∈ d.primeFactors, (z.val : ZMod q) ∈ bad q := by
  classical
  simp [badClasses]

theorem natCast_mem_badClasses (bad : (q : ℕ) → Finset (ZMod q)) (d m : ℕ) [NeZero d] :
    (m : ZMod d) ∈ badClasses bad d ↔ ∀ q ∈ d.primeFactors, (m : ZMod q) ∈ bad q := by
  rw [mem_badClasses]
  refine forall_congr' fun q ↦ imp_congr_right fun hq ↦ ?_
  have hcast : ((m : ZMod d).val : ZMod q) = (m : ZMod q) := by
    rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff']
    exact Nat.mod_mod_of_dvd m (Nat.dvd_of_mem_primeFactors hq)
  rw [hcast]

theorem card_badClasses (bad : (q : ℕ) → Finset (ZMod q)) (d : ℕ) [NeZero d]
    (hd : Squarefree d) : (badClasses bad d).card = ∏ q ∈ d.primeFactors, (bad q).card := by
  classical
  have hprod : (∏ q : d.primeFactors, (q : ℕ)) = d := by
    exact (Finset.prod_coe_sort d.primeFactors id).trans (Nat.prod_primeFactors_of_squarefree hd)
  have : NeZero (∏ q : d.primeFactors, (q : ℕ)) := ⟨by rw [hprod]; exact NeZero.ne d⟩
  have hcoprime : Pairwise (fun q p : d.primeFactors ↦ Nat.Coprime q.val p.val) := by
    intro q p hqp
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors q.property)
      (Nat.prime_of_mem_primeFactors p.property)).mpr (Subtype.coe_ne_coe.mpr hqp)
  let crt := (ZMod.ringEquivCongr hprod.symm).trans (ZMod.prodEquivPi Subtype.val hcoprime)
  have hcrt (z : ZMod d) (q : d.primeFactors) : crt z q = (z.val : ZMod q.val) := by
    simp only [crt, RingEquiv.trans_apply, ZMod.prodEquivPi_apply, ZMod.castHom_apply,
      ZMod.cast_eq_val, ZMod.ringEquivCongr_val]
  let classes : Finset (∀ q : d.primeFactors, ZMod q.val) :=
    Fintype.piFinset (fun q ↦ bad q.val)
  calc
    (badClasses bad d).card = classes.card := by
      apply Finset.card_equiv crt.toEquiv
      intro z
      change z ∈ badClasses bad d ↔ crt z ∈ classes
      simp only [mem_badClasses, classes, Fintype.mem_piFinset, hcrt]
      exact ⟨fun h q ↦ h q.val q.property, fun h q hq ↦ h ⟨q, hq⟩⟩
    _ = ∏ q : d.primeFactors, (bad q.val).card := Fintype.card_piFinset _
    _ = ∏ q ∈ d.primeFactors, (bad q).card := by
      exact Finset.prod_coe_sort d.primeFactors (fun q ↦ (bad q).card)

end Erdos1052Rough
