import OmitThreeTwoRepeats
import TwoBaseBounds
import PairHead

/-! The first and second repeated-base bounds turn the missing-3 case
with exactly two repeats into a finite, exact terminal sieve. -/
namespace Erdos1052LeafWeights

open Finset Erdos1052PairHead

theorem three_le_repeated_card_of_three_not_dvd {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hthree : ¬3 ∣ n) :
    3 ≤ (repeated n).card := by
  by_contra! hcard
  have hlo := two_le_repeated_card_of_three_not_dvd hn hthree
  obtain ⟨r,s,hr,hs,h5,hrs,hr20,hs256,ht,hR⟩ := pair_prescription_of_card_two hn hthree (by omega)
  have hshape (p : ℕ) (hp : p ∈ terminals n) :=
    terminal_shape_and_support_of_pair hn hthree hrs hR hp
  have hprod := terminal_product_ge_of_pair_head r s hr hs h5 hrs (terminals n) (pairHead r s)
    (fun p hp => ⟨(hshape p hp).1.one_lt.le, (hshape p hp).2.2.2.2⟩)
    (fun p hp => (one_lt_of_mem_pairHead hp).le)
    (fun p hp i j k hi hj hk he => by
      obtain ⟨hpr,hmod,hpr',hps',_,_⟩ := hshape p hp
      exact mem_pairHead_of_exponents hpr hmod hpr' hps' hi hj hk he)
  have hi := pairHead_product_gt hr hs h5 hrs hr20 hs256 ht
  unfold pairTailBound at hi
  have hu := terminal_product_le_of_pair hn hthree hrs hR
  exact (not_lt_of_ge hu) (hi.trans_le hprod)

#print axioms three_le_repeated_card_of_three_not_dvd

end Erdos1052LeafWeights
