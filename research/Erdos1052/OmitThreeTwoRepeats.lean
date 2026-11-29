import OmitThree
import SingleLeaf

/-! Omitting 3 rules out both zero and one repeated odd prime bases. -/
namespace Erdos1052LeafWeights

open Finset

theorem two_le_repeated_card_of_three_not_dvd {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hthree : ¬ 3 ∣ n) :
    2 ≤ (repeated n).card := by
  by_contra! hcard
  have hR := repeated_eq_singleton_five_of_card_le_one hn hthree (by omega)
  have hupper := terminal_product_le_of_singleton_five hn hthree hR
  have hlower := Erdos1052SingleLeaf.terminal_product_gt 5 (Or.inl rfl) (terminals n)
    (fun p hp => by
      obtain ⟨hpr, hmod, hp5, s, j, hs, heq⟩ := terminal_shape_of_singleton_five hn hthree hR hp
      exact ⟨hpr, hmod, hp5, s-1, j, by rwa [Nat.sub_add_cancel hs]⟩)
  exact (not_lt_of_ge hupper) hlower

#print axioms two_le_repeated_card_of_three_not_dvd

end Erdos1052LeafWeights
