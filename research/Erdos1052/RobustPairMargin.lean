import PairHead

/-! A quantitative version of the finite comparison in `PairHead`. -/

namespace Erdos1052RobustPairMargin

open Finset Erdos1052LeafWeights Erdos1052PairHead

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check_pairs : ∀ r : Fin 20, r.val.Prime → 5 ≤ r.val →
    ∀ s : Fin 512, s.val.Prime → r.val < s.val →
    (1 : ℚ) / 10 - 1 / 512 < 1 / (r.val : ℚ) + 1 / (s.val : ℚ) →
    (65 / 128 : ℚ) * (1 + 1 / (r.val : ℚ)^2) * (1 + 1 / (s.val : ℚ)^2) + 1 / 256 <
      (∏ p ∈ pairHead r.val s.val, terminalFactor p) * (1 - pairTailBound r.val s.val) := by
  decide +kernel

/-- The terminal head product has enough margin for an additional loss of `1 / 256`. -/
theorem pairHead_product_margin_512 {r s : ℕ} (hpr : r.Prime) (hps : s.Prime)
    (h5r : 5 ≤ r) (hrs : r < s) (hr20 : r < 20) (hs512 : s < 512)
    (hmass : (1 : ℚ) / 10 - 1 / 512 < 1 / (r : ℚ) + 1 / (s : ℚ)) :
    (65 / 128 : ℚ) * (1 + 1 / (r : ℚ)^2) * (1 + 1 / (s : ℚ)^2) + 1 / 256 <
      (∏ p ∈ pairHead r s, terminalFactor p) * (1 - pairTailBound r s) :=
  check_pairs ⟨r, hr20⟩ hpr h5r ⟨s, hs512⟩ hps hrs hmass

theorem pairHead_product_margin {r s : ℕ} (hpr : r.Prime) (hps : s.Prime)
    (h5r : 5 ≤ r) (hrs : r < s) (hr20 : r < 20) (hs256 : s < 256)
    (hmass : (1 : ℚ) / 10 - 1 / 100000 < 1 / (r : ℚ) + 1 / (s : ℚ)) :
    (65 / 128 : ℚ) * (1 + 1 / (r : ℚ)^2) * (1 + 1 / (s : ℚ)^2) + 1 / 256 <
      (∏ p ∈ pairHead r s, terminalFactor p) * (1 - pairTailBound r s) :=
  pairHead_product_margin_512 hpr hps h5r hrs hr20 (by omega)
    (lt_trans (by norm_num) hmass)

#print axioms pairHead_product_margin_512
#print axioms pairHead_product_margin

end Erdos1052RobustPairMargin
