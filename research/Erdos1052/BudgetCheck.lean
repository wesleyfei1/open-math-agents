import BudgetTransfer

/-! The finite tree check reduces to a Boolean computation. -/
namespace Erdos1052Budget

def check (K : Config) : ℕ → ℕ → List ℕ → ℚ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel+1, B, F, H, k =>
    if K.target < H then true
    else if tail K B F k + K.margin ≤ 1-H/K.target then true
    else
      let p := next K B F k
      if K.locked.any (fun q => decide (B < q ∧ q < p ∧ q ≤ limit)) then true
      else if B < p ∧ p ≤ limit then
        (decide (p ∈ K.locked) || check K fuel p F H k) &&
          check K fuel p (after K F p) (H*(1+1/(p:ℚ))) (k-spend K p)
      else false

theorem tree_of_check (K : Config) (fuel B : ℕ) (F : List ℕ) (H : ℚ) (k : ℕ)
    (hc : check K fuel B F H k = true) : Tree K B F H k := by
  induction fuel generalizing B F H k with
  | zero => simp [check] at hc
  | succ fuel ih =>
    unfold check at hc
    split at hc
    · rename_i h
      exact .high h
    · split at hc
      · rename_i h
        exact .low h
      · let p := next K B F k
        change (if K.locked.any (fun q => decide (B < q ∧ q < p ∧ q ≤ limit)) then true
          else if B < p ∧ p ≤ limit then
            (decide (p ∈ K.locked) || check K fuel p F H k) &&
              check K fuel p (after K F p) (H*(1+1/(p:ℚ))) (k-spend K p)
          else false) = true at hc
        by_cases hblock : K.locked.any (fun q => decide (B < q ∧ q < p ∧ q ≤ limit)) = true
        · obtain ⟨q,hL,h⟩ := List.any_eq_true.mp hblock
          obtain ⟨hB,hp,hlim⟩ := of_decide_eq_true h
          exact .blocked q hL hB hp hlim
        · simp only [Bool.not_eq_true] at hblock
          rw [hblock] at hc
          simp only [Bool.false_eq_true, ↓reduceIte] at hc
          by_cases his : B < p ∧ p ≤ limit
          · rw [if_pos his] at hc
            simp only [Bool.and_eq_true] at hc
            obtain ⟨h1,h2⟩ := hc
            refine .split p his.1 his.2 rfl (fun h => ih _ _ _ _ ?_) (ih _ _ _ _ h2)
            simpa [h] using h1
          · simp [his] at hc

theorem impossible_of_check {K : Config} {P : Finset ℕ} (h : Model K P)
    (hU : Upper K P) (hL : Lower K P) {fuel : ℕ}
    (hc : check K fuel 2 [] 1 K.budget = true) : False :=
  tree_root_impossible h hU hL (tree_of_check K fuel 2 [] 1 _ hc)

#print axioms impossible_of_check

end Erdos1052Budget
