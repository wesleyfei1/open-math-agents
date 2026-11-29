import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! Rounded finite product bounds subject to a single-unit divisor budget. -/

namespace Erdos1052Residue

open scoped BigOperators

def scale : ℕ := 10^15

def roundUp (n d : ℕ) : ℕ := (n + d - 1) / d

theorem scale_pos : 0 < scale := by decide

theorem le_roundUp_mul (n d : ℕ) (hd : 0 < d) :
    n ≤ roundUp n d * d := by
  have ha := Nat.mod_add_div (n + d - 1) d
  have hb := Nat.mod_lt (n + d - 1) hd
  unfold roundUp
  rw [Nat.mul_comm]
  omega

def normalized (n : ℕ) : ℚ := (n : ℚ) / scale

theorem normalized_nonneg (n : ℕ) : 0 ≤ normalized n := by
  unfold normalized
  positivity

theorem normalized_mono {n m : ℕ} (h : n ≤ m) : normalized n ≤ normalized m := by
  unfold normalized
  gcongr

theorem normalized_roundUp_mul (n m : ℕ) :
    normalized n * normalized m ≤ normalized (roundUp (n*m) scale) := by
  have hs : (0:ℚ) < (scale : ℚ) := by exact_mod_cast scale_pos
  have h : (n : ℚ) * m ≤ (roundUp (n*m) scale : ℚ) * scale := by
    exact_mod_cast le_roundUp_mul (n*m) scale scale_pos
  unfold normalized
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos hs hs) hs).2
  exact mul_le_mul_of_nonneg_right h hs.le |>.trans (by ring_nf; rfl)

def factorRounded (x : ℕ) : ℕ := scale + roundUp scale x

theorem factor_le_factorRounded (x : ℕ) (hx : 0 < x) :
    1 + 1 / (x : ℚ) ≤ normalized (factorRounded x) := by
  have hs : (0:ℚ) < (scale : ℚ) := by exact_mod_cast scale_pos
  have hx' : (0:ℚ) < (x : ℚ) := by exact_mod_cast hx
  have h : (scale : ℚ) ≤ (roundUp scale x : ℚ) * x := by
    exact_mod_cast le_roundUp_mul scale x hx
  unfold normalized factorRounded
  push_cast
  rw [add_div, div_self hs.ne']
  have hr : 1 / (x : ℚ) ≤ (roundUp scale x : ℚ) / scale := by
    exact (div_le_div_iff₀ hx' hs).2 (by simpa using h)
  gcongr

inductive Scenario where
  | absent29
  | absent41
  | saturated
  deriving DecidableEq

def missing (s : Scenario) (p : ℕ) : Prop :=
  (s = .absent29 ∧ p = 29) ∨ (s = .absent41 ∧ p = 41)

instance (s : Scenario) (p : ℕ) : Decidable (missing s p) := inferInstanceAs
  (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

def forced (s : Scenario) (p : ℕ) : Prop :=
  s = .saturated ∧ (p = 29 ∨ p = 41)

instance (s : Scenario) (p : ℕ) : Decidable (forced s p) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

def legal (s : Scenario) (p e : ℕ) : Prop :=
  (e = 2 → ¬ missing s p) ∧ (forced s p → e = 2) ∧
  ¬ 3 ∣ p^e+1 ∧ ¬ 5 ∣ p^e+1 ∧ ¬ 7 ∣ p^e+1 ∧ ¬ 169 ∣ p^e+1 ∧
  (s = .saturated → p ≠ 41 → ¬ 29 ∣ p^e+1)

instance (s : Scenario) (p e : ℕ) : Decidable (legal s p e) := by
  unfold legal
  infer_instance

def donorCost (p e : ℕ) : ℕ := if 13 ∣ p^e+1 then 1 else 0

def cost (p e : ℕ) : ℕ := if e = 0 ∨ 7 ≤ e then 0 else donorCost p e

def weight (p e : ℕ) : ℚ := if e = 0 then 1 else 1 + 1 / (p^e : ℕ)

theorem weight_nonneg (p e : ℕ) : 0 ≤ weight p e := by
  unfold weight
  split <;> positivity

def matchingWeight (s : Scenario) (p k e : ℕ) : ℕ :=
  if legal s p e ∧ donorCost p e = k then factorRounded (p^e) else 0

/-- Structural trial division, so the numerical certificate reduces in the kernel. -/
def trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if p < d*d then true else if d ∣ p then false else trial p fuel (d+2)

def primeCandidate (p : ℕ) : Bool :=
  p == 2 || (p % 2 == 1 && trial p p 3)

theorem trial_of_prime {p : ℕ} (hp : p.Prime) (fuel d : ℕ) (hd : 2 ≤ d) :
    trial p fuel d = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    unfold trial
    split
    · rfl
    · rename_i hsq
      have hdlt : d < p := by
        have hle : d*d ≤ p := by omega
        have hd2 := Nat.mul_le_mul_right d hd
        omega
      have hnd : ¬ d ∣ p := fun h => by
        rcases (Nat.dvd_prime hp).mp h with h1 | heq <;> omega
      rw [if_neg hnd]
      exact ih _ (by omega)

theorem primeCandidate_of_prime {p : ℕ} (hp : p.Prime) : primeCandidate p = true := by
  by_cases h2 : p = 2
  · simp [primeCandidate, h2]
  · have hpodd := hp.odd_of_ne_two h2
    have hmod : p % 2 = 1 := by obtain ⟨k,hk⟩ := hpodd; omega
    simp [primeCandidate, hmod, trial_of_prime hp p 3 (by decide)]

def bound (s : Scenario) (p k : ℕ) : ℕ :=
  if primeCandidate p = true ∧ p ≠ 13 then
    max (if k = 0 ∧ ¬ forced s p then factorRounded (p^7) else 0)
      (max (matchingWeight s p k 2)
        (max (matchingWeight s p k 3)
          (max (matchingWeight s p k 4)
            (max (matchingWeight s p k 5) (matchingWeight s p k 6)))))
  else if k = 0 then scale else 0

theorem weight_le_bound (s : Scenario) {p e : ℕ} (hp : 0 < p)
    (h : (e = 0 ∨ (p.Prime ∧ p ≠ 13 ∧ 2 ≤ e ∧ legal s p e)) ∧
      (forced s p → e = 2)) :
    weight p e ≤ normalized (bound s p (cost p e)) := by
  by_cases he : e = 0
  · subst e
    have hforce : ¬ forced s p := fun hforce => by simpa using h.2 hforce
    simp [weight, cost]
    by_cases hprime : primeCandidate p = true ∧ p ≠ 13
    · simp [bound, hprime, hforce]
      exact (by
        unfold normalized factorRounded
        have hs : (0:ℚ) < (scale : ℚ) := by exact_mod_cast scale_pos
        apply (le_div_iff₀ hs).2
        push_cast
        linarith [Nat.cast_nonneg (α := ℚ) (roundUp scale (p^7))] :
          1 ≤ normalized (factorRounded (p^7))) |>.trans
            (normalized_mono (le_max_left ..))
    · simp [bound, hprime, normalized, scale]
  · obtain ⟨hprime, hp13, he2, hlegal⟩ := h.1.resolve_left he
    have cand := primeCandidate_of_prime hprime
    by_cases he7 : 7 ≤ e
    · have hforce : ¬ forced s p := fun hf => by have := h.2 hf; omega
      simp [weight, he, cost, he7, bound, cand, hp13, hforce]
      have hpow : p^7 ≤ p^e := Nat.pow_le_pow_right hp he7
      have hrat : 1 + 1 / (p^e : ℕ) ≤ (1:ℚ) + 1 / (p^7 : ℕ) := by
        gcongr
      simpa using hrat.trans ((factor_le_factorRounded _ (pow_pos hp _)).trans
        (normalized_mono (le_max_left _ (max (matchingWeight s p 0 2)
          (max (matchingWeight s p 0 3)
            (max (matchingWeight s p 0 4)
              (max (matchingWeight s p 0 5) (matchingWeight s p 0 6))))))))
    · simp [weight, he, cost, he7, bound, cand, hp13]
      rw [← one_div, ← Nat.cast_pow]
      apply (factor_le_factorRounded _ (pow_pos hp _)).trans
      apply normalized_mono
      simp only [le_max_iff]
      interval_cases e <;> simp [matchingWeight, hlegal]

def pick (v : ℕ × ℕ) (k : ℕ) : ℕ := if k = 0 then v.1 else v.2

def step (s : Scenario) (v : ℕ × ℕ) (p : ℕ) : ℕ × ℕ :=
  (roundUp (v.1 * bound s p 0) scale,
   max (roundUp (v.2 * bound s p 0) scale) (roundUp (v.1 * bound s p 1) scale))

theorem rounded_step_le (s : Scenario) (v : ℕ × ℕ) (p b c : ℕ) (h : b+c ≤ 1) :
    normalized (pick v b) * normalized (bound s p c) ≤
      normalized (pick (step s v p) (b+c)) := by
  apply (normalized_roundUp_mul ..).trans
  apply normalized_mono
  have hb : b < 2 := by omega
  have hc : c < 2 := by omega
  interval_cases b <;> interval_cases c <;> simp [pick, step] at *

def run (s : Scenario) (v : ℕ × ℕ) (ps : List ℕ) : ℕ × ℕ :=
  ps.foldl (step s) v

theorem run_sound (s : Scenario) (es : ℕ → ℕ) (ps : List ℕ) (v : ℕ × ℕ) (b : ℕ)
    (hbudget : b + (ps.map (fun p => cost p (es p))).sum ≤ 1)
    (hweight : ∀ p ∈ ps, weight p (es p) ≤ normalized (bound s p (cost p (es p)))) :
    normalized (pick v b) * (ps.map (fun p => weight p (es p))).prod ≤
      normalized (pick (run s v ps) (b + (ps.map (fun p => cost p (es p))).sum)) := by
  induction ps generalizing v b with
  | nil => simp [run]
  | cons p ps ih =>
    have hcur := hweight p (by simp)
    have hstep : b + cost p (es p) ≤ 1 := by simp only [List.map_cons, List.sum_cons] at hbudget; omega
    have hremain : b + cost p (es p) + (ps.map (fun p => cost p (es p))).sum ≤ 1 := by
      simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using hbudget
    have hn : 0 ≤ (ps.map (fun p => weight p (es p))).prod := by
      apply List.prod_nonneg
      simp only [List.mem_map]
      rintro _ ⟨q, _, rfl⟩
      exact weight_nonneg q _
    have hfirst := mul_le_mul_of_nonneg_left hcur (normalized_nonneg (pick v b))
    have hm := (hfirst.trans (rounded_step_le s v p b (cost p (es p)) hstep))
    have hnext := ih (step s v p) (b + cost p (es p)) hremain
      (fun q hq => hweight q (List.mem_cons_of_mem _ hq))
    simpa only [List.map_cons, List.prod_cons, List.sum_cons, ← mul_assoc, ← Nat.add_assoc,
      run, List.foldl_cons] using (mul_le_mul_of_nonneg_right hm hn).trans hnext

theorem run_range_trans (s : Scenario) {v w z : ℕ × ℕ} {a b c : ℕ}
    (left : run s v (List.range' a b) = w)
    (right : run s w (List.range' (a+b) c) = z) :
    run s v (List.range' a (b+c)) = z := by
  unfold run at *
  rw [← List.range'_append_1, List.foldl_append, left, right]

def cutoff : Scenario → ℕ
  | .saturated => 33599
  | _ => 1999

def headPrimes (s : Scenario) : List ℕ := List.range' 11 (cutoff s + 1 - 11)

def headStates (s : Scenario) : ℕ × ℕ := run s (scale, 0) (headPrimes s)

def headCap (s : Scenario) : ℚ :=
  normalized (max (headStates s).1 (headStates s).2)

def tailDeficit (s : Scenario) : ℚ :=
  match s with
  | .saturated => 24 / (210 * (33600-210)) + 1 / (2 * 33600 * 33599)
  | _ => 1 / 4000

def productLimit (s : Scenario) : ℚ :=
  match s with
  | .saturated => 2031249/2000000
  | _ => 10154/10000

theorem head_bound_of_constraints (s : Scenario) (es : ℕ → ℕ)
    (hbudget : ((headPrimes s).map (fun p => cost p (es p))).sum ≤ 1)
    (h : ∀ p ∈ headPrimes s,
        (es p = 0 ∨ (p.Prime ∧ p ≠ 13 ∧ 2 ≤ es p ∧ legal s p (es p))) ∧
        (forced s p → es p = 2)) :
    ((headPrimes s).map (fun p => weight p (es p))).prod ≤ headCap s := by
  have hp : ∀ p ∈ headPrimes s, 0 < p := by
    intro p hp
    obtain ⟨i, _, heq⟩ := List.mem_range'.mp hp
    omega
  have h1 : normalized (pick (scale, 0) 0) = 1 := by norm_num [normalized, pick, scale]
  have h2 := run_sound s es (headPrimes s) (scale, 0) 0 (by simpa using hbudget)
    (fun p hmem => weight_le_bound s (hp p hmem) (h p hmem))
  rw [h1, one_mul] at h2
  apply h2.trans
  unfold headCap headStates
  apply normalized_mono
  unfold pick
  split <;> simp

end Erdos1052Residue
