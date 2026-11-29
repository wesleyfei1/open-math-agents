import FourExclusion

/-! An ordinary-prime forest can be covered by iterating its unique-parent maps
from its leaves. This is the combinatorial part of PersistentForests.md. -/
namespace Erdos1052Forest

open Filter Set

/-- Edges point downwards in ℕ. Every vertex has at most one parent. -/
structure Forest where
  vertices : Set ℕ
  edge : ℕ → ℕ → Prop
  edge_mem : ∀ {p q}, edge p q → p ∈ vertices ∧ q ∈ vertices
  child_lt : ∀ {p q}, edge p q → q < p
  parent_unique : ∀ {p q r}, edge p r → edge q r → p = q

def Forest.leaves (F : Forest) : Set ℕ :=
  {p | p ∈ F.vertices ∧ ∀ q, ¬F.edge p q}

open Classical in
/-- A root with no parent stays at itself. -/
noncomputable def Forest.parent (F : Forest) (p : ℕ) : ℕ :=
  if h : ∃ q, F.edge q p then h.choose else p

theorem Forest.parent_eq_of_edge (F : Forest) {p q : ℕ} (h : F.edge q p) :
    F.parent p = q := by
  have hex : ∃ a, F.edge a p := ⟨q, h⟩
  unfold Forest.parent
  rw [dif_pos hex]
  exact F.parent_unique hex.choose_spec h

theorem Forest.le_parent (F : Forest) (p : ℕ) : p ≤ F.parent p := by
  unfold Forest.parent
  split
  · rename_i h
    exact (F.child_lt h.choose_spec).le
  · exact le_rfl

theorem Forest.parent_mem (F : Forest) {p : ℕ} (hp : p ∈ F.vertices) :
    F.parent p ∈ F.vertices := by
  unfold Forest.parent
  split
  · rename_i h
    exact (F.edge_mem h.choose_spec).1
  · exact hp

def Forest.orbit (F : Forest) (p : ℕ) : Set ℕ :=
  Set.range (fun n => F.parent^[n] p)

theorem Forest.orbit_subset (F : Forest) {p : ℕ} (hp : p ∈ F.vertices) :
    F.orbit p ⊆ F.vertices := by
  rintro _ ⟨i, rfl⟩
  induction i with
  | zero => exact hp
  | succ i ih =>
    change F.parent^[i+1] p ∈ F.vertices
    rw [Function.iterate_succ_apply']
    exact F.parent_mem ih

/-- Descending from each vertex leads to a leaf in finitely many steps, and the
upward path from that leaf contains the original vertex. -/
theorem Forest.vertices_eq_iUnion (F : Forest) :
    F.vertices = ⋃ p : F.leaves, F.orbit p := by
  ext p
  constructor
  · intro hp
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases hc : ∃ q, F.edge p q
      · obtain ⟨q, he⟩ := hc
        obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (ih q (F.child_lt he) (F.edge_mem he).2)
        obtain ⟨i, hi⟩ := hl
        apply Set.mem_iUnion.mpr
        refine ⟨l, ⟨i+1, ?_⟩⟩
        change F.parent^[i] l = q at hi
        change F.parent^[i+1] l = p
        rw [Function.iterate_succ_apply', hi, F.parent_eq_of_edge he]
      · have hl : p ∈ F.leaves := ⟨hp, fun q h => hc ⟨q, h⟩⟩
        exact Set.mem_iUnion.mpr ⟨⟨p, hl⟩, ⟨0, rfl⟩⟩
  · intro hp
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hp
    exact F.orbit_subset l.property.1 hl

theorem Forest.exists_infinite_orbit (F : Forest) (hL : F.leaves.Finite)
    (hV : F.vertices.Infinite) :
    ∃ p ∈ F.leaves, (F.orbit p).Infinite := by
  by_contra! h
  let : Finite F.leaves := hL.to_subtype
  apply hV
  rw [F.vertices_eq_iUnion]
  exact Set.finite_iUnion (fun p : F.leaves => h p p.property)

/-- Once two parent orbits meet, every subsequent vertex of the first belongs
to the second. -/
theorem Forest.finite_orbit_sdiff_of_merge (F : Forest) {p q i j : ℕ}
    (h : F.parent^[i] p = F.parent^[j] q) :
    (F.orbit p \ F.orbit q).Finite := by
  refine (Set.finite_Iio i).image (fun k => F.parent^[k] p) |>.subset ?_
  intro u hu
  obtain ⟨⟨k, hk⟩, hnot⟩ := hu
  change F.parent^[k] p = u at hk
  have hl : k < i := by
    by_contra! hle
    apply hnot
    refine ⟨(k-i)+j, ?_⟩
    change F.parent^[(k-i)+j] q = u
    rw [Function.iterate_add_apply, ← h, ← Function.iterate_add_apply,
      show (k-i)+i = k by omega, hk]
  exact ⟨k, hl, hk⟩

/-- If every infinite leaf orbit merges with a chosen orbit and there are only
finitely many leaves, the chosen orbit contains all but finitely many vertices. -/
theorem Forest.finite_off_orbit (F : Forest) (hL : F.leaves.Finite) (q : ℕ)
    (hmerge : ∀ p ∈ F.leaves, (F.orbit p).Infinite →
      ∃ i j, F.parent^[i] p = F.parent^[j] q) :
    (F.vertices \ F.orbit q).Finite := by
  let : Finite F.leaves := hL.to_subtype
  have hfin (p : F.leaves) : (F.orbit p \ F.orbit q).Finite := by
    by_cases h : (F.orbit p).Finite
    · exact h.subset Set.sdiff_subset
    · obtain ⟨i, j, hm⟩ := hmerge p p.property h
      exact F.finite_orbit_sdiff_of_merge hm
  refine (Set.finite_iUnion hfin).subset ?_
  intro u hu
  obtain ⟨hv, hn⟩ := hu
  rw [F.vertices_eq_iUnion] at hv
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hv
  exact Set.mem_iUnion.mpr ⟨p, hp, hn⟩

theorem Forest.edge_of_parent_ne (F : Forest) {p : ℕ} (h : F.parent p ≠ p) :
    F.edge (F.parent p) p := by
  classical
  by_cases hc : ∃ q, F.edge q p
  · simpa only [Forest.parent, dif_pos hc] using hc.choose_spec
  · exact (h (by simp [Forest.parent, hc])).elim

/-- An infinite parent orbit is a strictly increasing sequence. -/
theorem Forest.strictMono_of_infinite_orbit (F : Forest) {p : ℕ} (h : (F.orbit p).Infinite) :
    StrictMono (fun i => F.parent^[i] p) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [Function.iterate_succ_apply']
  have hle := F.le_parent (F.parent^[i] p)
  apply lt_of_le_of_ne hle
  intro he
  have hf (j : ℕ) : F.parent^[j] (F.parent^[i] p) = F.parent^[i] p := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, ← he]
  apply h
  refine (Set.finite_Iic i).image (fun k => F.parent^[k] p) |>.subset ?_
  rintro _ ⟨k, rfl⟩
  by_cases hk : k ≤ i
  · exact ⟨k, hk, rfl⟩
  · refine ⟨i, Set.mem_Iic.mpr le_rfl, ?_⟩
    change F.parent^[i] p = F.parent^[k] p
    conv_rhs => rw [← Nat.sub_add_cancel (Nat.le_of_lt (not_le.mp hk)),
      Function.iterate_add_apply, hf]

open Erdos1052Four

/-- Ordinary prime factors that occur at every sufficiently large index. -/
def persistent (n : ℕ → ℕ) : Set ℕ :=
  {p | ∀ᶠ i in atTop, p ∈ ordinary (n i)}

private theorem persistent_prime_odd {n : ℕ → ℕ} {p : ℕ} (hp : p ∈ persistent n) :
    p.Prime ∧ p ≠ 2 := by
  obtain ⟨i, hi⟩ := hp.exists
  obtain ⟨hm, h2, _⟩ := Finset.mem_filter.mp hi
  exact ⟨Nat.prime_of_mem_primeFactors hm, h2⟩

/-- The ordinary factors along a sequence of unitary perfect numbers form a
descending forest when retaining only the persistent factors. -/
def persistentForest (n : ℕ → ℕ) (hn : ∀ i, Erdos1052.IsUnitaryPerfect (n i)) : Forest where
  vertices := persistent n
  edge p q := p ∈ persistent n ∧ q ∈ persistent n ∧ q ∣ p+1
  edge_mem := fun h => ⟨h.1, h.2.1⟩
  child_lt := by
    intro p q h
    obtain ⟨hp, hq, hd⟩ := h
    obtain ⟨hp', hp2⟩ := persistent_prime_odd hp
    obtain ⟨hq', hq2⟩ := persistent_prime_odd hq
    have h2 : 2 ∣ p+1 := even_iff_two_dvd.mp (hp'.odd_of_ne_two hp2).add_one
    have hcop : Nat.Coprime 2 q :=
      ((hq'.coprime_iff_not_dvd).mpr (by
        intro hd
        exact hq2 ((Nat.prime_dvd_prime_iff_eq hq' Nat.prime_two).mp hd))).symm
    have h2q := Nat.le_of_dvd (Nat.succ_pos _) (hcop.mul_dvd_of_dvd_of_dvd h2 hd)
    have := hq'.two_le
    omega
  parent_unique := by
    intro p q r hp hq
    obtain ⟨hp, hr, hpd⟩ := hp
    obtain ⟨hq, _, hqd⟩ := hq
    obtain ⟨i, hpi, hqi, hri⟩ := (hp.and (hq.and hr)).exists
    obtain ⟨hpf, _, ep⟩ := Finset.mem_filter.mp hpi
    obtain ⟨hqf, _, eq⟩ := Finset.mem_filter.mp hqi
    obtain ⟨hrf, hr2, er⟩ := Finset.mem_filter.mp hri
    exact single_donor (hn i) (Nat.prime_of_mem_primeFactors hrf) hr2 er hpf hqf
      (by simpa [ep, Nat.add_comm] using hpd) (by simpa [eq, Nat.add_comm] using hqd)

#print axioms Forest.vertices_eq_iUnion
#print axioms Forest.finite_off_orbit
#print axioms persistentForest

end Erdos1052Forest
