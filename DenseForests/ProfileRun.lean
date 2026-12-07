module

public import DenseForests.Refine

/-! Iterate successful finite choices, keeping the same original lattice sites. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Finset

namespace DenseForests
open Thinning

/-- The test family scheduled at a single positive scale. The error budget
leaves room for the simultaneous box tests. -/
structure ExtraTests (d a m : ℕ) where
  Index : Type
  finite : Fintype Index
  region : Index → Set (E d)
  volume : Index → ℝ
  bound : Index → ℝ
  error : Index → ℝ
  measurable : ∀ t, MeasurableSet (region t)
  bounded : ∀ t, Bornology.IsBounded (region t)
  diameter : ∀ t, ∀ x ∈ region t, ∀ y ∈ region t, dist x y + 2 < period d a m
  bound_pos : ∀ t, 0 < bound t
  error_nonneg : ∀ t, 0 ≤ error t
  volume_pos : ∀ t, 0 < volume t
  contribution_le : ∀ t z, regionAverage (region t) (volume t) (tentAt (stepSize m) z) ≤ bound t
  budget : (∑ t : Index, 2 * Real.exp (-(error t ^ 2 / bound t))) ≤ 1/2

def noExtraTests (d a m : ℕ) : ExtraTests d a m :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, Empty.elim,
    fun t ↦ t.elim, fun t ↦ t.elim, fun t ↦ t.elim,
    fun t ↦ t.elim, fun t ↦ t.elim, fun t ↦ t.elim, fun t ↦ t.elim, by simp⟩

private structure StageState (d a m : ℕ) (S : Set (Site d)) where
  c : Site d → Fin d → ℝ
  periodic : CellPeriodic (period d a m) S
  centers_periodic : CenterPeriodic (period d a m) c
  displacement : ∀ z, dist (c z) (lattice z) ≤ 1-stepSize m

set_option maxHeartbeats 600000 in
theorem exists_profiles (d : ℕ) (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a : ℕ), 1 ≤ a →
      ∀ (S : Set (Site d)) (_hS : CellPeriodic (period d a 0) S),
      (∀ i j : S, i ≠ j → 5 ≤ dist (lattice i.val) (lattice j.val)) →
      ∀ T : (m : ℕ) → ExtraTests d a (m+1),
      ∃ c : ℕ → Site d → Fin d → ℝ,
        c 0 = lattice ∧
        (∀ m z, dist (c m z) (c (m+1) z) ≤ stepSize (m+1)) ∧
        (∀ m z, dist (c m z) (lattice z) ≤ 1-stepSize m) ∧
        (∀ m B : _, |Real.sqrt (B.average (siteField S (c (m+1)) (stepSize (m+1)))) -
          Real.sqrt (B.average (siteField S (c m) (stepSize m)))| ≤ boxStageError K a B (m+1)) ∧
        (∀ m (t : (T m).Index),
          |Real.sqrt (regionAverage ((T m).region t) ((T m).volume t) (siteField S (c (m+1)) (stepSize (m+1)))) -
            Real.sqrt (regionAverage ((T m).region t) ((T m).volume t) (siteField S (c m) (stepSize m)))| ≤
            (T m).error t) := by
  classical
  obtain ⟨K,hK,hstep⟩ := exists_box_refinement d hd
  refine ⟨K,hK,fun a ha S hS hsep T ↦ ?_⟩
  have next (m : ℕ) (u : StageState d a m S) :
      ∃ v : StageState d a (m+1) S,
        (∀ z, dist (u.c z) (v.c z) ≤ stepSize (m+1)) ∧
        (∀ B : Box d, |Real.sqrt (B.average (siteField S v.c (stepSize (m+1)))) -
           Real.sqrt (B.average (siteField S u.c (stepSize m)))| ≤ boxStageError K a B (m+1)) ∧
        (∀ t : (T m).Index,
           |Real.sqrt (regionAverage ((T m).region t) ((T m).volume t) (siteField S v.c (stepSize (m+1)))) -
           Real.sqrt (regionAverage ((T m).region t) ((T m).volume t) (siteField S u.c (stepSize m)))| ≤
           (T m).error t) := by
    let t := T m
    let _ : Fintype t.Index := t.finite
    obtain ⟨v, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hstep a m ha S u.c u.periodic
      u.centers_periodic hsep u.displacement t.Index t.region t.volume t.bound t.error
      t.measurable t.bounded t.diameter t.bound_pos t.error_nonneg t.volume_pos t.contribution_le
      t.budget
    exact ⟨⟨v,h₁,h₂,h₄⟩,h₃,h₅,h₆⟩
  let initial : StageState d a 0 S := ⟨lattice, hS, centerPeriodic_lattice _,
    fun z ↦ by simp [stepSize]⟩
  let states : (m : ℕ) → StageState d a m S :=
    Nat.rec initial fun m previous ↦ Classical.choose (next m previous)
  refine ⟨fun m ↦ (states m).c, rfl, ?_, (fun m ↦ (states m).displacement), ?_, ?_⟩
  · intro m
    exact (Classical.choose_spec (next m (states m))).1
  · intro m
    exact (Classical.choose_spec (next m (states m))).2.1
  · intro m
    exact (Classical.choose_spec (next m (states m))).2.2

end DenseForests
