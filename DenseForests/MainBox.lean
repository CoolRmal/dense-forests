module

public import DenseForests.Initial
public import DenseForests.ProfileRun
public import DenseForests.VolumeScaling

/-!
# Limiting forests with simultaneous tests

The initial thinning fixes the intensity. The same choices that control
rotated boxes can also enforce the additional tests at each refinement.
-/

@[expose] public section

noncomputable section
open Set

namespace DenseForests

open Thinning

/-- Probability that a site survives the initial thinning. -/
def initialDensity (d : ℕ) : ℝ := (1/2 : ℝ) ^ (9 ^ d)

theorem initialDensity_pos (d : ℕ) : 0 < initialDensity d := by
  unfold initialDensity
  positivity

theorem initialDensity_le_one (d : ℕ) : initialDensity d ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- The configurations, their limit, and the estimates from a single run of
the construction. The extra tests act on the same fields as the box tests. -/
structure ForestTestRun (d a : ℕ) [NeZero d] (K C τ : ℝ)
    (T : (m : ℕ) → ExtraTests d a (m+1)) where
  Index : Type
  center : ℕ → Index → E d
  limit : Index → E d
  sep : Separated (range limit) 3
  limit_pairwise : ∀ i j, i ≠ j → 3 ≤ dist (limit i).ofLp (limit j).ofLp
  close : ∀ m i, dist (center m i).ofLp (limit i).ofLp ≤ stepSize m
  initial : ∀ B : Box d,
    |Real.sqrt (B.average (euclideanField (center 0) 1)) - Real.sqrt (initialDensity d)| ≤
      boxStageError K a B 0
  stage_sep : ∀ m i j, i ≠ j → 2 * stepSize m ≤ dist (center m i).ofLp (center m j).ofLp
  stage_box : ∀ m (B : Box d),
    |Real.sqrt (B.average (euclideanField (center (m+1)) (stepSize (m+1)))) -
      Real.sqrt (B.average (euclideanField (center m) (stepSize m)))| ≤ boxStageError K a B (m+1)
  stage_extra : ∀ m (t : (T m).Index),
    |Real.sqrt (regionAverage ((T m).region t) ((T m).volume t)
       (euclideanField (center (m+1)) (stepSize (m+1)))) -
     Real.sqrt (regionAverage ((T m).region t) ((T m).volume t)
       (euclideanField (center m) (stepSize m)))| ≤ (T m).error t
  count : ∀ B : Box d, C * Real.log (2 + 1 / B.width) ≤ B.vol →
    ∀ S : Set (E d), B.openCarrier ⊆ S → S ⊆ B.carrier →
      |((range limit ∩ S).ncard : ℝ) - initialDensity d * B.vol| ≤
        τ * (initialDensity d * B.vol)

private theorem boxStageError_mono {d a m : ℕ} (B : Box d) {K L : ℝ} (hKL : K ≤ L) :
    boxStageError K a B m ≤ boxStageError L a B m := by
  unfold boxStageError
  exact add_le_add
    (mul_le_mul_of_nonneg_right hKL (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right hKL (Real.sqrt_nonneg _))

set_option maxHeartbeats 700000 in
/-- Use square-root concentration and the box estimates to pass from the
periodic refinements to a separated forest of intensity `initialDensity d`. -/
theorem exists_forest_with_tests {d : ℕ} [NeZero d] (hd : 2 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    ∃ K : ℝ, 0 < K ∧ ∃ A : ℕ, 2 ≤ A ∧ ∀ a, A ≤ a →
      ∃ C : ℝ, 0 < C ∧ ∀ T, Nonempty (ForestTestRun d a K C τ T) := by
  obtain ⟨K₀, hK₀, hInit⟩ := exists_initial_stage (d := d) (by omega)
  obtain ⟨K₁, _hK₁, hRun⟩ := exists_profiles d hd
  let K := max K₀ K₁
  have hK : 0 < K := hK₀.trans_le (le_max_left ..)
  obtain ⟨A, hA, hCount⟩ := box_counts_of_stages (d := d) (initialDensity_pos d) hK hτ
  refine ⟨K, hK, A, hA, fun a ha ↦ ?_⟩
  have ha₁ : 1 ≤ a := by omega
  obtain ⟨C, hC, hcount⟩ := hCount a ha
  obtain ⟨ω, hinit⟩ := hInit (a := a) ha₁
  let S : Set (Site d) := {z | retained ω z}
  have hsep (i j : S) (hij : i ≠ j) : 5 ≤ dist (lattice i.val) (lattice j.val) :=
    initialCenters_separated ω i j hij
  refine ⟨C, hC, fun T ↦ ?_⟩
  obtain ⟨c, hc₀, hstep, hdisp, hbox, hextra⟩ :=
    hRun a ha₁ S (cellPeriodic_retained ω) hsep T
  let center (m : ℕ) (i : S) : E d := coords (c m) i.val
  have h₀ (i j : S) (hij : i ≠ j) : 5 ≤ dist (center 0 i).ofLp (center 0 j).ofLp := by
    simpa only [center, hc₀, coords, WithLp.ofLp_toLp] using hsep i j hij
  have hSteps (m : ℕ) (i : S) :
      dist (center m i).ofLp (center (m+1) i).ofLp ≤ stepSize (m+1) := hstep m i.val
  have hInitial (B : Box d) :
      |Real.sqrt (B.average (euclideanField (center 0) 1)) - Real.sqrt (initialDensity d)| ≤
        boxStageError K a B 0 := by
    have he : center 0 = initialCenters ω := by
      funext i
      simp only [center, hc₀, coords, initialCenters, latticeE]
    rw [he]
    exact (hinit B).trans (boxStageError_mono B (le_max_left ..))
  have hBox (m : ℕ) (B : Box d) :
      |Real.sqrt (B.average (euclideanField (center (m+1)) (stepSize (m+1)))) -
        Real.sqrt (B.average (euclideanField (center m) (stepSize m)))| ≤
        boxStageError K a B (m+1) :=
    (hbox m B).trans (boxStageError_mono B (le_max_right ..))
  obtain ⟨f, hf, hclose, hcount_f⟩ := hcount S center h₀ hSteps hInitial hBox
  have hlimit (i j : S) (hij : i ≠ j) :
      3 ≤ dist (f i).ofLp (f j).ofLp := by
    have h := separated_of_dist_le h₀ (hclose 0) i j hij
    norm_num [stepSize] at h
    exact h
  exact ⟨⟨S, center, f, hf, hlimit, hclose, hInitial,
    fun m ↦ siteField_separation (stepSize_pos m) hsep (hdisp m),
    hBox, hextra, hcount_f⟩⟩

/-- Density-one normalization of the limiting box counts. -/
theorem exists_box_forest_proof (d : ℕ) (hd : 2 ≤ d) (τ : ℝ) (hτ : 0 < τ) (hτ₁ : τ < 1) :
    letI : NeZero d := ⟨by omega⟩
    ∃ (F : Set (E d)) (r C : ℝ), 0 < r ∧ 0 < C ∧ Separated F r ∧ LogVisibility F ∧
      ∀ B : Box d, C * Real.log (2 + 1 / B.width) ≤ B.vol →
        |((F ∩ B.carrier).ncard : ℝ) - B.vol| ≤ τ * B.vol ∧
        |((F ∩ B.openCarrier).ncard : ℝ) - B.vol| ≤ τ * B.vol := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨K, _hK, A, _hA, hrun⟩ := exists_forest_with_tests hd hτ
  obtain ⟨C, hC, hChoose⟩ := hrun A le_rfl
  obtain ⟨R⟩ := hChoose (fun m ↦ noExtraTests d A (m+1))
  have hCount (B : Box d) (hB : C * Real.log (2 + 1 / B.width) ≤ B.vol) :
      |((range R.limit ∩ B.carrier).ncard : ℝ) - initialDensity d * B.vol| ≤
        τ * (initialDensity d * B.vol) ∧
      |((range R.limit ∩ B.openCarrier).ncard : ℝ) - initialDensity d * B.vol| ≤
        τ * (initialDensity d * B.vol) :=
    ⟨R.count B hB B.carrier B.openCarrier_subset_carrier Subset.rfl,
     R.count B hB B.openCarrier Subset.rfl B.openCarrier_subset_carrier⟩
  obtain ⟨F, r, hr, hsep, hvis, hbox⟩ := normalize_box_forest (initialDensity_pos d)
    (initialDensity_le_one d) (by norm_num) hC hτ₁ R.sep hCount
  exact ⟨F, r, C, hr, hC, hsep, hvis, hbox⟩

end DenseForests
