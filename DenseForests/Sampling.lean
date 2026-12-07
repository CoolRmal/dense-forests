module

public import DenseForests.Concentration
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic

/-! # A simultaneous choice of periodic displacements -/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ProbabilityTheory

namespace DenseForests

/-- If the sum of the failure probabilities is less than one, some outcome
passes every test. The tests need not be independent. -/
theorem exists_avoiding_finite_family {Ω T : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset T)
    (bad : T → Set Ω) (p : T → ℝ) (hb : ∀ j ∈ s, P.real (bad j) ≤ p j)
    (hs : ∑ j ∈ s, p j < 1) : ∃ x : Ω, ∀ j ∈ s, x ∉ bad j := by
  classical
  by_contra! h
  have he : (⋃ j ∈ s, bad j) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨j, hj, hbadj⟩ := h x
    exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hj, hbadj⟩⟩
  have hb' : P.real (⋃ j ∈ s, bad j) ≤ ∑ j ∈ s, p j :=
    (measureReal_biUnion_finset_le _ _).trans (sum_le_sum hb)
  rw [he] at hb'
  have hp : P.real Set.univ = 1 := by simp [Measure.real]
  exact not_le_of_gt (hp ▸ hs) hb'

/-- A fixed test may observe different functions of the individual samples.
It has independent contributions when its sites have distinct residues. -/
theorem sample_indep {R I A : Type*} [Fintype R] [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] (r : I ↪ R)
    (f : I → A → ℝ) (hf : ∀ i, Measurable (f i)) :
    iIndepFun (fun i (w : R → A) ↦ f i (w (r i))) (Measure.pi (fun _ ↦ ν)) := by
  have hi : iIndepFun (fun j (w : R → A) ↦ w j) (Measure.pi (fun _ ↦ ν)) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  exact (hi.precomp r.injective).comp f hf

/-- The expected contribution at a site is the expectation with respect to
one digit, even though the full experiment samples a cell of digits. -/
theorem integral_periodic_sample {R A : Type*} [Fintype R] [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] (r : R)
    (f : A → ℝ) (hf : Measurable f) :
    (∫ w : R → A, f (w r) ∂(Measure.pi (fun _ ↦ ν))) = ∫ a, f a ∂ν :=
  (measurePreserving_eval (fun _ : R ↦ ν) r).hasLaw.integral_comp
    hf.aestronglyMeasurable

/-- Simultaneously control a family of tests inside a single periodic cell.
Each test has its own contributing sites and needs distinct residues only
among those sites. -/
theorem exists_periodic_sample {R T A : Type*} [Fintype R] [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] (s : Finset T)
    (I : T → Type*) [∀ t, Fintype (I t)] (r : ∀ t, I t ↪ R)
    (f : ∀ t, I t → A → ℝ) (hf : ∀ t i, Measurable (f t i))
    (b u : T → ℝ) (hb : ∀ t ∈ s, 0 < b t) (hu : ∀ t ∈ s, 0 ≤ u t)
    (hf' : ∀ t ∈ s, ∀ i, ∀ a, 0 ≤ f t i a ∧ f t i a ≤ b t)
    (hbudget : ∑ t ∈ s, 2 * Real.exp (-(u t ^ 2 / b t)) < 1) :
    ∃ w : R → A, ∀ t ∈ s,
      |Real.sqrt (∑ i, f t i (w (r t i))) - Real.sqrt (∑ i, ∫ a, f t i a ∂ν)| ≤ u t := by
  let bad (t : T) := {w : R → A |
    u t < |Real.sqrt (∑ i, f t i (w (r t i))) - Real.sqrt (∑ i, ∫ a, f t i a ∂ν)|}
  let P := Measure.pi (fun _ : R ↦ ν)
  have hbound (t : T) (ht : t ∈ s) : P.real (bad t) ≤ 2 * Real.exp (-(u t ^ 2 / b t)) := by
    have h :=
      sqrt_sum_concentration (P := P) (Finset.univ : Finset (I t))
        (fun i (w : R → A) ↦ f t i (w (r t i)))
        (fun i ↦ (hf t i).comp (measurable_pi_apply _))
        (sample_indep ν (r t) (f t) (hf t))
        (hb t ht) (hu t ht) (fun i _ ↦ ae_of_all _ (fun w ↦ hf' t ht i _))
    simp_rw [show ∀ i : I t, (∫ w : R → A, f t i (w (r t i)) ∂P) =
        ∫ a, f t i a ∂ν from fun i ↦ integral_periodic_sample ν _ _ (hf t i)] at h
    exact h
  obtain ⟨w, hw⟩ := exists_avoiding_finite_family s bad _ hbound hbudget
  exact ⟨w, fun t ht ↦ not_lt.mp (hw t ht)⟩

/-- Coordinates pulled back along an injection still have the product law. -/
theorem hasLaw_periodic_coordinates {R I A : Type*} [Fintype R] [Fintype I]
    [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν] (r : I ↪ R) :
    HasLaw (fun (w : R → A) i ↦ w (r i)) (Measure.pi (fun _ ↦ ν))
      (Measure.pi (fun _ ↦ ν)) := by
  have hi : iIndepFun (fun j (w : R → A) ↦ w j) (Measure.pi (fun _ ↦ ν)) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  exact (hi.precomp r.injective).hasLaw_pi
    (fun i ↦ (measurePreserving_eval (fun _ : R ↦ ν) (r i)).hasLaw)

/-- A family of coordinate blocks drawn from a common cell has a product law
whenever the coordinates are distinct across the entire family. -/
theorem hasLaw_periodic_blocks {R I A : Type*} [Fintype R] [Fintype I]
    [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
    (J : I → Type*) [∀ i, Fintype (J i)] (r : (Σ i, J i) ↪ R) :
    HasLaw (fun (w : R → A) i j ↦ w (r ⟨i, j⟩))
      (Measure.pi (fun i ↦ Measure.pi (fun _ : J i ↦ ν))) (Measure.pi (fun _ ↦ ν)) := by
  let f := MeasurableEquiv.piCurry (fun (i : I) (_ : J i) ↦ A)
  have hf : MeasurePreserving f (Measure.pi (fun _ ↦ ν))
      (Measure.pi (fun i ↦ Measure.pi (fun _ : J i ↦ ν))) := by
    refine ⟨f.measurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_piCurry (fun (i : I) (_ : J i) ↦ ν))
  exact hf.hasLaw.comp (hasLaw_periodic_coordinates ν r)

/-- Observations of disjoint coordinate blocks are independent. -/
theorem periodic_block_indep {R I A : Type*} [Fintype R] [Fintype I]
    [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
    (J : I → Type*) [∀ i, Fintype (J i)] (r : (Σ i, J i) ↪ R)
    (f : ∀ i, (J i → A) → ℝ) (hf : ∀ i, Measurable (f i)) :
    iIndepFun (fun i (w : R → A) ↦ f i (fun j ↦ w (r ⟨i, j⟩)))
      (Measure.pi (fun _ ↦ ν)) := by
  have law := hasLaw_periodic_blocks ν J r
  have h (i : I) : HasLaw (fun (w : R → A) j ↦ w (r ⟨i, j⟩))
      (Measure.pi (fun _ : J i ↦ ν)) (Measure.pi (fun _ ↦ ν)) :=
    (measurePreserving_eval (fun i ↦ Measure.pi (fun _ : J i ↦ ν)) i).hasLaw.comp
      law
  exact ((iIndepFun_iff_hasLaw_pi_pi h).2 law).comp f hf

/-- A uniform logarithmic budget for finitely many tests.
It can be summed with other budgets. -/
theorem finite_test_budget {T : Type*} (s : Finset T) (b u : T → ℝ)
    {K : ℝ} (hK : 0 < K) (h : ∀ t ∈ s, Real.log (4 * K) ≤ u t ^ 2 / b t)
    (hs : (s.card : ℝ) ≤ K) :
    ∑ t ∈ s, 2 * Real.exp (-(u t ^ 2 / b t)) ≤ 1/2 := by
  calc
    ∑ t ∈ s, 2 * Real.exp (-(u t ^ 2 / b t)) ≤ ∑ t ∈ s, 2 * (4*K)⁻¹ := by
      refine sum_le_sum fun t ht ↦ ?_
      rw [← Real.exp_log (show 0 < 4*K by positivity), ← Real.exp_neg]
      gcongr
      exact h t ht
    _ ≤ 1/2 := by
      simp only [sum_const, nsmul_eq_mul]
      field_simp
      nlinarith

end DenseForests
