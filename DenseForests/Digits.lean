module

public import DenseForests.Tent
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! The finite distribution of a fresh vector of refinement digits. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal
noncomputable section

namespace DenseForests

/-- The finite product law of the coordinate digits. -/
def digitMeasure (d : ℕ) : Measure (Fin d → Fin 3) :=
  Measure.count.withDensity fun a ↦ ENNReal.ofReal (∏ i, digitWeight (a i))

theorem digitMeasure_singleton {d : ℕ} (a : Fin d → Fin 3) :
    digitMeasure d {a} = ENNReal.ofReal (∏ i, digitWeight (a i)) := by
  rw [digitMeasure, withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
    Measure.count_singleton, mul_one]

instance (d : ℕ) : IsProbabilityMeasure (digitMeasure d) := by
  constructor
  rw [digitMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg, sum_productDigitWeight]
  · simp
  · intro a _
    exact Finset.prod_nonneg fun i _ ↦ digitWeight_nonneg (a i)

theorem integral_digitMeasure {d : ℕ} (f : (Fin d → Fin 3) → ℝ) :
    (∫ a, f a ∂digitMeasure d) = ∑ a, (∏ i, digitWeight (a i)) * f a := by
  rw [digitMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_of_countable _) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [integral_count]
  congr 1
  ext a
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ digitWeight_nonneg (a i)),
    smul_eq_mul]

theorem dist_digit_shift_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (x : Fin d → ℝ)
    (a : Fin d → Fin 3) : dist x (fun i ↦ x i + s * digit (a i)) ≤ s := by
  apply (dist_pi_le_iff hs).mpr
  intro i
  rw [Real.dist_eq, show x i - (x i + s * digit (a i)) = -(s * digit (a i)) by ring,
    abs_neg, abs_mul, abs_of_nonneg hs]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (digit_abs_le (a i)) hs

theorem integral_productTent_shift {d : ℕ} {s : ℝ} (hs : 0 < s) (x : Fin d → ℝ) :
    (∫ a, productTent s (fun i ↦ x i - s * digit (a i)) ∂digitMeasure d) =
      productTent (2*s) x := by
  rw [integral_digitMeasure, productTent_refine hs]

end DenseForests
