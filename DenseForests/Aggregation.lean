module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith

/-! Combine square-root errors over a partition. -/

@[expose] public section
open Finset Real

namespace DenseForests

theorem sqrt_weighted_difference {ι : Type*} [Fintype ι]
    (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    |√(∑ i, w i * f i) - √(∑ i, w i * g i)| ≤
      √(∑ i, w i * (√(f i) - √(g i))^2) := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ √(w i) * √(f i))
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ √(w i) * √(g i))
  have hx (i : ι) : ‖x i‖^2 = w i * f i := by
    change ‖√(w i) * √(f i)‖^2 = _
    rw [Real.norm_eq_abs, sq_abs, mul_pow, sq_sqrt (hw i), sq_sqrt (hf i)]
  have hy (i : ι) : ‖y i‖^2 = w i * g i := by
    change ‖√(w i) * √(g i)‖^2 = _
    rw [Real.norm_eq_abs, sq_abs, mul_pow, sq_sqrt (hw i), sq_sqrt (hg i)]
  have hxy (i : ι) : ‖(x-y) i‖^2 = w i * (√(f i) - √(g i))^2 := by
    change ‖√(w i) * √(f i) - √(w i) * √(g i)‖^2 = _
    rw [Real.norm_eq_abs, sq_abs, ← mul_sub, mul_pow, sq_sqrt (hw i)]
  simpa only [EuclideanSpace.norm_eq, hx, hy, hxy] using abs_norm_sub_norm_le x y

/-- A common bound survives averaging over a partition. -/
theorem sqrt_average_bound {ι : Type*} [Fintype ι] {w f g : ι → ℝ} {a : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (ha : 0 ≤ a) (he : ∀ i, |√(f i) - √(g i)| ≤ a) :
    |√(∑ i, w i * f i) - √(∑ i, w i * g i)| ≤ a := by
  refine (sqrt_weighted_difference w f g hw hf hg).trans ?_
  rw [sqrt_le_left ha]
  calc
    _ ≤ ∑ i, w i * a^2 := sum_le_sum fun i _ ↦ by
      apply mul_le_mul_of_nonneg_left _ (hw i)
      rw [← sq_abs (√(f i) - √(g i))]
      exact pow_le_pow_left₀ (abs_nonneg _) (he i) 2
    _ = _ := by rw [← sum_mul, hw1, one_mul]

theorem sqrt_sub_bound {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a-b| ≤ ε) :
    |√a - √b| ≤ √ε := by
  have hε := (abs_nonneg _).trans h
  have sa := sq_sqrt ha
  have sb := sq_sqrt hb
  have psa := sqrt_nonneg a
  have psb := sqrt_nonneg b
  rw [← sqrt_sq (abs_nonneg (√a - √b))]
  apply Real.sqrt_le_sqrt
  rw [sq_abs]
  rcases le_total a b with h' | h'
  · have h₁ := sqrt_le_sqrt h'
    rw [abs_of_nonpos (sub_nonpos.mpr h')] at h
    nlinarith only [sa,sb,h,mul_nonneg psa (sub_nonneg.mpr h₁)]
  · have h₁ := sqrt_le_sqrt h'
    rw [abs_of_nonneg (sub_nonneg.mpr h')] at h
    nlinarith only [sa,sb,h,mul_nonneg psb (sub_nonneg.mpr h₁)]

end DenseForests
