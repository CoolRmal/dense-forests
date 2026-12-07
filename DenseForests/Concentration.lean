module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Concentration for square roots of bounded sums -/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ProbabilityTheory

namespace DenseForests

private theorem integrable_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {b : ℝ} (hbound : ∀ᵐ ω ∂P, 0 ≤ X ω ∧ X ω ≤ b) : Integrable X P :=
  (integrable_const b).mono' hX.aestronglyMeasurable
    (hbound.mono fun ω hω ↦ by simpa only [Real.norm_eq_abs, abs_of_nonneg hω.1] using hω.2)

private theorem integrable_exp_mul_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {b : ℝ} (hbound : ∀ᵐ ω ∂P, 0 ≤ X ω ∧ X ω ≤ b) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P := by
  refine (integrable_const (Real.exp (|t| * b))).mono'
    ((hX.const_mul t).exp.aestronglyMeasurable) (hbound.mono fun ω hω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  calc
    t * X ω ≤ |t * X ω| := le_abs_self _
    _ = |t| * X ω := by rw [abs_mul, abs_of_nonneg hω.1]
    _ ≤ |t| * b := mul_le_mul_of_nonneg_left hω.2 (abs_nonneg _)

private theorem exp_mul_secant {x b : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (hxb : x ≤ b)
    (t : ℝ) : Real.exp (t * x) ≤ 1 + (Real.exp (t * b) - 1) / b * x := by
  have h := @convexOn_exp.2 0 (Set.mem_univ _) (t * b) (Set.mem_univ _)
    (1 - x / b) (x / b)
    (sub_nonneg.mpr ((div_le_one hb).mpr hxb)) (div_nonneg hx hb.le)
    (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  have hl : x / b * (t * b) = t * x := by field_simp
  have hr : 1 - x / b + x / b * Real.exp (t * b) =
      1 + (Real.exp (t * b) - 1) / b * x := by ring
  rwa [hl, hr] at h

private theorem mgf_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {b : ℝ} (hb : 0 < b) (hbound : ∀ᵐ ω ∂P, 0 ≤ X ω ∧ X ω ≤ b) (t : ℝ) :
    mgf X P t ≤ Real.exp (((Real.exp (t * b) - 1) / b) * ∫ ω, X ω ∂P) := by
  let a := (Real.exp (t * b) - 1) / b
  calc
    mgf X P t ≤ ∫ ω, (1 + a * X ω) ∂P :=
      integral_mono_ae (integrable_exp_mul_bounded hX hbound t)
        ((integrable_const 1).add ((integrable_bounded hX hbound).const_mul a))
        (hbound.mono fun _ hω ↦ exp_mul_secant hb hω.1 hω.2 t)
    _ = 1 + a * ∫ ω, X ω ∂P := by
      rw [integral_add (integrable_const 1) ((integrable_bounded hX hbound).const_mul a),
        integral_const_mul, integral_const]
      simp
    _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (a * ∫ ω, X ω ∂P)

private theorem mgf_sum_bounded {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X P)
    {b : ℝ} (hb : 0 < b) (hbound : ∀ i ∈ s, ∀ᵐ ω ∂P, 0 ≤ X i ω ∧ X i ω ≤ b)
    (t : ℝ) :
    mgf (∑ i ∈ s, X i) P t ≤
      Real.exp (((Real.exp (t * b) - 1) / b) * ∑ i ∈ s, ∫ ω, X i ω ∂P) := by
  rw [hIndep.mgf_sum hX s, mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) (fun i hi ↦ mgf_bounded (hX i) hb (hbound i hi) t)

private theorem sqrt_chernoff_exponent {a μ b : ℝ} (ha : 0 < a) (hμ : 0 < μ) (hb : 0 < b) :
    let t := Real.log (Real.sqrt a / Real.sqrt μ) / b;
    -(t * a) + (Real.exp (t * b) - 1) / b * μ ≤ -((Real.sqrt a - Real.sqrt μ) ^ 2 / b) := by
  dsimp only
  have hsqa := Real.sq_sqrt ha.le
  have hsqm := Real.sq_sqrt hμ.le
  have hsa := Real.sqrt_pos.2 ha
  have hsm := Real.sqrt_pos.2 hμ
  have hr := Real.one_sub_inv_le_log_of_pos (div_pos hsa hsm)
  rw [inv_div] at hr
  have h1 : (1 - Real.sqrt μ / Real.sqrt a) * a ≤
      Real.log (Real.sqrt a / Real.sqrt μ) * a := mul_le_mul_of_nonneg_right hr ha.le
  have h2 : Real.sqrt μ / Real.sqrt a * a = Real.sqrt μ * Real.sqrt a := by
    calc
      Real.sqrt μ / Real.sqrt a * a = _ * Real.sqrt a ^ 2 := congrArg _ hsqa.symm
      _ = _ := by field_simp
  have h3 : Real.sqrt a / Real.sqrt μ * μ = Real.sqrt a * Real.sqrt μ := by
    calc
      Real.sqrt a / Real.sqrt μ * μ = _ * Real.sqrt μ ^ 2 := congrArg _ hsqm.symm
      _ = _ := by field_simp
  rw [div_mul_cancel₀ _ hb.ne', Real.exp_log (div_pos hsa hsm)]
  apply (mul_le_mul_iff_left₀ hb).mp
  calc
    (-(Real.log (Real.sqrt a / Real.sqrt μ) / b * a) +
        (Real.sqrt a / Real.sqrt μ - 1) / b * μ) * b =
        -(Real.log (Real.sqrt a / Real.sqrt μ) * a) + Real.sqrt a * Real.sqrt μ - μ := by
      rw [← h3]
      field_simp
      ring
    _ ≤ -((Real.sqrt a - Real.sqrt μ) ^ 2 / b) * b := by
      rw [neg_mul, div_mul_cancel₀ _ hb.ne']
      rw [sub_mul, one_mul, h2] at h1
      nlinarith

/-- A Chernoff bound uniform in the mean for the square root of a sum of independent
random variables that lie in a common nonnegative interval almost everywhere. -/
theorem sqrt_sum_concentration {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X P)
    {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u)
    (hbound : ∀ i ∈ s, ∀ᵐ ω ∂P, 0 ≤ X i ω ∧ X i ω ≤ b) :
    P.real {ω | u < |Real.sqrt (∑ i ∈ s, X i ω) - Real.sqrt (∑ i ∈ s, ∫ ω, X i ω ∂P)|} ≤
      2 * Real.exp (-(u^2 / b)) := by
  classical
  let S := ∑ i ∈ s, X i
  let μ := ∑ i ∈ s, ∫ ω, X i ω ∂P
  change P.real {ω | u < |Real.sqrt (∑ i ∈ s, X i ω) - Real.sqrt μ|} ≤ _
  simp_rw [← Finset.sum_apply]
  change P.real {ω | u < |Real.sqrt (S ω) - Real.sqrt μ|} ≤ _
  have hS : Integrable S P :=
    integrable_finsetSum' _ fun i hi ↦ integrable_bounded (hX i) (hbound i hi)
  have hSμ : ∫ ω, S ω ∂P = μ :=
    by
      dsimp [S, μ]
      simp_rw [Finset.sum_apply]
      exact integral_finsetSum _ fun i hi ↦ integrable_bounded (hX i) (hbound i hi)
  have hn : ∀ᵐ ω ∂P, 0 ≤ S ω := by
    filter_upwards [(Filter.eventually_all_finset s).2 hbound] with ω hω
    simpa only [S, Finset.sum_apply] using Finset.sum_nonneg (s := s) (f := fun i ↦ X i ω) (fun i hi ↦ (hω i hi).1)
  have hm : 0 ≤ μ := hSμ ▸ integral_nonneg_of_ae hn
  rcases hm.eq_or_lt' with hm | hm
  · have he := (integral_eq_zero_iff_of_nonneg_ae hn hS).1 (hSμ.trans hm)
    have hevent : {ω | u < |Real.sqrt (S ω) - Real.sqrt μ|} =ᵐ[P] (∅ : Set Ω) := by
      filter_upwards [he] with ω hω
      change S ω = 0 at hω
      simp [hω, hm, not_lt_of_ge hu]
    rw [measureReal_congr hevent, measureReal_empty]
    positivity
  · have hμ := Real.sqrt_pos.2 hm
    have htint (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * S ω)) P :=
      hIndep.integrable_exp_mul_sum hX fun i hi ↦ integrable_exp_mul_bounded (hX i) (hbound i hi) t
    have hamp (a : ℝ) (ha : 0 < a) :
        let t := Real.log (Real.sqrt a / Real.sqrt μ) / b
        Real.exp (-t * a) * mgf S P t ≤
          Real.exp (-((Real.sqrt a - Real.sqrt μ) ^ 2 / b)) := by
      dsimp only
      refine (mul_le_mul_of_nonneg_left (mgf_sum_bounded s X hX hIndep hb hbound _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, neg_mul, Real.exp_le_exp]
      exact sqrt_chernoff_exponent ha hm hb
    let Up := {ω | u < Real.sqrt (S ω) - Real.sqrt μ}
    let Lo := {ω | u < -(Real.sqrt (S ω) - Real.sqrt μ)}
    have hset : {ω | u < |Real.sqrt (S ω) - Real.sqrt μ|} = Up ∪ Lo := by
      ext ω
      simp only [Up, Lo, Set.mem_ofPred_eq, Set.mem_union, lt_abs]
    rw [hset]
    refine (measureReal_union_le Up Lo).trans ?_
    rw [two_mul]
    apply add_le_add
    · let a := (Real.sqrt μ + u)^2
      have ha : 0 < a := sq_pos_of_pos (by linarith)
      have hsq : Real.sqrt a = Real.sqrt μ + u := Real.sqrt_sq (by linarith)
      let t := Real.log (Real.sqrt a / Real.sqrt μ) / b
      have ht : 0 ≤ t := div_nonneg (Real.log_nonneg ((one_le_div hμ).mpr (by linarith))) hb.le
      calc
        P.real Up ≤ P.real {ω | a ≤ S ω} := by
          apply measureReal_mono (h₂ := measure_ne_top _ _)
          intro ω hω
          change u < Real.sqrt (S ω) - Real.sqrt μ at hω
          have hpos : 0 < Real.sqrt (S ω) := by linarith
          have hs : 0 ≤ S ω := by
            by_contra! h
            rw [Real.sqrt_eq_zero_of_nonpos h.le] at hpos
            exact lt_irrefl _ hpos
          have h := Real.sq_sqrt hs
          dsimp [a]
          nlinarith [sq_nonneg (Real.sqrt (S ω) - (Real.sqrt μ + u))]
        _ ≤ Real.exp (-t * a) * mgf S P t := measure_ge_le_exp_mul_mgf a ht (htint t)
        _ ≤ _ := by
          have h := hamp a ha
          change Real.exp (-t * a) * mgf S P t ≤ _ at h
          rw [hsq] at h
          convert h using 2; ring
    · by_cases hlow : u < Real.sqrt μ
      · let a := (Real.sqrt μ - u) ^ 2
        have ha : 0 < a := sq_pos_of_pos (by linarith)
        have hsq : Real.sqrt a = Real.sqrt μ - u := Real.sqrt_sq (by linarith)
        let t := Real.log (Real.sqrt a / Real.sqrt μ) / b
        have ht : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (Real.log_nonpos (by positivity) ((div_le_one hμ).mpr (by linarith))) hb.le
        calc
          P.real Lo ≤ P.real {ω | S ω ≤ a} := by
            apply measureReal_mono (h₂ := measure_ne_top _ _)
            intro ω hω
            change u < -(Real.sqrt (S ω) - Real.sqrt μ) at hω
            rcases le_total (S ω) 0 with h | h
            · exact h.trans (sq_nonneg _)
            · have hsq' := Real.sq_sqrt h
              dsimp [a]
              nlinarith [Real.sqrt_nonneg (S ω), sq_nonneg (Real.sqrt μ - u - Real.sqrt (S ω))]
          _ ≤ Real.exp (-t * a) * mgf S P t := measure_le_le_exp_mul_mgf a ht (htint t)
          _ ≤ _ := by
            have h := hamp a ha
            change Real.exp (-t * a) * mgf S P t ≤ _ at h
            rw [hsq] at h
            convert h using 2; ring
      · have hzero : Lo = ∅ := by
          ext ω
          change u < -(Real.sqrt (S ω) - Real.sqrt μ) ↔ False
          constructor
          · intro hω
            linarith [not_lt.mp hlow, Real.sqrt_nonneg (S ω)]
          · exact False.elim
        rw [hzero, measureReal_empty]
        positivity

end DenseForests
