module

public import DenseForests.BoxNet
public import DenseForests.Aggregation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Change of variables and comparison of box averages. -/

@[expose] public section
open scoped Classical ENNReal
open Set MeasureTheory Matrix Finset

noncomputable section
namespace DenseForests.Box

variable {d : ℕ}

/-- Side lengths are clipped below at the current resolution. -/
def effectiveVolume (b : Box d) (s : ℝ) : ℝ := ∏ i, max (b.side i) s

theorem effectiveVolume_pos (b : Box d) (s : ℝ) : 0 < b.effectiveVolume s :=
  prod_pos fun i _ ↦ (b.pos i).trans_le (le_max_left _ _)

theorem effectiveVolume_le_of_close {b b' : Box d} {s ε : ℝ}
    (hs : ε ≤ s) (h : ParameterClose ε b b') :
    b.effectiveVolume s ≤ (2:ℝ)^d * b'.effectiveVolume s := by
  unfold effectiveVolume
  rw [show (2:ℝ)^d = ∏ _i : Fin d, (2:ℝ) by simp, ← Finset.prod_mul_distrib]
  apply prod_le_prod₀ (fun i _ ↦ (b.pos i).le.trans (le_max_left _ _))
  intro i _
  have hδ := (abs_le.mp (h.2.1 i)).2
  have := le_max_left (b'.side i) s
  have := le_max_right (b'.side i) s
  have := (b'.pos i).le
  exact max_le (by linarith) (by linarith)

theorem effectiveVolume_ge_side (b : Box d) (s : ℝ) (hs : 0 ≤ s) (i : Fin d) :
    b.side i * s^(d-1) ≤ b.effectiveVolume s := by
  unfold effectiveVolume
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ max (b.side j) s) (mem_univ i)]
  apply mul_le_mul (le_max_left _ _) _ (by positivity) ((b.pos i).le.trans (le_max_left _ _))
  rw [show s ^ (d-1) = ∏ _j ∈ (univ : Finset (Fin d)).erase i, s by simp]
  exact prod_le_prod₀ (fun _ _ ↦ hs) (fun _ _ ↦ le_max_right _ _)

def cube (d : ℕ) : Set (Fin d → ℝ) :=
  Icc (fun _ ↦ -(1/2)) (fun _ ↦ 1/2)

private theorem mem_cube (v : Fin d → ℝ) : v ∈ cube d ↔ ∀ i, |v i| ≤ 1/2 := by
  unfold cube
  exact ⟨fun hv i ↦ abs_le.mpr ⟨hv.1 i,hv.2 i⟩,
    fun hv ↦ ⟨fun i ↦ (abs_le.mp (hv i)).1,fun i ↦ (abs_le.mp (hv i)).2⟩⟩

private theorem volume_cube (d : ℕ) : volume (cube d) = 1 := by
  have h : (1:ℝ)/2 - -(1/2) = 1 := by norm_num
  rw [cube, Real.volume_Icc_pi]
  simp only [h, ENNReal.ofReal_one, Finset.prod_const_one]

private instance cube_probability (d : ℕ) : IsProbabilityMeasure (volume.restrict (cube d)) :=
  ⟨(Measure.restrict_apply_univ _).trans (volume_cube d)⟩

variable (b : Box d)

theorem continuous_point : Continuous b.point := by
  unfold point
  apply continuous_const.add
  apply b.axes.continuous.comp
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)

private theorem preimage_point_carrier : b.point ⁻¹' b.carrier = cube d := by
  ext v
  rw [Set.mem_preimage, mem_carrier, mem_cube]
  simp only [point, add_sub_cancel_left, LinearIsometryEquiv.symm_apply_apply]
  constructor
  · intro h i
    have hi := h i
    change |b.side i * v i| ≤ b.side i / 2 at hi
    rw [abs_mul, abs_of_pos (b.pos i), ← mul_one_div, mul_le_mul_iff_right₀ (b.pos i)] at hi
    exact hi
  · intro h i
    change |b.side i * v i| ≤ b.side i / 2
    rw [abs_mul, abs_of_pos (b.pos i), ← mul_one_div, mul_le_mul_iff_right₀ (b.pos i)]
    exact h i

private theorem map_point (b : Box d) :
    Measure.map b.point (volume.restrict (cube d)) = ENNReal.ofReal b.vol⁻¹ • volume.restrict b.carrier := by
  let D := (diagonal b.side).mulVecLin
  let A := (fun x : E d ↦ b.center + x) ∘ b.axes ∘ WithLp.toLp 2
  have hA : MeasurePreserving A := (measurePreserving_add_left volume b.center).comp
    (b.axes.measurePreserving.comp (PiLp.volume_preserving_toLp _))
  have hD : LinearMap.det D = b.vol := by
    rw [← LinearMap.det_toMatrix', Matrix.toMatrix'_mulVecLin, Matrix.det_diagonal, vol]
  have hdec : b.point = A ∘ D := by
    funext v
    change b.center + b.axes (WithLp.toLp 2 fun i ↦ b.side i * v i) =
      b.center + b.axes (WithLp.toLp 2 ((diagonal b.side) *ᵥ v))
    congr 3
    funext i
    exact (Matrix.mulVec_diagonal _ _ _).symm
  have hm : Measure.map b.point volume = ENNReal.ofReal b.vol⁻¹ • volume := by
    rw [hdec, ← Measure.map_map hA.measurable D.continuous_on_pi.measurable]
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (hD.trans_ne b.vol_pos.ne'), hD,
      abs_of_pos (inv_pos.mpr b.vol_pos), Measure.map_smul _ hA.measurable.aemeasurable, hA.map_eq]
  rw [← preimage_point_carrier, ← Measure.restrict_map b.continuous_point.measurable
    b.isCompact_carrier.measurableSet, hm, Measure.restrict_smul]

/-- Integral on the box divided by its volume. -/
def average (f : E d → ℝ) : ℝ := (∫ x in b.carrier, f x) / b.vol

theorem average_eq_cube {f : E d → ℝ} (hf : Measurable f) :
    b.average f = ∫ v in cube d, f (b.point v) := by
  rw [← integral_map b.continuous_point.measurable.aemeasurable hf.aestronglyMeasurable,
    map_point, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr b.vol_pos).le]
  simp [average, div_eq_inv_mul, smul_eq_mul]

theorem average_nonneg {f : E d → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ b.average f :=
  div_nonneg (integral_nonneg hf) b.vol_pos.le

/-- Compare the averages by using the same point in the reference cube. -/
theorem abs_average_sub_le {b b' : Box d} {f : E d → ℝ} (hf : Continuous f) {a : ℝ}
    (h : ∀ v : Fin d → ℝ, (∀ i, |v i| ≤ 1/2) → |f (b.point v) - f (b'.point v)| ≤ a) :
    |b.average f - b'.average f| ≤ a := by
  let ν : Measure (Fin d → ℝ) := volume.restrict (cube d)
  have : IsProbabilityMeasure ν := cube_probability d
  have hk : IsCompact (cube d) := isCompact_Icc
  rw [b.average_eq_cube hf.measurable, b'.average_eq_cube hf.measurable]
  have hi : Integrable (fun v ↦ f (b.point v)) ν :=
    (hf.comp b.continuous_point).continuousOn.integrableOn_compact hk
  have hi' : Integrable (fun v ↦ f (b'.point v)) ν :=
    (hf.comp b'.continuous_point).continuousOn.integrableOn_compact hk
  rw [← integral_sub hi hi']
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_ae ((hi.sub hi').norm) (integrable_const a) ?_).trans_eq (by simp)
  change ∀ᵐ v ∂volume.restrict (cube d), ‖f (b.point v) - f (b'.point v)‖ ≤ a
  rw [ae_restrict_iff' hk.measurableSet]
  exact Filter.Eventually.of_forall fun v hv ↦ by
    simpa [Real.norm_eq_abs] using h v ((mem_cube v).mp hv)

theorem average_close {b b' : Box d} {P ε : ℝ} (hP : 1 ≤ P) (hε : 0 ≤ ε)
    (hc : ParameterClose ε b b') (hb' : ∀ i, b'.side i ≤ P)
    {f : E d → ℝ} {K : NNReal} (hf : LipschitzWith K f) :
    |b.average f - b'.average f| ≤ K * ((2*(d:ℝ)^2+1) * P * ε) := by
  apply abs_average_sub_le hf.continuous
  intro v hv
  rw [← Real.dist_eq]
  exact (hf.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (point_close hP hε hc hb' hv) K.coe_nonneg)

end DenseForests.Box
