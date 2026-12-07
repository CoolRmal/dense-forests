module

public import DenseForests.Box
public import DenseForests.Tent

/-! A tent's mass in a rotated box is controlled by the side lengths at the
scale of the tent. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal

namespace DenseForests

variable {d : ℕ}

def tentAt (s : ℝ) (z x : E d) : ℝ := productTent s (x.ofLp - z.ofLp)

theorem tentAt_nonneg {s : ℝ} (hs : 0 ≤ s) (z x : E d) :
    0 ≤ tentAt s z x := productTent_nonneg hs _

theorem tentAt_le {s : ℝ} (hs : 0 ≤ s) (z x : E d) :
    tentAt s z x ≤ s⁻¹ ^ d := productTent_le_inv_pow hs _

theorem integrable_tentAt {s : ℝ} (hs : 0 < s) (z : E d) :
    Integrable (tentAt s z) :=
  (PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_of_integrable
    (integrable_translate_productTent hs z.ofLp)

theorem integral_tentAt {s : ℝ} (hs : 0 < s) (z : E d) :
    (∫ x, tentAt s z x) = 1 := by
  change (∫ x : E d, (fun v : Fin d → ℝ ↦ productTent s (v - z.ofLp)) x.ofLp) = 1
  exact ((PiLp.volume_preserving_ofLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (fun v : Fin d → ℝ ↦ productTent s (v - z.ofLp))).trans
    (integral_translate_productTent hs z.ofLp)

theorem norm_le_sum_coord (x : E d) :
    ‖x‖ ≤ ∑ i : Fin d, |x i| := by
  have hx : x = ∑ i : Fin d, PiLp.single 2 i (x i) := by
    ext i
    simp [WithLp.ofLp_sum]
  conv_lhs => rw [hx]
  calc
    _ ≤ ∑ i : Fin d, ‖PiLp.single 2 i (x i)‖ := norm_sum_le _ _
    _ = _ := by simp [PiLp.norm_single]

theorem tentAt_eq_zero {s : ℝ} (hs : 0 < s) {z x : E d}
    (hx : (d : ℝ)*s < dist x z) : tentAt s z x = 0 := by
  by_contra! h
  have hcoord (i : Fin d) : |(x - z) i| ≤ s := by
    refine (lt_of_not_ge ?_).le
    intro hh
    exact h (productTent_eq_zero hs ⟨i, hh⟩)
  have h' : ‖x - z‖ ≤ (d : ℝ) * s :=
    (norm_le_sum_coord _).trans (by simpa using sum_le_sum (s := (univ : Finset (Fin d))) (fun i _ ↦ hcoord i))
  exact not_lt_of_ge (by simpa [dist_eq_norm] using h') hx

/-- A bound on the part of the support of a single tent lying in the box. -/
theorem tent_box_mass_bound {s : ℝ} (hs : 0 < s) (B : Box d) (z : E d) :
    (∫ x in B.carrier, tentAt s z x) ≤
      s⁻¹ ^ d * ∏ i, min (B.side i) (2 * (d : ℝ) * s) := by
  let f : E d → Fin d → ℝ := fun x ↦ (B.axes.symm (x - B.center)).ofLp
  let r : ℝ := d * s
  let lo : Fin d → ℝ := fun i ↦ max (-(B.side i / 2)) (f z i - r)
  let hi : Fin d → ℝ := fun i ↦ min (B.side i / 2) (f z i + r)
  let U := f ⁻¹' Icc lo hi
  let V := B.carrier ∩ Metric.closedBall z r
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hf : MeasurePreserving f volume volume :=
    (PiLp.volume_preserving_ofLp (Fin d)).comp
      (B.axes.symm.measurePreserving.comp (measurePreserving_sub_right volume B.center))
  have hV : MeasurableSet V :=
    B.isClosed_carrier.measurableSet.inter Metric.isClosed_closedBall.measurableSet
  have hsub : V ⊆ U := by
    rintro x ⟨hx, hd⟩
    have hd' : ‖x - z‖ ≤ r := by simpa [dist_eq_norm] using hd
    have hcoord (i : Fin d) : |f x i - f z i| ≤ r := by
      have ht := Box.abs_coord_le_norm (B.axes.symm (x - z)) i
      rw [B.axes.symm.norm_map] at ht
      have hv : B.axes.symm (x-B.center) - B.axes.symm (z-B.center) =
          B.axes.symm (x-z) := by
        rw [← map_sub]
        congr 1
        abel
      have heq : f x i - f z i = B.axes.symm (x-z) i :=
        congrArg (fun y : E d ↦ y i) hv
      rw [heq]
      exact ht.trans hd'
    refine ⟨fun i ↦ max_le ?_ ?_, fun i ↦ le_min ?_ ?_⟩
    · exact (abs_le.mp (hx i)).1
    · linarith [(abs_le.mp (hcoord i)).1]
    · exact (abs_le.mp (hx i)).2
    · linarith [(abs_le.mp (hcoord i)).2]
  have hfi : Integrable (tentAt s z) := integrable_tentAt hs z
  have hsum : (∫ x in B.carrier, tentAt s z x) = ∫ x in V, tentAt s z x := by
    rw [← integral_indicator B.isClosed_carrier.measurableSet, ← integral_indicator hV]
    congr 1
    ext x
    by_cases hB : x ∈ B.carrier
    · by_cases hR : x ∈ Metric.closedBall z r
      · simp [V, hB, hR]
      · have hz := tentAt_eq_zero hs (by simpa [r] using hR : (d : ℝ) * s < dist x z)
        simp [V, hB, hR, hz]
    · simp [V, hB]
  have hUvol : volume U = ∏ i, ENNReal.ofReal (hi i - lo i) := by
    rw [show U = f ⁻¹' Icc lo hi from rfl, hf.measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc_pi]
  have hUb : volume U ≠ ∞ := by
    rw [hUvol]
    exact ENNReal.prod_ne_top fun i _ ↦ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict V) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top hUb (measure_mono hsub))⟩
  have hcap : volume.real U ≤ ∏ i, min (B.side i) (2 * (d : ℝ) * s) := by
    rw [measureReal_def, hUvol, ENNReal.toReal_prod]
    apply prod_le_prod₀
    · intro i _; exact ENNReal.toReal_nonneg
    · intro i _
      rw [ENNReal.toReal_ofReal']
      apply max_le
      · apply le_min
        · have hh := min_le_left (B.side i / 2) (f z i + r)
          have hl := le_max_left (-(B.side i / 2)) (f z i - r)
          change hi i - lo i ≤ B.side i
          linarith [show hi i ≤ B.side i / 2 from hh,
            show -(B.side i / 2) ≤ lo i from hl]
        · have hh : hi i ≤ f z i + r := min_le_right _ _
          have hl : f z i - r ≤ lo i := le_max_right _ _
          change hi i - lo i ≤ 2 * (d : ℝ) * s
          linarith [show r = (d : ℝ) * s from rfl]
      · exact le_min (B.pos i).le (by positivity)
  calc
    _ = ∫ x in V, tentAt s z x := hsum
    _ ≤ ∫ x in V, s⁻¹ ^ d := by
      refine integral_mono hfi.integrableOn (integrable_const _) (fun x ↦ tentAt_le hs.le z x)
    _ = (s⁻¹ ^ d) * volume.real V := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((measureReal_mono hsub hUb).trans hcap) (by positivity)

theorem tent_box_average_bound (hd : 0 < d) {s : ℝ} (hs : 0 < s) (B : Box d) (z : E d) :
    (∫ x in B.carrier, tentAt s z x) / B.vol ≤
      (2 * (d : ℝ)) ^ d / ∏ i, max (B.side i) s := by
  have hW : 0 < ∏ i, max (B.side i) s :=
    prod_pos fun i _ ↦ (B.pos i).trans_le (le_max_left _ _)
  apply (div_le_div_iff₀ B.vol_pos hW).mpr
  refine (mul_le_mul_of_nonneg_right (tent_box_mass_bound hs B z) hW.le).trans ?_
  rw [mul_assoc, ← prod_mul_distrib]
  have hmul (i : Fin d) : min (B.side i) (2 * (d : ℝ) * s) * max (B.side i) s ≤
      (2 * (d : ℝ) * s) * B.side i := by
    rcases le_total s (B.side i) with h | h
    · rw [max_eq_left h]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (B.pos i).le
    · rw [max_eq_right h]
      have hp : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have ht : s ≤ 2*(d:ℝ)*s := by nlinarith
      calc
        _ ≤ B.side i * s := mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le
        _ ≤ _ := by simpa only [mul_comm (B.side i)] using
          mul_le_mul_of_nonneg_right ht (B.pos i).le
  have hk := prod_le_prod₀ (s := (univ : Finset (Fin d)))
    (f := fun i ↦ min (B.side i) (2 * (d : ℝ) * s) * max (B.side i) s)
    (g := fun i ↦ (2 * (d : ℝ) * s) * B.side i)
    (fun i _ ↦ mul_nonneg (le_min (B.pos i).le (by positivity)) (le_max_of_le_right hs.le))
    (fun i _ ↦ hmul i)
  apply (mul_le_mul_of_nonneg_left hk (by positivity)).trans
  have heq : (∏ i : Fin d, (2 * (d : ℝ) * s) * B.side i) =
      (2 * (d : ℝ) * s) ^ d * B.vol := by
    rw [prod_mul_distrib]
    simp [Box.vol]
  have hs' : s⁻¹ * (2 * (d : ℝ) * s) = 2 * (d : ℝ) := by
    field_simp [hs.ne']
  rw [heq, ← mul_assoc, ← mul_pow, hs']

end DenseForests
