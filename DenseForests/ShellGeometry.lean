module

public import DenseForests.Annulus
public import DenseForests.SpiralPacking

/-! Volume and diameter estimates for the enlarged shells used in the tests. -/

@[expose] public section

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal

namespace DenseForests

variable {d : ℕ}

def closedUnitBallVolume (d : ℕ) : ℝ :=
  (volume : Measure (E d)).real (closedBall 0 1)

theorem closedUnitBallVolume_pos (d : ℕ) : 0 < closedUnitBallVolume d :=
  ENNReal.toReal_pos (measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne

/-- The upper estimate for the volume of a shell follows from that for the power increment. -/
theorem shell_volume_upper [NeZero d] {R h : ℝ} (hR : 0 ≤ R) (hh : 0 ≤ h) :
    (volume : Measure (E d)).real (shell R h) ≤
      closedUnitBallVolume d * ((d : ℝ) * (R+h)^(d-1) * h) := by
  have hEq : shell (d := d) R h = closedBall (0 : E d) (R+h) \ ball 0 R := by
    ext x
    simp [shell, and_comm]
  have hsub : ball (0 : E d) R ⊆ closedBall 0 (R+h) :=
    (ball_subset_closedBall).trans (closedBall_subset_closedBall (by linarith))
  have hfin : (volume : Measure (E d)) (closedBall (0 : E d) (R+h)) ≠ ∞ := measure_closedBall_lt_top.ne
  have hrad {r : ℝ} (hr : 0 ≤ r) :
      (volume : Measure (E d)).real (closedBall 0 r) = r^d * closedUnitBallVolume d := by
    simpa [closedUnitBallVolume] using
      (Measure.addHaar_real_closedBall' (volume : Measure (E d)) 0 hr)
  rw [hEq, measureReal_sdiff hsub measurableSet_ball hfin]
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume _ R,
    hrad hR, hrad (add_nonneg hR hh)]
  rw [← sub_mul, mul_comm (closedUnitBallVolume d)]
  apply mul_le_mul_of_nonneg_right _ (closedUnitBallVolume_pos d).le
  simpa using pow_sub_pow_upper hR (show R ≤ R+h by linarith)

/-- The shell of test points extends a target shell by h on each side, has
comparable volume, and fits into a set of diameter less than the chosen period. -/
theorem enlarged_shell_estimates [NeZero d] {R r h b : ℝ}
    (hR : 8 * ((d : ℝ)+1) ≤ R) (hr : R ≤ r) (hru : r+b ≤ 2*R)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hb : h ≤ b) (hb' : b ≤ 2*h) :
    let r' := r-h
    let b' := b+2*h
    0 < r' ∧ 0 < b' ∧ b' ≤ r' ∧
      (∀ x ∈ shell (d := d) r' b', ∀ y ∈ shell (d := d) r' b', dist x y + 2 ≤ 6*R) ∧
      closedUnitBallVolume d * ((d:ℝ) * (R/2)^(d-1) * h) ≤
        (volume : Measure (E d)).real (shell r' b') ∧
      (volume : Measure (E d)).real (shell r' b') ≤
        (closedUnitBallVolume d * (4*d*3^(d-1))) * R^(d-1) * h := by
  dsimp only
  have hRmin : 8 ≤ R := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) d]) hR
  have hR0 : 0 < R := by linarith
  have hr' : 0 < r-h := by linarith
  have hb'0 : 0 < b+2*h := by linarith
  have hru' : (r-h)+(b+2*h) ≤ 3*R := by linarith
  refine ⟨hr', hb'0, by linarith, ?_, ?_, ?_⟩
  · intro x hx y hy
    have hnorm : dist x y ≤ ‖x‖ + ‖y‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
    have hx' := hx.2
    have hy' := hy.2
    linarith
  · have hRw : R/2 ≤ r-h := by linarith
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ R/2) hRw (d-1)
    have H := shell_volume_lower (NeZero.pos d) hr' hb'0.le
    have hk := (closedUnitBallVolume_pos d).le
    refine (mul_le_mul_of_nonneg_left ?_ hk).trans H
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
      (by linarith) hh.le (by positivity)
  · refine (shell_volume_upper hr'.le hb'0.le).trans ?_
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (r-h)+(b+2*h)) hru' (d-1)
    calc
      _ ≤ closedUnitBallVolume d * ((d:ℝ) * (3*R)^(d-1) * (4*h)) := by
        apply mul_le_mul_of_nonneg_left _ (closedUnitBallVolume_pos _).le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) (by linarith)
          hb'0.le (by positivity)
      _ = _ := by rw [mul_pow]; ring

/-- Parameters for the tangent-box cover of an outward enlargement of the
initial shell at a coarse scale. -/
theorem coarse_shell_geometry {d : ℕ} (hd : 0 < d) {R r h b s : ℝ}
    (hR : 8 * ((d:ℝ)+1) ≤ R) (hr : R ≤ r) (hru : r+b ≤ 2*R)
    (hh : 0 < h) (hhs : h ≤ s) (hs₁ : s ≤ 1) (hb : h ≤ b) (hb' : b ≤ 2*h) :
    let r' := r-h-2*(d:ℝ)*s
    let h' := b+2*h+4*(d:ℝ)*s
    let t := Real.sqrt ((R/2)*h')
    R/2 ≤ r' ∧ r' ≤ 2*R ∧ s ≤ h' ∧ h' ≤ 4*((d:ℝ)+1)*s ∧
      h' ≤ t ∧ t ≤ r' ∧ t^2 ≤ r'*h' := by
  dsimp only
  let r' := r-h-2*(d:ℝ)*s
  let h' := b+2*h+4*(d:ℝ)*s
  let t := Real.sqrt ((R/2)*h')
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hs := hh.trans_le hhs
  have hh₁ := hhs.trans hs₁
  have hb₀ := hh.trans_le hb
  have hRR : 0 < R := by linarith
  have hr' : R/2 ≤ r' := by
    dsimp only [r']
    nlinarith [mul_le_mul_of_nonneg_left hs₁ hd₀]
  have hru' : r' ≤ 2*R := by
    dsimp only [r']
    nlinarith [mul_nonneg hd₀ hs.le]
  have hh' : s ≤ h' := by
    dsimp only [h']
    nlinarith [mul_le_mul_of_nonneg_right hd₁ hs.le]
  have hh'0 := hs.trans_le hh'
  have hh'u : h' ≤ 4*((d:ℝ)+1)*s := by dsimp only [h']; linarith
  have hh'R : h' ≤ R/2 := by
    have hds : (d:ℝ)*s ≤ d := by nlinarith [mul_le_mul_of_nonneg_left hs₁ hd₀]
    nlinarith [hh'u]
  have htSq : t^2 = R/2*h' := Real.sq_sqrt (by positivity)
  have ht1 : h' ≤ t := by
    rw [← sq_le_sq₀ hh'0.le (Real.sqrt_nonneg _), htSq]
    nlinarith [mul_le_mul_of_nonneg_right hh'R hh'0.le]
  have ht2 : t ≤ r' := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith), htSq]
    nlinarith [mul_le_mul_of_nonneg_right hr' hh'0.le,
      mul_le_mul_of_nonneg_left (hh'R.trans hr') (by linarith : 0 ≤ r')]
  exact ⟨hr', hru', hh', hh'u, ht1, ht2,
    htSq.trans_le (mul_le_mul_of_nonneg_right hr' hh'0.le)⟩

end DenseForests
