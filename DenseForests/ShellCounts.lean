module

public import DenseForests.ShellIntegral
public import DenseForests.Annulus
public import DenseForests.SpiralPacking

/-!
# Start and end of the thin-shell estimates

A coarse tent can be integrated over a thicker shell at a cost proportional to the ratio
of widths. At the final stage, the widened shell contains the whole tents for the points counted.
-/

@[expose] public section

open MeasureTheory Set Finset Metric
open scoped ENNReal
noncomputable section
namespace DenseForests

/-- If the thin shell has width h at most M times a coarse scale s, the
starting average is controlled by upper mean bounds in the tangent boxes
of its widened shell. -/
theorem initial_shell_mean_bound (n : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K V : ℝ, 0 < K ∧ 0 < V ∧
      ∀ {ι : Type*} {c : ι → E (n+1)} {R h s t A : ℝ},
        0 < s → 0 < h → h ≤ R → h ≤ M*s →
        (∀ i j, i ≠ j → 2*s ≤ dist (c i).ofLp (c j).ofLp) →
        let R' := R - 2*(↑(n+1) : ℝ)*s
        let H' := h + 4*(↑(n+1) : ℝ)*s
        0 < R' → H' ≤ t → t ≤ R' → t^2 ≤ R'*H' → 0 ≤ A →
        (∀ B : Box (n+1), B.vol = V*H'*t^n → H' ≤ B.width →
          (∫ x in B.carrier, euclideanField c s x) ≤ A*B.vol) →
        (∫ x in shell R h, euclideanField c s x) /
          (volume : Measure (E (n+1))).real (shell R h) ≤ K*A := by
  let _ : NeZero (n+1) := ⟨by omega⟩
  let d : ℝ := (n+1 : ℕ)
  have hd : 0 < d := by dsimp [d]; positivity
  let U := (volume : Measure (E (n+1))).real (closedBall (0 : E (n+1)) 1)
  have hU : 0 < U := ENNReal.toReal_pos (measure_closedBall_pos _ _ zero_lt_one).ne'
    measure_closedBall_lt_top.ne
  obtain ⟨J,hJ,compare⟩ := euclideanField_shell_compare n
  obtain ⟨C,V,hC,hV,cover⟩ := integral_shell_le_of_tangent_boxes n
  let K := J*C*(M+4*d)/(U*d)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,V,hK,hV,?_⟩
  intro ι c R h s t A hs hh hhR hMs hsep
  dsimp only
  intro hR' hHt htR hTh hA hboxes
  let R' := R - 2*d*s
  let H' := h + 4*d*s
  have hR : 0 < R := hh.trans_le hhR
  have hH' : 0 < H' := by dsimp [H']; positivity
  have hR₁ : 0 < R' := hR'
  have hR₂ : R' ≤ R := by dsimp [R']; nlinarith
  have hH₂ : H' ≤ (M+4*d)*s := by dsimp [H']; linarith only [hMs]
  have hc₁ : (∫ x in shell R h, euclideanField c s x) ≤
      J*(h/s)*(∫ x in shell R' H', euclideanField c s x) :=
    compare hs hR hh.le hhR hsep
  have hc₂ : (∫ x in shell R' H', euclideanField c s x) ≤ C*A*R'^n*H' :=
    cover hR₁ hH' hHt htR hTh hA (continuous_euclideanField hs hsep)
      (euclideanField_nonneg _ hs.le) hboxes
  have hc₃ : C*A*R'^n*H' ≤ C*A*R^n*((M+4*d)*s) := by
    gcongr
  have hvlow : U * (d*R^n*h) ≤ (volume : Measure (E (n+1))).real (shell R h) := by
    simpa only [Nat.add_sub_cancel] using shell_volume_lower (d := n+1) (by omega) hR hh.le
  have hvpos : 0 < (volume : Measure (E (n+1))).real (shell R h) :=
    (by positivity : 0 < U * (d*R^n*h)).trans_le hvlow
  apply (div_le_iff₀ hvpos).mpr
  calc
    _ ≤ J*(h/s)*(C*A*R^n*((M+4*d)*s)) :=
      hc₁.trans (mul_le_mul_of_nonneg_left (hc₂.trans hc₃) (by positivity))
    _ = K*A*(U*(d*R^n*h)) := by
      dsimp only [K]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hvlow (mul_nonneg hK.le hA)

/-- The terminal widened shell contains every tent whose limiting centre
falls in the half-open shell. -/
theorem radialShell_count_le_integral {d : ℕ} {ι : Type*} {c a : ι → E d} {s r R h e g : ℝ}
    (hs : 0 < s) (hr : 0 < r)
    (hc : ∀ i j, i ≠ j → 2*s ≤ dist (c i).ofLp (c j).ofLp)
    (ha : ∀ i j, i ≠ j → r ≤ dist (a i) (a j))
    (he : ∀ i, dist (a i) (c i) ≤ e) (hg : (d : ℝ)*s + e ≤ g) :
    ((range a ∩ radialShell R (R+h)).ncard : ℝ) ≤
      ∫ x in shell (R-g) (h+2*g), euclideanField c s x := by
  let B := radialShell (E := E d) R (R+h)
  let W := shell (d := d) (R-g) (h+2*g)
  have hB : B ⊆ closedBall (0 : E d) (R+h) := by
    intro x hx
    exact by simpa only [mem_closedBall, dist_zero_right] using hx.2.le
  have hF := (finite_preimage_compact_of_separated hr ha (isCompact_closedBall (0 : E d) (R+h))).subset
    (Set.preimage_mono hB)
  rw [ncard_range_inter_eq_preimage (injective_of_separated hr ha), ncard_eq_toFinset_card _ hF]
  apply card_le_integral_euclideanField hs hc (isClosed_shell _ _).measurableSet
    (shell_bounded _ _) hF.toFinset
  intro i hi x hx
  apply tentAt_eq_zero hs
  by_contra! hdist
  have hi' : R ≤ ‖a i‖ ∧ ‖a i‖ < R+h := hF.mem_toFinset.mp hi
  apply hx
  have hd := dist_triangle x (c i) (a i)
  rw [dist_comm (c i) (a i)] at hd
  have hd' := (abs_norm_sub_norm_le x (a i)).trans (show dist x (a i) ≤ g by linarith [he i])
  exact ⟨by linarith [(abs_le.mp hd').1, hi'.1], by linarith [(abs_le.mp hd').2, hi'.2]⟩


/-- The precise radial upper estimate used to turn the last mean bound into
a bound on the number of points in a shell. -/
theorem shell_volume_upper {d : ℕ} (hd : 0 < d) {R h : ℝ} (hR : 0 ≤ R) (hh : 0 ≤ h) :
    (volume : Measure (E d)).real (shell R h) ≤
      (volume : Measure (E d)).real (closedBall (0 : E d) 1) *
        ((d : ℝ) * (R+h)^(d-1) * h) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hb : R ≤ R+h := by linarith
  have he : shell (d := d) R h = closedBall 0 (R+h) \ ball 0 R := by
    ext x
    simp only [shell, mem_ofPred_eq, mem_sdiff, mem_closedBall, mem_ball, dist_zero_right,
      not_lt, and_comm]
  rw [he, measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hb))
    measurableSet_ball measure_closedBall_lt_top.ne]
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume (0 : E d) R,
    Measure.addHaar_real_closedBall' volume (0 : E d) (hR.trans hb),
    Measure.addHaar_real_closedBall' volume (0 : E d) hR]
  simp only [finrank_euclideanSpace, Fintype.card_fin, ← sub_mul]
  rw [mul_comm _ (volume.real (closedBall (0 : E d) 1))]
  have hpow := pow_sub_pow_upper (d := d) hR hb
  rw [show R+h-R = h by ring] at hpow
  exact mul_le_mul_of_nonneg_left hpow measureReal_nonneg

end DenseForests
