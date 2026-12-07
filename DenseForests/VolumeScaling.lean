module

public import DenseForests.Box

/-! Rescaling box counts from a fixed positive intensity to unit intensity. -/

@[expose] public section

noncomputable section
open Set MeasureTheory

namespace DenseForests

variable {d : ℕ}

namespace Box

variable (B : Box d)

@[simp] theorem resize_one (h : (0 : ℝ) < 1) : B.resize 1 h = B := by
  cases B
  simp [resize]

@[simp] theorem scale_one (h : (0 : ℝ) < 1) : B.scale 1 h = B := by
  cases B
  simp [scale]

theorem resize_width [NeZero d] (a : ℝ) (ha : 0 < a) :
    (B.resize a ha).width = a * B.width :=
  B.scale_width a ha

theorem scale_scale {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (B.scale s hs).scale t ht = B.scale (t * s) (mul_pos ht hs) := by
  cases B
  simp [scale, smul_smul, mul_assoc]

theorem openCarrier_subset_carrier : B.openCarrier ⊆ B.carrier := by
  intro x hx i
  exact (hx i).le

@[simp] theorem mem_openCarrier (x : E d) :
    x ∈ B.openCarrier ↔ ∀ i, |(B.axes.symm (x - B.center)) i| < B.side i / 2 := Iff.rfl

@[simp] theorem mem_openCarrier_scale (t : ℝ) (ht : 0 < t) (x : E d) :
    t • x ∈ (B.scale t ht).openCarrier ↔ x ∈ B.openCarrier := by
  simp only [mem_openCarrier, scale, ← smul_sub, map_smulₛₗ, RingHom.id_apply, PiLp.smul_apply,
    smul_eq_mul, abs_mul, abs_of_pos ht, mul_div_assoc, mul_lt_mul_iff_right₀ ht]

theorem openCarrier_scale (t : ℝ) (ht : 0 < t) : (B.scale t ht).openCarrier = (t • ·) '' B.openCarrier := by
  ext x
  constructor
  · intro hx
    have htx : t • (t⁻¹ • x) = x := smul_inv_smul₀ ht.ne' _
    exact ⟨t⁻¹ • x, (B.mem_openCarrier_scale t ht _).mp (htx.symm ▸ hx), htx⟩
  · rintro ⟨y, hy, rfl⟩
    exact (B.mem_openCarrier_scale t ht _).mpr hy

theorem ncard_openInter_scale {t : ℝ} (ht : 0 < t) (F : Set (E d)) :
    (((t • ·) '' F) ∩ (B.scale t ht).openCarrier).ncard = (F ∩ B.openCarrier).ncard := by
  have hi : Function.Injective (fun x : E d ↦ t • x) := by
    intro x y h
    simpa [smul_smul, ht.ne'] using congrArg (t⁻¹ • ·) h
  rw [B.openCarrier_scale t ht, ← Set.image_inter hi, Set.ncard_image_of_injective _ hi]

theorem mem_resize_open_of_dist_lt [NeZero d] {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    {x y : E d} (hx : x ∈ (B.resize s hs).carrier)
    (hy : dist y x < (t - s) * B.width / 2) :
    y ∈ (B.resize t (hs.trans_le hst)).openCarrier := by
  intro i
  have heq : B.axes.symm (y - B.center) =
      B.axes.symm (y - x) + B.axes.symm (x - B.center) := by
    rw [← map_add]
    congr 1
    abel
  have h1 := abs_coord_le_norm (B.axes.symm (y - x)) i
  rw [B.axes.symm.norm_map, ← dist_eq_norm] at h1
  have h2 : |B.axes.symm (x - B.center) i| ≤ s * B.side i / 2 := hx i
  have h3 := mul_le_mul_of_nonneg_left (B.width_le i) (sub_nonneg.mpr hst)
  change |B.axes.symm (y - B.center) i| < t * B.side i / 2
  rw [heq, PiLp.add_apply]
  apply (abs_add_le _ _).trans_lt
  nlinarith

end Box

/-- A common spatial dilation turns counts of intensity q into counts of intensity one. -/
theorem normalize_box_forest [NeZero d] {F : Set (E d)} {q r C τ : ℝ}
    (hq : 0 < q) (hq₁ : q ≤ 1) (hr : 0 < r) (hC : 0 < C) (hτ : τ < 1)
    (hF : Separated F r)
    (hbox : ∀ B : Box d, C * Real.log (2 + 1 / B.width) ≤ B.vol →
      |((F ∩ B.carrier).ncard : ℝ) - q * B.vol| ≤ τ * (q * B.vol) ∧
      |((F ∩ B.openCarrier).ncard : ℝ) - q * B.vol| ≤ τ * (q * B.vol)) :
    ∃ (G : Set (E d)) (s : ℝ), 0 < s ∧ Separated G s ∧ LogVisibility G ∧
      ∀ B : Box d, C * Real.log (2 + 1 / B.width) ≤ B.vol →
        |((G ∩ B.carrier).ncard : ℝ) - B.vol| ≤ τ * B.vol ∧
        |((G ∩ B.openCarrier).ncard : ℝ) - B.vol| ≤ τ * B.vol := by
  let t : ℝ := q ^ (1 / (d : ℝ))
  let G : Set (E d) := ((t • ·) : E d → E d) '' F
  have ht : 0 < t := Real.rpow_pos_of_pos hq _
  have ht₁ : t ≤ 1 := Real.rpow_le_one hq.le hq₁ (by positivity)
  have htq : t ^ d = q := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    rw [div_mul_cancel₀ (1 : ℝ) (by exact_mod_cast (NeZero.ne d)), Real.rpow_one]
  have hG : ∀ B : Box d, C * Real.log (2 + 1 / B.width) ≤ B.vol →
      |((G ∩ B.carrier).ncard : ℝ) - B.vol| ≤ τ * B.vol ∧
      |((G ∩ B.openCarrier).ncard : ℝ) - B.vol| ≤ τ * B.vol := by
    intro B hB
    have htinv : 0 < t⁻¹ := inv_pos.mpr ht
    have hinv₁ : 1 ≤ t⁻¹ := one_le_inv₀ ht |>.2 ht₁
    let P := B.scale t⁻¹ htinv
    have hPB : P.scale t ht = B := by
      dsimp only [P]
      rw [B.scale_scale]
      simp [mul_inv_cancel₀ ht.ne']
    have hvol : q * P.vol = B.vol := by rw [← htq, ← P.vol_scale t ht, hPB]
    have hW : B.width ≤ P.width := by
      dsimp only [P]
      rw [B.scale_width]
      exact le_mul_of_one_le_left B.width_pos.le hinv₁
    have hL : C * Real.log (2 + 1 / P.width) ≤ C * Real.log (2 + 1 / B.width) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.log_le_log (by have hp := P.width_pos; positivity)
      gcongr
      exact B.width_pos
    have hsmall := hbox P (hL.trans (hB.trans (hvol ▸ mul_le_of_le_one_left P.vol_pos.le hq₁)))
    have hc := P.ncard_inter_scale ht F
    have ho := P.ncard_openInter_scale ht F
    rw [hPB] at hc ho
    rw [hvol] at hsmall
    simpa only [G, hc, ho] using hsmall
  exact ⟨G, t * r, mul_pos ht hr, (Box.separated_scale ht hF),
    logVisibility_of_boxCount hC hτ (fun B hB ↦ (hG B hB).1), hG⟩

end DenseForests
