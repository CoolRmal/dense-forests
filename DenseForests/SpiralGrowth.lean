module

public import DenseForests.SpiralTransfer
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Radius cutoffs for logarithmically shrinking shells

A radial displacement bounded by a constant times log(radius)/radius is
at most ε away from the origin beyond a constant multiple of
ε⁻¹ log(2/ε). This is within the visibility scale in all dimensions d≥2.
-/

@[expose] public section

namespace DenseForests

open Set Filter
open scoped Topology

/-- Scaling by a factor at least one changes only the visibility constant. -/
theorem logVisibility_smul {d : ℕ} {F : Set (E d)} (hF : LogVisibility F) {D : ℝ}
    (hD : 1 ≤ D) : LogVisibility (((D • ·) : E d → E d) '' F) := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨A, hA, hAv⟩ := hF
  let p : ℤ := 1 - (d : ℤ)
  let M := 1 + Real.log D / Real.log 2
  have hM : 0 < M := by dsimp [M]; positivity [Real.log_nonneg hD]
  let C := D * (A / D ^ p) * M
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ε hε he
  have hεδ : Real.log (2 / (ε / D)) ≤ M * Real.log (2 / ε) := by
    have hlde : Real.log 2 ≤ Real.log (2 / ε) :=
      Real.log_le_log (by norm_num) ((le_div_iff₀ hε).mpr (by linarith))
    have h := mul_le_mul_of_nonneg_left hlde
      (div_nonneg (Real.log_nonneg hD) (Real.log_pos (by norm_num) : 0 < Real.log 2).le)
    rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num) : 0 < Real.log 2).ne'] at h
    rw [show 2 / (ε / D) = (2 / ε) * D by
        rw [div_div_eq_mul_div]
        ring,
      Real.log_mul (by positivity : 2 / ε ≠ 0) hD0.ne']
    dsimp only [M]
    linarith
  have hvislen :
      D * (A * (ε / D) ^ p * Real.log (2 / (ε / D))) ≤ C * ε ^ p * Real.log (2 / ε) := by
    rw [div_zpow]
    calc
      _ ≤ D * (A * (ε ^ p / D ^ p) * (M * Real.log (2 / ε))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεδ (by positivity)) hD0.le
      _ = _ := by dsimp only [C]; ring
  intro x y hxy
  change C * ε ^ p * Real.log (2 / ε) ≤ dist x y at hxy
  let x' : E d := D⁻¹ • x
  let y' : E d := D⁻¹ • y
  have hx' : D • x' = x := by simp [x', smul_smul, hD0.ne']
  have hy' : D • y' = y := by simp [y', smul_smul, hD0.ne']
  have hdist : D * dist x' y' = dist x y := by
    calc
      _ = dist (D • x') (D • y') := by rw [dist_smul₀ D x' y', Real.norm_eq_abs, abs_of_pos hD0]
      _ = _ := by rw [hx', hy']
  have hlat : A * (ε / D) ^ p * Real.log (2 / (ε / D)) ≤ dist x' y' := by
    apply le_of_mul_le_mul_left _ hD0
    rw [hdist]
    exact hvislen.trans hxy
  obtain ⟨z, hz, w, hw, hzw⟩ := hAv (ε / D) (by positivity) ((div_le_one hD0).mpr
    (he.trans hD)) x' y' hlat
  refine ⟨D • z, ⟨z, hz, rfl⟩, D • w, ?_, ?_⟩
  · rw [segment_eq_image_lineMap] at hw ⊢
    obtain ⟨t, ht, rfl⟩ := hw
    refine ⟨t, ht, ?_⟩
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, smul_add]
    rw [show D • ((1 - t) • x') = (1 - t) • (D • x') by rw [smul_comm]]
    rw [show D • (t • y') = t • (D • y') by rw [smul_comm]]
    rw [hx', hy']
  · rw [dist_smul₀ D z w, Real.norm_eq_abs, abs_of_pos hD0]
    exact ((le_div_iff₀ hD0).mp hzw).trans_eq' (mul_comm _ _)

/-- A coarse envelope for the logarithmic displacement. Only the scale
of this bound matters, so we use explicit constants with slack. -/
theorem log_over_radius_cutoff {C : ℝ} (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let R := B * ε⁻¹ * Real.log (2 / ε)
      0 < R ∧ ∀ r : ℝ, R ≤ r → C * Real.log (2 + r) / r ≤ ε / 2 := by
  let B : ℝ := (32 * (C + 1)) ^ 2
  have hC' : 0 < C + 1 := by linarith
  have hB : 0 < B := by dsimp [B]; positivity
  have hBmin : 2 ≤ B := by dsimp [B]; nlinarith [sq_nonneg C]
  have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by positivity)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  refine ⟨B, hB, fun ε hε he ↦ ?_⟩
  let L := Real.log (2 / ε)
  let R := B * ε⁻¹ * L
  have hL : (1:ℝ)/2 ≤ L := hlog2.trans
    (Real.log_le_log (by norm_num) ((le_div_iff₀ hε).mpr (by linarith)))
  have hLpos : 0 < L := by linarith
  have heu : 1 ≤ ε⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hε).mpr (by simpa using he)
  have hR : 0 < R := by dsimp [R]; positivity
  have hR₁ : 1 ≤ R := by
    dsimp [R]
    have h₁ : B ≤ B * ε⁻¹ := le_mul_of_one_le_right hB.le heu
    nlinarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ B * ε⁻¹ by positivity)]
  refine ⟨hR, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := hR.trans_le hr
  have hlogR : Real.log R ≤ 64 * (C + 1) + 2 * L := by
    dsimp only [R, B]
    rw [Real.log_mul (by positivity : (32 * (C + 1)) ^ 2 * ε⁻¹ ≠ 0) hLpos.ne',
      Real.log_mul (by positivity : (32 * (C + 1)) ^ 2 ≠ 0) (inv_ne_zero hε.ne'),
      Real.log_pow]
    have hlogB := Real.log_le_sub_one_of_pos (show 0 < 32 * (C + 1) by positivity)
    have hlogL := Real.log_le_sub_one_of_pos hLpos
    have hinv : Real.log ε⁻¹ ≤ L := by
      apply Real.log_le_log (by positivity)
      rw [show 2 / ε = 2 * ε⁻¹ by ring]
      nlinarith
    push_cast
    linarith
  have hlog_ratio : Real.log ((2 + r) / R) ≤ (2 + r) / R - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog : Real.log (2 + r) ≤ (64 * (C + 1) + 2 * L + 3 * (r / R)) := by
    rw [Real.log_div (by positivity : 2 + r ≠ 0) hR.ne'] at hlog_ratio
    have hrv : 1 ≤ r := hR₁.trans hr
    have hlin : (2 + r) / R ≤ 3 * (r / R) := by
      rw [← mul_div_assoc]
      gcongr
      linarith
    linarith
  have hlogC : C * Real.log (2 + r) ≤ (ε / 2) * r := by
    have hlogC' := mul_le_mul_of_nonneg_left hlog hC
    have hbase : C * (64 * (C + 1) + 2 * L + 3) ≤ B * L / 2 := by
      have h₀ : C * 64 * (C + 1) ≤ 128 * (C + 1)^2 * L := by
        nlinarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ (C + 1)^2 by positivity), sq_nonneg C]
      have h₁ : 3 * C ≤ 6 * C * L :=
        by nlinarith [mul_le_mul_of_nonneg_left hL hC]
      have h₂ : C ≤ (C + 1)^2 := by nlinarith [sq_nonneg C]
      have h₃ := mul_le_mul_of_nonneg_right h₂ hLpos.le
      dsimp [B]
      nlinarith only [h₀, h₁, h₃,
        mul_nonneg (sq_nonneg (C+1)) hLpos.le]
    have hratio : 1 ≤ r / R := (le_div_iff₀ hR).mpr (by simpa using hr)
    have h₀ : 64 * (C + 1) + 2 * L ≤
        (64 * (C + 1) + 2 * L) * (r / R) :=
      le_mul_of_one_le_right (by positivity) hratio
    have h₁ : C * (64 * (C + 1) + 2 * L + 3 * (r / R)) ≤
        (C * (64 * (C + 1) + 2 * L + 3)) * (r / R) := by
      have h := mul_le_mul_of_nonneg_left h₀ hC
      nlinarith only [h]
    have h₂ := mul_le_mul_of_nonneg_right hbase (show 0 ≤ r / R by positivity)
    have h₃ : B * L / 2 * (r / R) = (ε / 2) * r := by
      dsimp [R]
      field_simp [hB.ne', hLpos.ne', hε.ne']
    exact hlogC'.trans (h₁.trans (h₂.trans_eq h₃))
  exact (div_le_iff₀ hr0).mpr hlogC

/-- The planar scale ε⁻¹ log(2/ε) is bounded by the visibility scale in
every dimension at least two. -/
theorem planar_scale_le_visibilityScale {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε : 0 < ε) (he : ε ≤ 1) :
    ε⁻¹ * Real.log (2 / ε) ≤ visibilityScale d ε := by
  unfold visibilityScale
  have h₀ : (1 : ℤ) - d ≤ -1 := by omega
  have hp := zpow_right_anti₀ hε he h₀
  change ε ^ (-1 : ℤ) ≤ ε ^ (1 - (d : ℤ)) at hp
  rw [zpow_neg_one] at hp
  exact mul_le_mul_of_nonneg_right hp (Real.log_nonneg
    ((le_div_iff₀ hε).mpr (by linarith)))

end DenseForests
