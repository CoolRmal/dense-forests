module

public import DenseForests.SpiralAvoid
public import DenseForests.SpiralFill
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Packing estimate for annuli

A separated subset of an annulus of bounded width has (O(r^{d-1}))
points. The estimate follows by placing disjoint small balls inside a
slightly thicker annulus.
-/

@[expose] public section

namespace DenseForests

open Set Metric MeasureTheory
open scoped ENNReal

/-- An upper bound for the increment of a natural power. -/
theorem pow_sub_pow_upper {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ d - a ^ d ≤ (d : ℝ) * b ^ (d - 1) * (b - a) := by
  have hb : 0 ≤ b := ha.trans hab
  rw [← geom_sum₂_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hab)
  calc
    _ ≤ ∑ _i ∈ Finset.range d, b ^ (d - 1) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have he : i + (d - 1 - i) = d - 1 := by
        have := Finset.mem_range.mp hi
        omega
      calc
        _ ≤ b ^ i * b ^ (d - 1 - i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (by positivity)
        _ = _ := by rw [← pow_add, he]
    _ = _ := by simp [nsmul_eq_mul]

/-- A fixed-width interval at radius at least one has power increment
bounded by a constant times radius to the power dimension minus one. -/
theorem power_annulus_bound (d : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    (r + 2) ^ d - (max 0 (r - 2)) ^ d ≤ 4 * (d : ℝ) * 3 ^ (d - 1) * r ^ (d - 1) := by
  have h₀ : 0 ≤ max 0 (r - 2) := le_max_left ..
  have hab : max 0 (r - 2) ≤ r + 2 := max_le (by linarith) (by linarith)
  have h₁ : r + 2 - max 0 (r - 2) ≤ 4 := by
    linarith [le_max_right (0 : ℝ) (r - 2)]
  have h₂ : (r + 2) ^ (d - 1) ≤ (3 * r) ^ (d - 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  calc
    _ ≤ (d : ℝ) * (r + 2) ^ (d - 1) * (r + 2 - max 0 (r - 2)) :=
      pow_sub_pow_upper h₀ hab
    _ ≤ (d : ℝ) * (3 * r) ^ (d - 1) * 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)) h₁
        (sub_nonneg.mpr hab) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Count the admissible radii from above. -/
theorem radialIndices_ncard_le {d : ℕ} (hd : 0 < d) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b) :
    ((radialIndices d a b).ncard : ℝ) ≤ b ^ d - a ^ d + 1 := by
  have hb0 : 0 ≤ b := by linarith
  rw [radialIndices_eq hd ha hb0, ncard_Ico_nat]
  have hpow : a ^ d ≤ b ^ d := pow_le_pow_left₀ ha hab _
  have hceil := Nat.ceil_mono (sub_le_sub_right hpow 1)
  have hb' : 0 ≤ b ^ d - 1 := sub_nonneg.mpr (one_le_pow₀ hb)
  rw [Nat.cast_sub hceil]
  linarith [Nat.ceil_lt_add_one hb', Nat.le_ceil (a ^ d - 1)]

/-- The occupied indices near a radius. -/
def nearSpiralIndices (d : ℕ) (r : ℝ) : Set ℕ :=
  {n | |spiralRadius d n - r| ≤ 1}

theorem nearSpiralIndices_estimate {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 1 ≤ r) :
    (nearSpiralIndices d r).Finite ∧
    ((nearSpiralIndices d r).ncard : ℝ) ≤
      (4 * (d : ℝ) * 3 ^ (d - 1) + 1) * r ^ (d - 1) := by
  have ha : 0 ≤ max 0 (r - 2) := le_max_left ..
  have hb : 1 ≤ r + 2 := by linarith
  have hsub : nearSpiralIndices d r ⊆ radialIndices d (max 0 (r - 2)) (r + 2) := by
    intro n hn
    change |spiralRadius d n - r| ≤ 1 at hn
    have h := abs_le.mp hn
    exact ⟨max_le (spiralRadius_pos _ _).le (by linarith [h.1]), by linarith [h.2]⟩
  have hf := radialIndices_finite hd ha (by linarith : 0 ≤ r + 2)
  refine ⟨hf.subset hsub, ?_⟩
  have hN : ((nearSpiralIndices d r).ncard : ℝ) ≤
      ((radialIndices d (max 0 (r - 2)) (r + 2)).ncard : ℝ) := by
    exact_mod_cast ncard_le_ncard hsub hf
  have hge : 1 ≤ r ^ (d - 1) := one_le_pow₀ hr
  calc
    _ ≤ _ := hN
    _ ≤ (r + 2) ^ d - (max 0 (r - 2)) ^ d + 1 :=
      radialIndices_ncard_le hd ha hb (max_le (by linarith) (by linarith))
    _ ≤ _ := by linarith [power_annulus_bound d hr]

open Module

private noncomputable def unitBallVolume (d : ℕ) : ℝ :=
  (volume : Measure (E d)).real (ball (0 : E d) 1)

private theorem volume_ball_pos' {d : ℕ} : 0 < unitBallVolume d := by
  unfold unitBallVolume
  exact ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne

private theorem volume_real_ball {d : ℕ} (hd : 0 < d) (x : E d) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (E d)).real (ball x r) = r ^ d * unitBallVolume d := by
  by_cases h : r = 0
  · subst r
    simp [zero_pow hd.ne']
  · rw [measureReal_def,
      Measure.addHaar_ball_of_pos (volume : Measure (E d)) x (lt_of_le_of_ne hr (Ne.symm h))]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _), unitBallVolume, measureReal_def]

private theorem subset_annulus_of_ball {d : ℕ} {x : E d} {r s : ℝ}
    (hs : s ≤ 1) (hx : |‖x‖ - r| ≤ 1) :
    ball x s ⊆ ball (0 : E d) (r + 2) \ ball 0 (max 0 (r - 2)) := by
  intro y hy
  have hp := abs_le.mp hx
  rw [mem_ball, dist_eq_norm] at hy
  have hu := norm_le_norm_add_norm_sub x y
  rw [norm_sub_rev x y] at hu
  have hl := norm_le_norm_add_norm_sub y x
  change dist y (0 : E d) < r + 2 ∧ ¬ dist y (0 : E d) < max 0 (r - 2)
  rw [dist_zero_right, not_lt]
  exact ⟨by linarith [hp.2], max_le (norm_nonneg _) (by linarith [hp.1])⟩

/-- The bound for arbitrary finite subsets of a separated annulus. -/
theorem annulus_packing_finset {d : ℕ} (hd : 0 < d) {r s : ℝ} (hr : 1 ≤ r)
    (hs : 0 < s) (hs₁ : s ≤ 1) (B : Finset (E d))
    (hsep : Separated (B : Set (E d)) (2*s)) (hB : ∀ x ∈ B, |‖x‖ - r| ≤ 1) :
    (B.card : ℝ) ≤ (4 * (d : ℝ) * 3 ^ (d - 1) / s ^ d) * r ^ (d - 1) := by
  have hdj : (B : Set (E d)).PairwiseDisjoint fun x ↦ ball x s :=
    fun x hx y hy hxy ↦ ball_disjoint_ball (by linarith [hsep hx hy hxy])
  have hvol := measureReal_biUnion_finset (μ := (volume : Measure (E d))) hdj
    (fun _ _ ↦ measurableSet_ball) (fun _ _ ↦ measure_ball_lt_top.ne)
  simp only [volume_real_ball hd _ hs.le, Finset.sum_const, nsmul_eq_mul] at hvol
  have hsub : (⋃ x ∈ B, ball x s) ⊆ ball (0 : E d) (r + 2) \ ball 0 (max 0 (r - 2)) := by
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨y, hy, hx⟩ := hx
    exact subset_annulus_of_ball hs₁ (hB y hy) hx
  have hfinite : (volume : Measure (E d))
      (ball (0 : E d) (r + 2) \ ball 0 (max 0 (r - 2))) ≠ ∞ :=
    measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne
  have hV := measureReal_mono (μ := (volume : Measure (E d))) hsub hfinite
  have hab : max 0 (r - 2) ≤ r + 2 := max_le (by linarith) (by linarith)
  rw [hvol, measureReal_sdiff (ball_subset_ball hab) measurableSet_ball measure_ball_lt_top.ne,
    volume_real_ball hd _ (show 0 ≤ r + 2 by linarith),
    volume_real_ball hd _ (le_max_left (0 : ℝ) (r - 2))] at hV
  have h1 : (B.card : ℝ) * s ^ d ≤ (r + 2) ^ d - (max 0 (r - 2)) ^ d := by
    apply le_of_mul_le_mul_right _ (volume_ball_pos' (d := d))
    linarith only [hV]
  have h2 := h1.trans (power_annulus_bound d hr)
  have h3 : 0 < s ^ d := pow_pos hs _
  apply (le_div_iff₀ h3).mpr at h2
  convert h2 using 1
  ring

/-- Local finiteness and the packing estimate for arbitrary separated sets. -/
theorem annulus_packing {d : ℕ} (hd : 0 < d) {r s : ℝ} (hr : 1 ≤ r)
    (hs : 0 < s) (hs₁ : s ≤ 1) (S : Set (E d))
    (hsep : Separated S (2*s)) :
    let B := S ∩ {x | |‖x‖ - r| ≤ 1}
    B.Finite ∧ (B.ncard : ℝ) ≤ (4 * (d : ℝ) * 3 ^ (d - 1) / s ^ d) * r ^ (d - 1) := by
  dsimp only
  let B := S ∩ {x | |‖x‖ - r| ≤ 1}
  let K := (4 * (d : ℝ) * 3 ^ (d - 1) / s ^ d) * r ^ (d - 1)
  have hb (A : Finset (E d)) (hA : (A : Set (E d)) ⊆ B) : (A.card : ℝ) ≤ K :=
    annulus_packing_finset hd hr hs hs₁ A
      (fun _ hx _ hy hne ↦ hsep (hA hx).1 (hA hy).1 hne)
      (fun x hx ↦ (hA (show x ∈ (A : Set (E d)) from hx)).2)
  have hfin : B.Finite := by
    by_contra! hinf
    have hinf' : B.Infinite := hinf
    obtain ⟨n, hn⟩ := exists_nat_gt K
    obtain ⟨A, hA, hcard⟩ := hinf'.exists_subset_card_eq n
    exact hn.not_ge (by simpa only [hcard] using hb A hA)
  refine ⟨hfin, ?_⟩
  simpa only [hfin.coe_toFinset, ← ncard_eq_toFinset_card B hfin] using
    hb hfin.toFinset (by rw [hfin.coe_toFinset])

end DenseForests
