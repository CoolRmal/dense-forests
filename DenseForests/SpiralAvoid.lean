module

public import DenseForests.Spiral
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp

/-!
# A grid of choices on a sphere

Lift a finite Cartesian grid to the upper hemisphere by adding a first
coordinate. Distinct lifted points retain their separation along the
coordinates of the grid.
-/

@[expose] public section

namespace DenseForests

local notation "V" d:arg => EuclideanSpace ℝ (Fin d)

open Set

/-- At each radius there is a grid of candidate points with separation
at least `s`. The grid has `(⌊r / (s * (k + 1))⌋ + 1)^k` points on
the sphere in dimension `k+1`. -/
theorem sphere_grid (k : ℕ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    let N := ⌊r / (s * (k + 1 : ℝ))⌋₊ + 1
    ∃ f : (Fin k → Fin N) → V (k + 1),
      (∀ u, ‖f u‖ = r) ∧ ∀ u v, u ≠ v → s ≤ dist (f u) (f v) := by
  dsimp only
  let N := ⌊r / (s * (k + 1 : ℝ))⌋₊ + 1
  let coord (u : Fin k → Fin N) (i : Fin k) : ℝ := s * (u i).val
  let f (u : Fin k → Fin N) : V (k + 1) := WithLp.toLp 2 <|
    Fin.cons (Real.sqrt (r ^ 2 - ∑ i, coord u i ^ 2)) (coord u)
  have hk : 0 < (k + 1 : ℝ) := by positivity
  have hden : 0 < s * (k + 1 : ℝ) := mul_pos hs hk
  have hc (u : Fin k → Fin N) (i : Fin k) : 0 ≤ coord u i ∧ coord u i ≤ r / (k + 1 : ℝ) := by
    have hi : (u i).val ≤ ⌊r / (s * (k + 1 : ℝ))⌋₊ := Nat.lt_succ_iff.mp (u i).isLt
    have hf := Nat.floor_le (div_nonneg hr hden.le)
    have hiR : ((u i).val : ℝ) ≤ (⌊r / (s * (k + 1 : ℝ))⌋₊ : ℝ) := by exact_mod_cast hi
    have hi' := hiR.trans hf
    change 0 ≤ s * (u i).val ∧ s * (u i).val ≤ _
    refine ⟨by positivity, (le_div_iff₀ hk).mpr ?_⟩
    rw [mul_assoc s, mul_left_comm]
    exact (le_div_iff₀ hden).mp hi'
  have hsq (u : Fin k → Fin N) : (∑ i, coord u i ^ 2) ≤ r ^ 2 := by
    let t : ℝ := r / (k + 1 : ℝ)
    have ht : 0 ≤ t := div_nonneg hr hk.le
    have he : r = (k + 1 : ℝ) * t := by dsimp [t]; field_simp
    calc
      _ ≤ ∑ _i : Fin k, t ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (hc u i).1 (hc u i).2 _
      _ = k * t ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ r ^ 2 := by
        have hm : (k : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
        rw [he, mul_pow]
        exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  refine ⟨f, ?_, ?_⟩
  · intro u
    apply (sq_eq_sq₀ (norm_nonneg _) hr).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    change Real.sqrt (r ^ 2 - ∑ i, coord u i ^ 2) ^ 2 + ∑ i, coord u i ^ 2 = r ^ 2
    rw [Real.sq_sqrt (sub_nonneg.mpr (hsq u))]
    ring
  · intro u v huv
    have hi : ∃ i, u i ≠ v i := by
      by_contra! h
      exact huv (funext h)
    obtain ⟨i, hi⟩ := hi
    have hi' : (u i).val ≠ (v i).val := fun h ↦ hi (Fin.ext h)
    have habs : 1 ≤ |((u i).val : ℝ) - ((v i).val : ℝ)| := by
      rcases lt_or_gt_of_ne hi' with hh | hh
      · have h1 : ((u i).val : ℝ) + 1 ≤ ((v i).val : ℝ) := by
          exact_mod_cast hh
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have h1 : ((v i).val : ℝ) + 1 ≤ ((u i).val : ℝ) := by
          exact_mod_cast hh
        rw [abs_of_nonneg (by linarith)]
        linarith
    calc
      s = s * 1 := by ring
      _ ≤ s * |((u i).val : ℝ) - ((v i).val : ℝ)| :=
        mul_le_mul_of_nonneg_left habs hs.le
      _ = |(f u - f v) i.succ| := by
        change _ = |s * ((u i).val : ℝ) - s * ((v i).val : ℝ)|
        rw [← mul_sub, abs_mul, abs_of_pos hs]
      _ ≤ dist (f u) (f v) := by
        rw [dist_eq_norm]
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (f u - f v) i.succ

/-- Fewer than one forbidden center per grid point leaves a spherical point
at distance at least `γ` from every forbidden center. -/
theorem sphere_avoids_finset {k : ℕ} {r γ : ℝ} (hr : 0 ≤ r) (hγ : 0 < γ)
    (B : Finset (V (k + 1)))
    (hcard : B.card < (⌊r / ((2 * γ) * (k + 1 : ℝ))⌋₊ + 1) ^ k) :
    ∃ x : V (k + 1), ‖x‖ = r ∧ ∀ y ∈ B, γ ≤ dist x y := by
  classical
  obtain ⟨f, hf, hsep⟩ := sphere_grid k hr (show 0 < 2 * γ by positivity)
  by_contra! hbad
  have h (u : Fin k → Fin (⌊r / ((2 * γ) * (k + 1 : ℝ))⌋₊ + 1)) :
      ∃ y, y ∈ B ∧ dist (f u) y < γ := hbad (f u) (hf u)
  choose y hy hd using h
  let g (u : Fin k → Fin (⌊r / ((2 * γ) * (k + 1 : ℝ))⌋₊ + 1)) : ↥B := ⟨y u, hy u⟩
  have hg : Function.Injective g := by
    intro u v huv
    by_contra hne
    have he : y u = y v := congrArg Subtype.val huv
    have hh := hsep u v hne
    have ht := dist_triangle (f u) (y u) (f v)
    rw [he, dist_comm (y v) (f v)] at ht
    have hu := hd u
    rw [he] at hu
    linarith [hd v]
  have hh := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hh
  exact (not_le.mpr hcard) hh

end DenseForests
