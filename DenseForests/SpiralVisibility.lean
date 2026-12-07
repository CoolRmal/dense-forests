module

public import DenseForests.Box
public import DenseForests.Spiral
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Tactic.FieldSimp

/-!
# Transporting visibility under radial perturbations

Long segments have a subsegment of prescribed length far from the origin.
This permits small perturbations of a forest far away while leaving its
behavior near the origin unrestricted.
-/

@[expose] public section

namespace DenseForests

open Set

/-- Distances to an endpoint on a subsegment are bounded by its length. -/
private theorem dist_le_of_mem_segment {d : ℕ} {x u w : E d}
    (hw : w ∈ segment ℝ x u) : dist w x ≤ dist u x := by
  rw [segment_eq_image_lineMap] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht.1, dist_comm u x]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (dist_nonneg (x := x) (y := u))]

/-- The forest property persists if points sufficiently far out move by a
controlled distance. The length on the right covers a subsegment far enough
out to see a point whose displacement is at most `ε - δ`. -/
theorem visible_of_far_displacement {d : ℕ} {S T : Set (E d)} {L R δ ε : ℝ}
    (hL : 0 < L) (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hvis : Visible S δ L)
    (hmove : ∀ x ∈ S, R ≤ ‖x‖ → ∃ y ∈ T, dist y x ≤ ε - δ) :
    Visible T ε (2 * (R + L + δ)) := by
  have from_end (x y : E d) (hxy : L ≤ dist x y) (hx : R + L + δ ≤ ‖x‖) :
      ∃ z ∈ T, ∃ w ∈ segment ℝ x y, dist z w ≤ ε := by
    have hdist : 0 < dist x y := hL.trans_le hxy
    let t : ℝ := L / dist x y
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hdist).2 hxy⟩
    let u : E d := (AffineMap.lineMap x y) t
    have hux : dist u x = L := by
      rw [show dist u x = ‖t‖ * dist x y from dist_lineMap_left x y t,
        Real.norm_eq_abs, abs_of_nonneg ht.1, div_mul_cancel₀ _ hdist.ne']
    obtain ⟨z, hz, w, hw, hzw⟩ := hvis x u (by rw [dist_comm, hux])
    have hwx : dist w x ≤ L := (dist_le_of_mem_segment hw).trans_eq hux
    have hzx : dist z x ≤ δ + L := (dist_triangle ..).trans (add_le_add hzw hwx)
    have hzR : R ≤ ‖z‖ := by
      have := norm_le_norm_add_norm_sub z x
      rw [← dist_eq_norm] at this
      linarith
    obtain ⟨z', hz', hzz⟩ := hmove z hz hzR
    have huw : segment ℝ x u ⊆ segment ℝ x y :=
      (convex_segment x y).segment_subset (left_mem_segment ℝ x y) (lineMap_mem_segment ℝ x y ht)
    exact ⟨z', hz', w, huw hw, (dist_triangle ..).trans (by linarith)⟩
  intro x y hxy
  have hLxy : L ≤ dist x y := by linarith
  by_cases hx : R + L + δ ≤ ‖x‖
  · exact from_end x y hLxy hx
  · have hy : R + L + δ ≤ ‖y‖ := by
      linarith [dist_le_norm_add_norm x y]
    rw [segment_symm]
    apply from_end y x _ hy
    simpa only [dist_comm y x] using hLxy

/-- A uniformly small perturbation preserves separation, with a margin
equal to twice the maximum displacement. -/
theorem separated_image_of_small_displacement {d : ℕ} {F : Set (E d)}
    {r δ : ℝ} (hsep : Separated F r) (f : F → E d)
    (hmove : ∀ x : F, dist (f x) x.val ≤ δ) :
    Separated (range f) (r - 2 * δ) := by
  intro x hx y hy hxy
  rcases hx with ⟨u, rfl⟩
  rcases hy with ⟨v, rfl⟩
  have huv : u.val ≠ v.val := fun h ↦ hxy (congrArg f (Subtype.ext h))
  have hd := hsep u.property v.property huv
  have ht := dist_triangle4 u.val (f u) (f v) v.val
  rw [dist_comm u.val (f u)] at ht
  linarith [hmove u, hmove v]

/-- Any shell-wise matching can be realized by moving points radially. -/
theorem relocate_by_matching {d : ℕ} {ι : Type*} {F : Set (E d)} {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (e : F ↪ ℕ)
    (he : ∀ x : F, ∃ i, x.val ∈ radialShell (a i) (b i) ∧
      e x ∈ radialIndices d (a i) (b i)) :
    ∃ f : F → E d, (∀ x, ‖f x‖ = spiralRadius d (e x)) ∧
      (∀ x : F, ∃ i, x.val ∈ radialShell (a i) (b i) ∧
        dist (f x) x.val ≤ b i - a i) := by
  have hc (x : F) : ∃ y : E d, ‖y‖ = spiralRadius d (e x) ∧
      ∃ i, x.val ∈ radialShell (a i) (b i) ∧ dist y x.val ≤ b i - a i := by
    obtain ⟨i, hi, hei⟩ := he x
    change a i ≤ ‖x.val‖ ∧ ‖x.val‖ < b i at hi
    change a i ≤ spiralRadius d (e x) ∧ spiralRadius d (e x) < b i at hei
    obtain ⟨y, hy, hdist⟩ := radialReposition ((ha i).trans_le hi.1)
      (spiralRadius_pos d (e x)).le
    refine ⟨y, hy, i, hi, ?_⟩
    rw [hdist, abs_le]
    constructor <;> linarith [hi.1, hi.2, hei.1, hei.2]
  choose f hf hg using hc
  exact ⟨f, hf, hg⟩

end DenseForests
