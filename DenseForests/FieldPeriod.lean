module

public import DenseForests.RegionDefs
public import DenseForests.BoxAverage

/-! A periodic change of origin is a reindexing of the field. -/

@[expose] public section

noncomputable section
open Filter Set MeasureTheory Finset
open scoped BigOperators

namespace DenseForests
open Thinning
variable {d : ℕ}

theorem siteField_periodic {P : ℕ} {S : Set (Site d)} {c : Site d → Fin d → ℝ}
    (hS : CellPeriodic P S) (hc : CenterPeriodic P c) (s : ℝ) :
    Box.Periodic P (siteField S c s) := by
  intro v x
  let e : S ≃ S :=
    { toFun := fun z ↦ ⟨z.val + residueShift P v, (hS z.val v).mpr z.property⟩
      invFun := fun z ↦ ⟨z.val + residueShift P (-v), (hS z.val (-v)).mpr z.property⟩
      left_inv := fun z ↦ Subtype.ext (by
        ext i
        simp [residueShift, mul_neg])
      right_inv := fun z ↦ Subtype.ext (by
        ext i
        simp [residueShift, mul_neg]) }
  change (∑' z : S, tentAt s (coords c z.val) (x+Box.periodVector P v)) =
    ∑' z : S, tentAt s (coords c z.val) x
  rw [← e.tsum_eq]
  congr 1
  ext i
  have hshift : coords c (e i).val = coords c i.val + Box.periodVector P v := by
    change WithLp.toLp 2 (c (i.val + residueShift P v)) = _
    rw [hc]
    ext j
    simp [coords, lattice, residueShift, Box.periodVector, mul_comm]
  rw [hshift, tentAt, tentAt]
  congr 1
  ext j
  change (x j + (Box.periodVector P v) j) -
    (coords c i.val j + (Box.periodVector P v) j) = x j - coords c i.val j
  ring

theorem siteField_separation {s : ℝ} (_hs : 0 < s) {S : Set (Site d)}
    {c : Site d → Fin d → ℝ}
    (h0 : ∀ i j : S, i ≠ j → 5 ≤ dist (lattice i.val) (lattice j.val))
    (hc : ∀ z, dist (c z) (lattice z) ≤ 1-s) :
    ∀ i j : S, i ≠ j → 2*s ≤ dist (c i.val) (c j.val) := by
  intro i j hij
  have h := dist_triangle4 (lattice i.val) (c i.val) (c j.val) (lattice j.val)
  rw [dist_comm (lattice i.val) (c i.val)] at h
  linarith [h0 i j hij, hc i.val, hc j.val]

theorem lipschitz_siteField {s : ℝ} (hs : 0 < s) {S : Set (Site d)}
    {c : Site d → Fin d → ℝ}
    (h0 : ∀ i j : S, i ≠ j → 5 ≤ dist (lattice i.val) (lattice j.val))
    (hc : ∀ z, dist (c z) (lattice z) ≤ 1-s) :
    LipschitzWith (⟨(d:ℝ) * s⁻¹^(d+1), by positivity⟩ : NNReal) (siteField S c s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  exact abs_euclideanField_sub_le hs (siteField_separation hs h0 hc) x y

theorem effectiveVolume_fine_lower (B : Box d) [NeZero d] (s : ℝ) :
    B.vol * max 1 (s / B.width) ≤ B.effectiveVolume s := by
  classical
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty B.side
  have hw : B.width = B.side i := heq
  have hside := B.pos i
  have hm : B.side i * max 1 (s / B.side i) = max (B.side i) s := by
    rw [mul_max_of_nonneg _ _ hside.le, mul_one, mul_div_cancel₀ _ hside.ne']
  unfold Box.effectiveVolume Box.vol
  rw [← Finset.mul_prod_erase Finset.univ B.side hi,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ max (B.side j) s) hi, hw,
    mul_right_comm, hm]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun j _ ↦ (B.pos j).le) (fun j _ ↦ le_max_left _ _)) ?_
  exact hside.le.trans (le_max_left _ _)

theorem box_diameter_le (B : Box d) {D : ℝ} (hD : ∀ i, B.side i ≤ D)
    {x y : E d} (hx : x ∈ B.carrier) (hy : y ∈ B.carrier) : dist x y ≤ d * D := by
  have hp : ‖B.axes.symm (x-y)‖ ≤ ∑ i, |B.axes.symm (x-y) i| := by
    -- The Euclidean norm is no larger than the sum of the coordinate norms.
    exact norm_le_sum_coord _
  rw [B.axes.symm.norm_map, ← dist_eq_norm] at hp
  refine hp.trans ?_
  suffices hh : (∑ i : Fin d, |B.axes.symm (x-y) i|) ≤ ∑ _ : Fin d, D by
    simpa using hh
  apply sum_le_sum
  intro i _
  have he : B.axes.symm (x-y) = B.axes.symm (x-B.center) - B.axes.symm (y-B.center) := by
    rw [← map_sub]
    congr 1
    abel
  rw [he, PiLp.sub_apply]
  change |B.axes.symm (x - B.center) i - B.axes.symm (y - B.center) i| ≤ D
  have hh := abs_sub_le (B.axes.symm (x-B.center) i) 0 (B.axes.symm (y-B.center) i)
  rw [sub_zero, zero_sub, abs_neg] at hh
  exact hh.trans (by linarith only [hx i, hy i, hD i])

end DenseForests
