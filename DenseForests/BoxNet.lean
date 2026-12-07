module

public import DenseForests.Box
public import DenseForests.Grid

/-! Discretize box parameters and couple the corresponding affine parametrizations. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace DenseForests.Box

variable {d : ℕ}

/-- The matrix entry with row i and column j in standard coordinates. -/
def entry (b : Box d) (i j : Fin d) : ℝ :=
  b.axes (EuclideanSpace.single j 1) i

private theorem abs_entry_le_one (b : Box d) (i j : Fin d) : |b.entry i j| ≤ 1 := by
  unfold entry
  rw [← Real.norm_eq_abs]
  calc
    ‖b.axes (EuclideanSpace.single j 1) i‖ ≤ ‖b.axes (EuclideanSpace.single j 1)‖ :=
      PiLp.norm_apply_le _ _
    _ = 1 := by simp [EuclideanSpace.single, PiLp.norm_single]

/-- Coordinates of the center, side lengths and the linear isometry. -/
private def param (b : Box d) : (Fin d ⊕ Fin d) ⊕ (Fin d × Fin d) → ℝ
  | .inl (.inl i) => b.center i
  | .inl (.inr i) => b.side i
  | .inr (i, j) => b.entry i j

/-- Box parameters differ by at most the stated tolerance in every scalar coordinate. -/
def ParameterClose (ε : ℝ) (b b' : Box d) : Prop :=
  (∀ i, |b.center i - b'.center i| ≤ ε) ∧
  (∀ i, |b.side i - b'.side i| ≤ ε) ∧
  (∀ i j, |b.entry i j - b'.entry i j| ≤ ε)

/-- Uniform net for boxes with a prescribed upper bound on all sides. The mesh
is one over the eighth power of the period. -/
theorem parameters_net_bounded {P : ℕ} (hP : 1 ≤ P) {D : ℝ} (hD : D ≤ P) :
    ∃ A : Finset (Box d), A.card ≤ (2*P^9+1)^(2*d+d*d) ∧
      (∀ b ∈ A, (∀ i, |b.center i| ≤ P) ∧ (∀ i, b.side i ≤ D)) ∧
      ∀ b : Box d, (∀ i, |b.center i| ≤ P) → (∀ i, b.side i ≤ D) →
        ∃ b' ∈ A, ParameterClose ((P:ℝ)^8)⁻¹ b b' := by
  let S : Set (Box d) := {b | (∀ i, |b.center i| ≤ P) ∧ (∀ i, b.side i ≤ D)}
  have hc : ∀ b ∈ S, ∀ i, |param b i| ≤ P := by
    rintro b hb ((i|i)|⟨i,j⟩)
    · exact hb.1 i
    · exact (abs_of_pos (b.pos i)).le.trans ((hb.2 i).trans hD)
    · exact (abs_entry_le_one b i j).trans (by exact_mod_cast hP)
  obtain ⟨A,hA,hS,hclose⟩ := exists_parameter_net S param (by omega : 0 < P) hc
  have hcount : Fintype.card ((Fin d ⊕ Fin d) ⊕ (Fin d × Fin d)) = 2*d+d*d := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hcount] at hA
  refine ⟨A, hA, hS, ?_⟩
  intro b hb hs
  obtain ⟨b', hb', h⟩ := hclose b ⟨hb,hs⟩
  exact ⟨b',hb',fun i ↦ h (.inl (.inl i)), fun i ↦ h (.inl (.inr i)), fun i j ↦ h (.inr (i,j))⟩

theorem parameters_net {P : ℕ} (hP : 1 ≤ P) :
    ∃ A : Finset (Box d), A.card ≤ (2*P^9+1)^(2*d+d*d) ∧
      (∀ b ∈ A, (∀ i, |b.center i| ≤ P) ∧ (∀ i, b.side i ≤ P)) ∧
      ∀ b : Box d, (∀ i, |b.center i| ≤ P) → (∀ i, b.side i ≤ P) →
        ∃ b' ∈ A, ParameterClose ((P:ℝ)^8)⁻¹ b b' :=
  parameters_net_bounded hP (le_refl (P:ℝ))

private theorem vec_eq_sum (u : E d) :
    u = ∑ j : Fin d, u j • EuclideanSpace.single j 1 := by
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr u).symm

private theorem vec_norm_le {u : E d} {b : ℝ} (hu : ∀ i, |u i| ≤ b) :
    ‖u‖ ≤ (d:ℝ) * b := by
  calc
    ‖u‖ = ‖∑ j : Fin d, u j • EuclideanSpace.single j 1‖ := congrArg norm (vec_eq_sum u)
    _ ≤ ∑ j : Fin d, ‖u j • (EuclideanSpace.single j 1 : E d)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, b := Finset.sum_le_sum fun j _ ↦ by
      simpa [EuclideanSpace.single, PiLp.norm_single, norm_smul, Real.norm_eq_abs] using hu j
    _ = _ := by simp [nsmul_eq_mul]

private theorem axes_eq_sum (b : Box d) (u : E d) :
    b.axes u = ∑ j : Fin d, u j • b.axes (EuclideanSpace.single j 1) := by
  convert congrArg b.axes (vec_eq_sum u) using 1
  rw [map_sum]
  congr 1
  funext j
  exact (map_smul b.axes (u j) (EuclideanSpace.single j 1)).symm

/-- Use the same point of the reference cube for both affine maps. The resulting
coupling makes the estimate independent of the shortest side. -/
theorem point_close {b b' : Box d} {P ε : ℝ} (hP : 1 ≤ P) (hε : 0 ≤ ε)
    (hc : ParameterClose ε b b') (hb' : ∀ i, b'.side i ≤ P)
    {v : Fin d → ℝ} (hv : ∀ i, |v i| ≤ 1/2) :
    dist (b.point v) (b'.point v) ≤ (2*(d:ℝ)^2+1) * P * ε := by
  let u : E d := WithLp.toLp 2 fun i ↦ b.side i * v i
  let u' : E d := WithLp.toLp 2 fun i ↦ b'.side i * v i
  have hu' (j : Fin d) : |u' j| ≤ P := by
    change |b'.side j * v j| ≤ P
    rw [abs_mul, abs_of_pos (b'.pos j)]
    have h := mul_le_mul_of_nonneg_left (show |v j| ≤ 1 by linarith [hv j]) (b'.pos j).le
    simpa using h.trans (by simpa using hb' j)
  have hu_diff : ‖u - u'‖ ≤ (d:ℝ)*ε := by
    apply vec_norm_le
    intro j
    change |b.side j * v j - b'.side j * v j| ≤ ε
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul (hc.2.1 j) (show |v j| ≤ 1 by linarith [hv j]) (abs_nonneg _) hε).trans_eq (mul_one _)
  have hcent : ‖b.center - b'.center‖ ≤ (d:ℝ)*ε := vec_norm_le hc.1
  have haxes : ‖b.axes u' - b'.axes u'‖ ≤ (d:ℝ)^2*P*ε := by
    rw [axes_eq_sum b, axes_eq_sum b', ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j : Fin d, ‖u' j • b.axes (EuclideanSpace.single j 1) -
          u' j • b'.axes (EuclideanSpace.single j 1)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin d, P * ((d:ℝ)*ε) := Finset.sum_le_sum fun j _ ↦ by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hu' j) (vec_norm_le fun i ↦ hc.2.2 i j)
          (norm_nonneg _) (by linarith)
      _ = (d:ℝ)^2*P*ε := by simp [nsmul_eq_mul]; ring
  rw [dist_eq_norm]
  change ‖b.center + b.axes u - (b'.center + b'.axes u')‖ ≤ _
  rw [show b.center + b.axes u - (b'.center + b'.axes u') =
    (b.center - b'.center) + (b.axes (u-u') + (b.axes u' - b'.axes u')) by
      rw [map_sub]
      abel]
  calc
    _ ≤ ‖b.center - b'.center‖ + (‖b.axes (u-u')‖ + ‖b.axes u' - b'.axes u'‖) :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ (d:ℝ)*ε + ((d:ℝ)*ε + (d:ℝ)^2*P*ε) := by
      rw [LinearIsometryEquiv.norm_map]
      exact add_le_add hcent (add_le_add hu_diff haxes)
    _ ≤ (2*(d:ℝ)^2+1)*P*ε := by
      have hPd : (d:ℝ) * ε ≤ (d:ℝ) * P * ε := by
        apply mul_le_mul_of_nonneg_right _ hε
        simpa using mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg d)
      have he := mul_nonneg (mul_nonneg (sq_nonneg ((d:ℝ)-1)) (show 0 ≤ P by linarith)) hε
      nlinarith only [hPd,he]

end DenseForests.Box
