module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Oriented rectangular boxes and the segment test for visibility. -/

@[expose] public section

noncomputable section
open scoped BigOperators
open Set MeasureTheory

namespace DenseForests

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure Box (d : ℕ) where
  center : E d
  axes : E d ≃ₗᵢ[ℝ] E d
  side : Fin d → ℝ
  pos : ∀ i, 0 < side i

variable {d : ℕ}

def Separated (F : Set (E d)) (r : ℝ) : Prop :=
  F.Pairwise fun x y ↦ r ≤ dist x y

def Visible (F : Set (E d)) (ε L : ℝ) : Prop :=
  ∀ x y : E d, L ≤ dist x y → ∃ z ∈ F, ∃ w ∈ segment ℝ x y, dist z w ≤ ε

def LogVisibility (F : Set (E d)) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    Visible F ε (A * ε ^ (1 - (d : ℤ)) * Real.log (2 / ε))

namespace Box

variable (B : Box d)

def carrier : Set (E d) :=
  {x | ∀ i, |(B.axes.symm (x - B.center)) i| ≤ B.side i / 2}

def vol : ℝ := ∏ i, B.side i

def width [NeZero d] : ℝ := Finset.univ.inf' Finset.univ_nonempty B.side

def point (v : Fin d → ℝ) : E d :=
  B.center + B.axes (WithLp.toLp 2 (fun i ↦ B.side i * v i))

@[simp] theorem mem_carrier (x : E d) :
    x ∈ B.carrier ↔ ∀ i, |(B.axes.symm (x - B.center)) i| ≤ B.side i / 2 := Iff.rfl

theorem vol_pos : 0 < B.vol := Finset.prod_pos fun i _ ↦ B.pos i

theorem width_le [NeZero d] (i : Fin d) : B.width ≤ B.side i :=
  Finset.inf'_le B.side (Finset.mem_univ i)

theorem le_width [NeZero d] {t : ℝ} (ht : ∀ i, t ≤ B.side i) : t ≤ B.width :=
  Finset.le_inf' _ _ fun i _ ↦ ht i

theorem width_pos [NeZero d] : 0 < B.width := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty B.side
  rw [width, hi]
  exact B.pos i

theorem center_mem : B.center ∈ B.carrier := by
  intro i
  have hp := B.pos i
  simp
  positivity

theorem abs_coord_le_norm (x : E d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

theorem carrier_image_point :
    B.carrier = B.point '' {v | ∀ i, |v i| ≤ 1 / 2} := by
  ext x
  constructor
  · intro hx
    let y := B.axes.symm (x - B.center)
    refine ⟨fun i ↦ y i / B.side i, fun i ↦ ?_, ?_⟩
    · rw [abs_div, abs_of_pos (B.pos i), div_le_iff₀ (B.pos i)]
      exact (hx i).trans (by ring_nf; exact le_rfl)
    · have hk : (WithLp.toLp 2 (fun i ↦ B.side i * (y i / B.side i)) : E d) = y := by
        ext i
        change B.side i * (y i / B.side i) = y i
        field_simp [(B.pos i).ne']
      change B.center + B.axes (WithLp.toLp 2 (fun i ↦ B.side i * (y i / B.side i))) = x
      rw [hk]
      simp [y]
  · rintro ⟨v, hv, rfl⟩ i
    have h : B.axes.symm (B.point v - B.center) = WithLp.toLp 2 (fun j ↦ B.side j * v j) := by
      simp [point]
    rw [h]
    change |B.side i * v i| ≤ B.side i / 2
    rw [abs_mul, abs_of_pos (B.pos i), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa using hv i : |v i| ≤ 2⁻¹) (B.pos i).le

theorem isClosed_carrier : IsClosed B.carrier := by
  have h : B.carrier = ⋂ i : Fin d, {x | |(B.axes.symm (x - B.center)) i| ≤ B.side i / 2} := by
    ext x
    simp
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const

theorem isCompact_carrier : IsCompact B.carrier := by
  rw [B.carrier_image_point]
  have h : {v : Fin d → ℝ | ∀ i, |v i| ≤ 1 / 2} = Icc (fun _ ↦ -(1/2)) (fun _ ↦ 1/2) := by
    ext v
    constructor
    · intro hv
      exact ⟨fun i ↦ (abs_le.mp (hv i)).1, fun i ↦ (abs_le.mp (hv i)).2⟩
    · rintro ⟨hl, hr⟩ i
      exact abs_le.mpr ⟨hl i, hr i⟩
  rw [h]
  exact isCompact_Icc.image (by unfold point; fun_prop)

def resize (t : ℝ) (ht : 0 < t) : Box d where
  center := B.center
  axes := B.axes
  side i := t * B.side i
  pos i := mul_pos ht (B.pos i)

def scale (t : ℝ) (ht : 0 < t) : Box d where
  center := t • B.center
  axes := B.axes
  side i := t * B.side i
  pos i := mul_pos ht (B.pos i)

@[simp] theorem vol_resize (t : ℝ) (ht : 0 < t) :
    (B.resize t ht).vol = t ^ d * B.vol := by
  simp [resize, vol, Finset.prod_mul_distrib]

@[simp] theorem vol_scale (t : ℝ) (ht : 0 < t) :
    (B.scale t ht).vol = t ^ d * B.vol := by
  simp [scale, vol, Finset.prod_mul_distrib]

@[simp] theorem mem_scale (t : ℝ) (ht : 0 < t) (x : E d) :
    t • x ∈ (B.scale t ht).carrier ↔ x ∈ B.carrier := by
  simp only [mem_carrier, scale, ← smul_sub, map_smulₛₗ, RingHom.id_apply, PiLp.smul_apply,
    smul_eq_mul, abs_mul, abs_of_pos ht, mul_div_assoc, mul_le_mul_iff_right₀ ht]

theorem carrier_scale (t : ℝ) (ht : 0 < t) : (B.scale t ht).carrier = (t • ·) '' B.carrier := by
  ext x
  constructor
  · intro hx
    have htx : t • (t⁻¹ • x) = x := smul_inv_smul₀ ht.ne' _
    exact ⟨t⁻¹ • x, (B.mem_scale t ht _).mp (htx.symm ▸ hx), htx⟩
  · rintro ⟨y, hy, rfl⟩
    exact (B.mem_scale t ht _).mpr hy

/-- Changing all side lengths by a fixed factor gives a margin proportional to the shortest side. -/
theorem mem_resize_of_dist_le [NeZero d] {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    {x y : E d} (hx : x ∈ (B.resize s hs).carrier)
    (hy : dist y x ≤ (t - s) * B.width / 2) :
    y ∈ (B.resize t (hs.trans_le hst)).carrier := by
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
  change |B.axes.symm (y - B.center) i| ≤ t * B.side i / 2
  rw [heq, PiLp.add_apply]
  refine (abs_add_le _ _).trans ?_
  nlinarith

end Box
end DenseForests
