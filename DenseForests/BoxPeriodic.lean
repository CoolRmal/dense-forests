module

public import DenseForests.BoxAverage
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Move each box to one period cell before applying the finite net. -/

@[expose] public section
open MeasureTheory Set
noncomputable section

namespace DenseForests.Box

variable {d : ℕ}

def translate (b : Box d) (t : E d) : Box d :=
  { b with center := b.center + t }

@[simp] theorem translate_side (b : Box d) (t : E d) :
    (b.translate t).side = b.side := rfl

@[simp] theorem translate_effectiveVolume (b : Box d) (t : E d) (s : ℝ) :
    (b.translate t).effectiveVolume s = b.effectiveVolume s := rfl

theorem translate_point (b : Box d) (t : E d) (v : Fin d → ℝ) :
    (b.translate t).point v = b.point v + t := by
  change (b.center+t) + b.axes (WithLp.toLp 2 fun i ↦ b.side i * v i) =
    (b.center + b.axes (WithLp.toLp 2 fun i ↦ b.side i * v i)) + t
  abel

/-- The integer lattice translated by all coordinate periods. -/
def periodVector (P : ℝ) (z : Fin d → ℤ) : E d := WithLp.toLp 2 fun i ↦ (z i : ℝ) * P

def Periodic (P : ℝ) (f : E d → ℝ) : Prop :=
  ∀ z : Fin d → ℤ, ∀ x, f (x + periodVector P z) = f x

theorem average_translate {b : Box d} {P : ℝ} {f : E d → ℝ} (hf : Measurable f)
    (hper : Periodic P f) (z : Fin d → ℤ) :
    (b.translate (periodVector P z)).average f = b.average f := by
  rw [average_eq_cube _ hf, average_eq_cube _ hf]
  simp_rw [translate_point, hper z]

theorem exists_period_translate (b : Box d) {P : ℝ} (hP : 0 < P) :
    ∃ z : Fin d → ℤ, ∀ i, |((b.translate (periodVector P z)).center) i| ≤ P := by
  refine ⟨fun i ↦ -⌊b.center i / P⌋, fun i ↦ ?_⟩
  change |b.center i + ((-⌊b.center i / P⌋ : ℤ) : ℝ) * P| ≤ P
  simp only [Int.cast_neg, neg_mul]
  have hl := (le_div_iff₀ hP).mp (Int.floor_le (b.center i / P))
  have hr := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (b.center i / P))
  rw [abs_of_nonneg (by linarith)]
  linarith only [hr, show ((⌊b.center i / P⌋ : ℤ) + 1 : ℝ) * P =
    (⌊b.center i / P⌋ : ℝ) * P + P by push_cast; ring]

theorem sqrt_average_close {b b' : Box d} {P ε : ℝ} (hP : 1 ≤ P) (hε : 0 ≤ ε)
    (hc : ParameterClose ε b b') (hb' : ∀ i, b'.side i ≤ P)
    {f : E d → ℝ} {K : NNReal} (hf : LipschitzWith K f) (hn : ∀ x, 0 ≤ f x) :
    |Real.sqrt (b.average f) - Real.sqrt (b'.average f)| ≤
      Real.sqrt (K * ((2*(d:ℝ)^2+1)*P*ε)) :=
  sqrt_sub_bound (b.average_nonneg hn) (b'.average_nonneg hn) (average_close hP hε hc hb' hf)

end DenseForests.Box
