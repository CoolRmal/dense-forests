module

public import DenseForests.BoxAverage
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Move each box to one period cell before applying the finite net. -/

@[expose] public section
open MeasureTheory Set
open scoped Classical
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

/-- A square-root average estimate on one finite net controls every short box
by periodicity and the reference-cube coupling. -/
theorem sqrt_average_net_transfer {P : ℕ} (hP : 1 ≤ P) {D s Q : ℝ}
    (hD : D ≤ P) (hs : ((P:ℝ)^8)⁻¹ ≤ s) (hQ : 0 ≤ Q)
    (A : Finset (Box d)) (hA : ∀ c ∈ A, ∀ i, c.side i ≤ D)
    (hnet : ∀ b : Box d, (∀ i, |b.center i| ≤ P) → (∀ i, b.side i ≤ D) →
      ∃ c ∈ A, ParameterClose ((P:ℝ)^8)⁻¹ b c)
    {f g : E d → ℝ} {Kf Kg : NNReal} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hnf : ∀ x, 0 ≤ f x) (hng : ∀ x, 0 ≤ g x)
    (hperF : Periodic P f) (hperG : Periodic P g)
    (he : ∀ c ∈ A, |Real.sqrt (c.average f) - Real.sqrt (c.average g)| ≤
      Real.sqrt (Q / c.effectiveVolume s))
    {b : Box d} (hb : ∀ i, b.side i ≤ D) :
    |Real.sqrt (b.average f) - Real.sqrt (b.average g)| ≤
      Real.sqrt ((2:ℝ)^d*Q / b.effectiveVolume s) +
      (Real.sqrt (Kf * ((2*(d:ℝ)^2+1)*P*((P:ℝ)^8)⁻¹)) +
        Real.sqrt (Kg * ((2*(d:ℝ)^2+1)*P*((P:ℝ)^8)⁻¹))) := by
  have hP' : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hm : 0 ≤ ((P:ℝ)^8)⁻¹ := by positivity
  obtain ⟨z,hz⟩ := exists_period_translate b (show 0 < (P:ℝ) by linarith)
  let t := b.translate (periodVector P z)
  obtain ⟨c,hc,hcl⟩ := hnet t hz hb
  have hf' := sqrt_average_close hP' hm hcl (fun i ↦ (hA c hc i).trans hD) hf hnf
  have hg' := sqrt_average_close hP' hm hcl (fun i ↦ (hA c hc i).trans hD) hg hng
  have havF : t.average f = b.average f := average_translate hf.continuous.measurable hperF z
  have havG : t.average g = b.average g := average_translate hg.continuous.measurable hperG z
  rw [havF] at hf'
  rw [havG] at hg'
  have hv := effectiveVolume_le_of_close hs hcl
  rw [show t.effectiveVolume s = b.effectiveVolume s from rfl] at hv
  have hdom : Real.sqrt (Q / c.effectiveVolume s) ≤
      Real.sqrt ((2:ℝ)^d*Q / b.effectiveVolume s) := by
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (c.effectiveVolume_pos s) (b.effectiveVolume_pos s)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hv hQ]
  have htri := abs_add_le
    (Real.sqrt (b.average f) - Real.sqrt (c.average f) +
      (Real.sqrt (c.average f) - Real.sqrt (c.average g)))
    (Real.sqrt (c.average g) - Real.sqrt (b.average g))
  have htri' := abs_add_le (Real.sqrt (b.average f) - Real.sqrt (c.average f))
    (Real.sqrt (c.average f) - Real.sqrt (c.average g))
  rw [show Real.sqrt (b.average f) - Real.sqrt (c.average f) +
    (Real.sqrt (c.average f) - Real.sqrt (c.average g)) +
    (Real.sqrt (c.average g) - Real.sqrt (b.average g)) =
    Real.sqrt (b.average f) - Real.sqrt (b.average g) by ring,
    abs_sub_comm (Real.sqrt (c.average g))] at htri
  linarith only [htri,htri',hf',hg',(he c hc).trans hdom]

end DenseForests.Box
