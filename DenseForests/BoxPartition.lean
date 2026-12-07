module

public import DenseForests.BoxPeriodic
public import Mathlib.Algebra.Order.Floor.Ring

/-! Partition a box into equal cells in its own orthogonal coordinates. -/

@[expose] public section
open MeasureTheory Set Finset
open scoped Classical
noncomputable section

namespace DenseForests.Box

variable {d : ℕ}

def flat (b : Box d) (v : Fin d → ℝ) : E d :=
  b.center + b.axes (WithLp.toLp 2 v)

private theorem flat_preserving (b : Box d) : MeasurePreserving b.flat :=
  (measurePreserving_add_left volume b.center).comp
    (b.axes.measurePreserving.comp (PiLp.volume_preserving_toLp _))

private theorem flat_integral (b B : Box d) {f : E d → ℝ} (hf : Measurable f) :
    (∫ x in B.carrier, f x) = ∫ v in b.flat ⁻¹' B.carrier, f (b.flat v) := by
  have hp := flat_preserving b
  rw [← integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable,
    ← Measure.restrict_map hp.measurable B.isCompact_carrier.measurableSet, hp.map_eq]

variable (b : Box d) (N : Fin d → ℕ)

def gridSide (i : Fin d) : ℝ := b.side i / N i

def lower (k : (i : Fin d) → Fin (N i)) (i : Fin d) : ℝ :=
  -(b.side i / 2) + (k i : ℕ) * b.gridSide N i

private def upper (k : (i : Fin d) → Fin (N i)) (i : Fin d) : ℝ :=
  b.lower N k i + b.gridSide N i

/-- The subbox indexed by k in the rectangular grid. -/
def cell (hN : ∀ i, 0 < N i) (k : (i : Fin d) → Fin (N i)) : Box d where
  center := b.flat (fun i ↦ b.lower N k i + b.gridSide N i / 2)
  axes := b.axes
  side := b.gridSide N
  pos := fun i ↦ div_pos (b.pos i) (Nat.cast_pos.mpr (hN i))

@[simp] theorem cell_side (hN : ∀ i, 0 < N i) (k : (i : Fin d) → Fin (N i)) :
    (b.cell N hN k).side = b.gridSide N := rfl

private theorem flat_self : b.flat ⁻¹' b.carrier =
    Icc (fun i ↦ -(b.side i / 2)) (fun i ↦ b.side i / 2) := by
  ext v
  rw [Set.mem_preimage, mem_carrier]
  simp only [flat, add_sub_cancel_left, LinearIsometryEquiv.symm_apply_apply]
  change (∀ i, |v i| ≤ b.side i / 2) ↔ _
  exact ⟨fun h ↦ ⟨fun i ↦ (abs_le.mp (h i)).1, fun i ↦ (abs_le.mp (h i)).2⟩,
    fun h i ↦ abs_le.mpr ⟨h.1 i, h.2 i⟩⟩

private theorem flat_cell (hN : ∀ i, 0 < N i) (k : (i : Fin d) → Fin (N i)) :
    b.flat ⁻¹' (b.cell N hN k).carrier = Icc (b.lower N k) (b.upper N k) := by
  let c : Fin d → ℝ := fun i ↦ b.lower N k i + b.gridSide N i / 2
  ext v
  rw [Set.mem_preimage, mem_carrier]
  have h :
      (b.cell N hN k).axes.symm (b.flat v - (b.cell N hN k).center) =
        WithLp.toLp 2 v - WithLp.toLp 2 c := by
    change b.axes.symm (b.flat v - b.flat c) = _
    unfold flat
    rw [add_sub_add_left_eq_sub, ← map_sub, LinearIsometryEquiv.symm_apply_apply]
  rw [h]
  constructor
  · intro hv
    constructor <;> intro i
    · have hi := (abs_le.mp (hv i)).1
      change -(b.gridSide N i/2) ≤ v i-c i at hi
      dsimp [c] at hi
      linarith
    · have hi := (abs_le.mp (hv i)).2
      change v i-c i ≤ b.gridSide N i/2 at hi
      dsimp [c] at hi
      exact (show v i ≤ b.upper N k i by unfold upper; linarith)
  · intro hv i
    apply abs_le.mpr
    have hlo := hv.1 i
    have hhi := hv.2 i
    change (-(b.gridSide N i / 2) ≤ v i-c i ∧ v i-c i ≤ b.gridSide N i/2)
    dsimp [c]
    constructor
    · linarith
    · unfold upper at hhi
      linarith

private def cellHalfOpen (k : (i : Fin d) → Fin (N i)) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Ico (b.lower N k i) (b.upper N k i)

private def boxHalfOpen : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Ico (-(b.side i / 2)) (b.side i / 2)

private def rescale (v : Fin d → ℝ) (i : Fin d) : ℝ :=
  (v i + b.side i / 2) / b.gridSide N i

private theorem step_pos (hN : ∀ i, 0 < N i) (i : Fin d) : 0 < b.gridSide N i :=
  div_pos (b.pos i) (Nat.cast_pos.mpr (hN i))

private theorem bounds_iff_floor (hN : ∀ i, 0 < N i)
    (k : (i : Fin d) → Fin (N i)) (v : Fin d → ℝ) (i : Fin d) :
    v i ∈ Ico (b.lower N k i) (b.upper N k i) ↔
      (k i : ℕ) ≤ b.rescale N v i ∧ b.rescale N v i < (k i : ℕ)+1 := by
  have hi := step_pos b N hN i
  unfold rescale
  rw [le_div_iff₀ hi, div_lt_iff₀ hi]
  unfold upper lower
  simp only [Set.mem_Ico]
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

private theorem full_iff_rescale (hN : ∀ i, 0 < N i) (v : Fin d → ℝ) (i : Fin d) :
    v i ∈ Ico (-(b.side i / 2)) (b.side i / 2) ↔
      0 ≤ b.rescale N v i ∧ b.rescale N v i < N i := by
  have hstep := step_pos b N hN i
  have hprod : (N i : ℝ) * b.gridSide N i = b.side i := by
    rw [gridSide, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hN i).ne')]
  unfold rescale
  rw [le_div_iff₀ hstep, div_lt_iff₀ hstep, zero_mul, hprod]
  simp only [Set.mem_Ico]
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

private theorem cells_cover (hN : ∀ i, 0 < N i) :
    ⋃ k, b.cellHalfOpen N k = b.boxHalfOpen := by
  ext v
  simp only [Set.mem_iUnion, cellHalfOpen, boxHalfOpen, Set.mem_pi, Set.mem_univ, true_implies,
    bounds_iff_floor b N hN, full_iff_rescale b N hN]
  constructor
  · rintro ⟨k,hk⟩ i
    have hki : ((k i : ℕ):ℝ)+1 ≤ N i := by exact_mod_cast (k i).isLt
    have hk0 : 0 ≤ ((k i : ℕ):ℝ) := Nat.cast_nonneg _
    exact ⟨hk0.trans (hk i).1,(hk i).2.trans_le hki⟩
  · intro h
    let k (i : Fin d) : Fin (N i) :=
      ⟨⌊b.rescale N v i⌋₊,(Nat.floor_lt (h i).1).mpr (h i).2⟩
    exact ⟨k,fun i ↦ (Nat.floor_eq_iff (h i).1).mp rfl⟩

private theorem cells_disjoint (hN : ∀ i, 0 < N i) :
    Pairwise (Function.onFun Disjoint (b.cellHalfOpen N)) := by
  intro k l hkl
  refine Set.disjoint_left.mpr fun v hk hl ↦ hkl (funext fun i ↦ Fin.ext ?_)
  have hvK := (bounds_iff_floor b N hN k v i).mp (hk i (mem_univ i))
  have hvL := (bounds_iff_floor b N hN l v i).mp (hl i (mem_univ i))
  have hv0 := (Nat.cast_nonneg (α:=ℝ) (k i : ℕ)).trans hvK.1
  exact ((Nat.floor_eq_iff hv0).mpr hvK).symm.trans ((Nat.floor_eq_iff hv0).mpr hvL)

theorem integral_cells {f : E d → ℝ} (hf : Continuous f) (hN : ∀ i, 0 < N i) :
    (∫ x in b.carrier, f x) = ∑ k, ∫ x in (b.cell N hN k).carrier, f x := by
  let F := f ∘ b.flat
  have hF : Continuous F := hf.comp (by unfold flat; fun_prop)
  rw [flat_integral _ _ hf.measurable, flat_self]
  simp_rw [flat_integral b _ hf.measurable, flat_cell]
  change (∫ v in _, F v) = ∑ k, ∫ v in _, F v
  have ha : b.boxHalfOpen =ᵐ[volume]
      Icc (fun i ↦ -(b.side i / 2)) (fun i ↦ b.side i / 2) :=
    Measure.univ_pi_Ico_ae_eq_Icc
  have hb (k : (i : Fin d) → Fin (N i)) : b.cellHalfOpen N k =ᵐ[volume]
      Icc (b.lower N k) (b.upper N k) :=
    Measure.univ_pi_Ico_ae_eq_Icc
  rw [← setIntegral_congr_set ha, ← cells_cover b N hN]
  simp_rw [← setIntegral_congr_set (hb _)]
  refine integral_iUnion_fintype ?_ (cells_disjoint b N hN) ?_
  · intro k
    exact MeasurableSet.pi (Set.countable_univ (α := Fin d)) (fun i _ ↦
      (measurableSet_Ico : MeasurableSet (Ico (b.lower N k i) (b.upper N k i))))
  · intro k
    apply hF.continuousOn.integrableOn_Icc.mono_set
    intro v hv
    exact ⟨fun i ↦ (hv i (mem_univ i)).1, fun i ↦ (hv i (mem_univ i)).2.le⟩

theorem vol_cells (hN : ∀ i, 0 < N i) :
    b.vol = ∑ k, (b.cell N hN k).vol := by
  simpa only [setIntegral_const, Measure.real, volume_carrier, smul_eq_mul, mul_one] using
    integral_cells b N (continuous_const (y:=(1:ℝ))) hN

theorem average_cells {f : E d → ℝ} (hf : Continuous f) (hN : ∀ i, 0 < N i) :
    b.average f = ∑ k, ((b.cell N hN k).vol / b.vol) * (b.cell N hN k).average f := by
  unfold average
  rw [integral_cells b N hf hN, Finset.sum_div]
  apply sum_congr rfl
  intro k _
  field_simp [(b.cell N hN k).vol_pos.ne', b.vol_pos.ne']

/-- Subdivision transfers a uniform square-root bound on short boxes
with one long side to any arbitrarily long box. -/
theorem sqrt_average_bound_long {b : Box d} {D s a : ℝ}
    (hD : 0 < D) (hs : 0 ≤ s) (hbig : ∃ i, D ≤ b.side i)
    {f g : E d → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hnf : ∀ x, 0 ≤ f x) (hng : ∀ x, 0 ≤ g x) (ha : 0 ≤ a)
    (h : ∀ c : Box d, (∀ i, c.side i ≤ D) →
      D/2 * s^(d-1) ≤ c.effectiveVolume s →
      |Real.sqrt (c.average f) - Real.sqrt (c.average g)| ≤ a) :
    |Real.sqrt (b.average f) - Real.sqrt (b.average g)| ≤ a := by
  let N i := ⌈b.side i / D⌉₊
  have hN (i : Fin d) : 0 < N i := Nat.ceil_pos.mpr (div_pos (b.pos i) hD)
  have hstep (i : Fin d) : b.gridSide N i ≤ D := by
    change b.side i / (N i : ℝ) ≤ D
    rw [div_le_iff₀ (Nat.cast_pos.mpr (hN i)), mul_comm D]
    exact (div_le_iff₀ hD).mp (Nat.le_ceil (b.side i / D))
  obtain ⟨i, hi⟩ := hbig
  have hlong : D/2 ≤ b.gridSide N i := by
    have hbi := (one_le_div hD).mpr hi
    have hc : (N i : ℝ) ≤ (b.side i / D) + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (b.pos i).le hD.le)).le
    have hc' : (N i : ℝ) ≤ 2 * (b.side i / D) := by linarith only [hbi,hc]
    change D/2 ≤ b.side i / (N i : ℝ)
    rw [le_div_iff₀ (Nat.cast_pos.mpr (hN i))]
    apply (mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ D/2)).trans_eq
    field_simp
  rw [b.average_cells N hf hN, b.average_cells N hg hN]
  refine sqrt_average_bound (fun k ↦ div_nonneg (b.cell N hN k).vol_pos.le b.vol_pos.le)
    ?_ (fun k ↦ (b.cell N hN k).average_nonneg hnf)
    (fun k ↦ (b.cell N hN k).average_nonneg hng) ha ?_
  · rw [← sum_div, ← b.vol_cells N hN, div_self b.vol_pos.ne']
  · intro k
    apply h _ hstep
    exact (mul_le_mul_of_nonneg_right hlong (pow_nonneg hs _)).trans
      ((b.cell N hN k).effectiveVolume_ge_side s hs i)

end DenseForests.Box
