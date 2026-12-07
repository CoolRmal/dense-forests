module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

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

def openCarrier : Set (E d) :=
  {x | ∀ i, |(B.axes.symm (x - B.center)) i| < B.side i / 2}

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


theorem volume_carrier : (volume B.carrier).toReal = B.vol := by
  let f : E d → (Fin d → ℝ) := fun x ↦ (B.axes.symm (x - B.center)).ofLp
  let lo : Fin d → ℝ := fun i ↦ -(B.side i / 2)
  let hi : Fin d → ℝ := fun i ↦ B.side i / 2
  have hle : lo ≤ hi := fun i ↦ by
    dsimp [lo, hi]
    have h := B.pos i
    linarith
  have hf : MeasurePreserving f volume volume :=
    (PiLp.volume_preserving_ofLp (Fin d)).comp
      (B.axes.symm.measurePreserving.comp (measurePreserving_sub_right volume B.center))
  have hs : B.carrier = f ⁻¹' Icc lo hi := by
    ext x
    exact ⟨fun hx ↦ ⟨fun i ↦ (abs_le.mp (hx i)).1, fun i ↦ (abs_le.mp (hx i)).2⟩,
      fun ⟨hx, hy⟩ i ↦ abs_le.mpr ⟨hx i, hy i⟩⟩
  rw [hs, hf.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi_toReal hle, vol]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [lo, hi]
  ring

theorem scale_width [NeZero d] (a : ℝ) (ha : 0 < a) :
    (B.scale a ha).width = a * B.width := by
  apply le_antisymm
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty B.side
    rw [show B.width = B.side i from hi]
    exact (B.scale a ha).width_le i
  · apply le_width
    intro i
    exact mul_le_mul_of_nonneg_left (B.width_le i) ha.le

theorem ncard_inter_scale {t : ℝ} (ht : 0 < t) (F : Set (E d)) :
    (((t • ·) '' F) ∩ (B.scale t ht).carrier).ncard = (F ∩ B.carrier).ncard := by
  have hi : Function.Injective (fun x : E d ↦ t • x) := by
    intro x y h
    simpa [smul_smul, ht.ne'] using congrArg (t⁻¹ • ·) h
  rw [B.carrier_scale t ht, ← Set.image_inter hi, Set.ncard_image_of_injective _ hi]

theorem separated_scale {t r : ℝ} (ht : 0 < t) {F : Set (E d)} (hF : Separated F r) :
    Separated (((t • ·) : E d → E d) '' F) (t * r) := by
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos ht]
  exact mul_le_mul_of_nonneg_left (hF ha hb (fun h ↦ hxy (congrArg (t • ·) h))) ht.le

end Box

/-- A box centered at the midpoint of a segment, with one longitudinal side and
equal cross-sectional sides. -/
theorem exists_segment_box [NeZero d] {x y : E d} {ε : ℝ} (hε : 0 < ε)
    (hxy : ε / (d + 1) ≤ dist x y) :
    ∃ B : Box d, ε / (d + 1) ≤ B.width ∧ B.vol = dist x y * (ε / (d + 1)) ^ (d - 1) ∧
      ∀ z ∈ B.carrier, ∃ w ∈ segment ℝ x y, dist z w ≤ ε := by
  classical
  let i₀ : Fin d := ⟨0, NeZero.pos _⟩
  let a : ℝ := ε / (d + 1)
  let L : ℝ := dist x y
  let mid : E d := x + (1 / 2 : ℝ) • (y - x)
  let e : E d := PiLp.single 2 i₀ 1
  let u : E d := L⁻¹ • (y - x)
  have ha : 0 < a := by dsimp [a]; positivity
  have hL : 0 < L := ha.trans_le hxy
  have hnorme : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hnormxy : ‖y - x‖ = L := by rw [← dist_eq_norm, dist_comm]
  have hnormu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hnormxy, inv_mul_cancel₀ hL.ne']
  obtain ⟨R, hR⟩ : ∃ R : E d ≃ₗᵢ[ℝ] E d, R e = u :=
    ⟨(ℝ ∙ (e - u))ᗮ.reflection, Submodule.reflection_sub (hnorme.trans hnormu.symm)⟩
  let side (i : Fin d) := if i = i₀ then L else a
  let B : Box d := ⟨mid, R, side, fun i ↦ by dsimp [side]; split <;> assumption⟩
  refine ⟨B, B.le_width (fun i ↦ ?_), ?_, ?_⟩
  · change a ≤ side i
    dsimp [side]
    split
    · exact hxy
    · rfl
  · change (∏ i, side i) = L * a ^ (d - 1)
    rw [← Finset.prod_erase_mul _ side (Finset.mem_univ i₀)]
    have hl : side i₀ = L := ite_eq_left rfl
    rw [hl, mul_comm]
    congr 1
    calc
      (∏ j ∈ Finset.univ.erase i₀, side j) = ∏ _j ∈ Finset.univ.erase i₀, a :=
        Finset.prod_congr rfl (fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj))
      _ = a ^ (d - 1) := by simp [Finset.card_erase_of_mem]
  · intro z hz
    let v := R.symm (z - mid)
    let w := mid + R (PiLp.single 2 i₀ (v i₀))
    have hv (i : Fin d) : |v i| ≤ side i / 2 := hz i
    have hA (r : ℝ) : R (PiLp.single 2 i₀ r) = (r / L) • (y - x) := by
      have eq : PiLp.single 2 i₀ r = r • e := by
        ext i
        by_cases hi : i = i₀ <;> simp [e, hi]
      rw [eq, map_smul, hR]
      dsimp only [u]
      rw [smul_smul, div_eq_mul_inv]
    have hw : w = (1 - (1 / 2 + v i₀ / L)) • x + (1 / 2 + v i₀ / L) • y := by
      dsimp only [w]
      rw [hA]
      dsimp only [mid]
      module
    refine ⟨w, ?_, ?_⟩
    · rw [segment_eq_image]
      refine ⟨1 / 2 + v i₀ / L, ?_, hw.symm⟩
      have eq := hv i₀
      rw [show side i₀ = L from ite_eq_left rfl, abs_le] at eq
      have hl : -(1 / 2) ≤ v i₀ / L := (le_div_iff₀ hL).2 (by linarith [eq.1])
      have hu : v i₀ / L ≤ 1 / 2 := (div_le_iff₀ hL).2 (by linarith [eq.2])
      exact ⟨by linarith, by linarith⟩
    · have e1 : z - w = R (v - PiLp.single 2 i₀ (v i₀)) := by
        dsimp only [v, w]
        rw [R.map_sub, R.apply_symm_apply]
        abel
      rw [dist_eq_norm, e1, R.norm_map, ← sq_le_sq₀ (norm_nonneg _) hε.le,
        EuclideanSpace.real_norm_sq_eq]
      have hc (i : Fin d) : ((v - (PiLp.single 2 i₀ (v i₀) : E d)) i) ^ 2 ≤ a ^ 2 := by
        rw [PiLp.sub_apply, PiLp.single_apply]
        by_cases hi : i = i₀
        · simpa [hi] using (sq_nonneg a)
        · have hv' : |v i| ≤ a := (hv i).trans (by simp [side, hi]; linarith)
          simpa [hi] using (sq_le_sq.mpr (hv'.trans (by rw [abs_of_pos ha])) :
            (v i)^2 ≤ a^2)
      calc
        ∑ i, (v - (PiLp.single 2 i₀ (v i₀) : E d)) i ^ 2 ≤ ∑ _i : Fin d, a ^ 2 :=
          Finset.sum_le_sum (fun i _ ↦ hc i)
        _ = d * a ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ ε ^ 2 := by
          have hda : (d : ℝ) * a ≤ ε := by
            dsimp [a]
            calc
              (d : ℝ) * (ε / (d + 1)) ≤ ((d : ℝ) + 1) * (ε / (d + 1)) := by gcongr; linarith
              _ = ε := by field_simp
          have hae : a ≤ ε := (div_le_self hε.le (by linarith [Nat.cast_nonneg (α := ℝ) d] : 1 ≤ (d : ℝ) + 1))
          calc
            (d : ℝ) * a ^ 2 = ((d : ℝ) * a) * a := by ring
            _ ≤ ε * ε := mul_le_mul hda hae ha.le hε.le
            _ = ε ^ 2 := by ring


/-- Counting with any fixed relative error less than one gives logarithmic visibility. -/
theorem logVisibility_of_boxCount [NeZero d] {F : Set (E d)} {C τ : ℝ}
    (hC : 0 < C) (hτ : τ < 1)
    (hF : ∀ B : Box d, C * Real.log (2 + 1 / B.width) ≤ B.vol →
      |((F ∩ B.carrier).ncard : ℝ) - B.vol| ≤ τ * B.vol) : LogVisibility F := by
  let D : ℝ := d + 1
  let k : ℕ := d - 1
  let H : ℝ := Real.log 2
  let K : ℝ := 1 + Real.log (D + 1) / H
  let A : ℝ := D ^ k * (C * K + H⁻¹)
  have hD : 1 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hD0 : 0 < D := by linarith
  have hH : 0 < H := Real.log_pos (by norm_num)
  have hK : 0 < K := by
    dsimp [K]
    have hlog : 0 ≤ Real.log (D + 1) := Real.log_nonneg (by linarith)
    positivity
  have hpD : 1 ≤ D ^ k := one_le_pow₀ hD
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro ε hε hε₁ x y hxy
  have hlog : H ≤ Real.log (2 / ε) :=
    Real.log_le_log (by norm_num) (le_div_iff₀ hε |>.mpr (by linarith))
  have hlog0 : 0 < Real.log (2 / ε) := hH.trans_le hlog
  have hpk : 0 < ε ^ k := pow_pos hε _
  have hz : 1 - (d : ℤ) = -(k : ℤ) := by
    have hd : 0 < d := NeZero.pos _
    dsimp [k]
    omega
  have hmain : A * Real.log (2 / ε) ≤ dist x y * ε ^ k := by
    rw [hz, zpow_neg, zpow_natCast] at hxy
    apply (div_le_iff₀ hpk).mp
    simpa only [div_eq_mul_inv, mul_right_comm] using hxy
  have hstep : 1 ≤ A * Real.log (2 / ε) := by
    have hm : H⁻¹ * H = 1 := inv_mul_cancel₀ hH.ne'
    have h1 : H⁻¹ ≤ C * K + H⁻¹ := by linarith [mul_nonneg hC.le hK.le]
    calc
      1 = H⁻¹ * H := hm.symm
      _ ≤ (C * K + H⁻¹) * Real.log (2 / ε) :=
        mul_le_mul h1 hlog (by positivity) (by positivity)
      _ ≤ A * Real.log (2 / ε) := by
        apply mul_le_mul_of_nonneg_right _ hlog0.le
        dsimp [A]
        exact le_mul_of_one_le_left (by positivity) hpD
  have hxy₁ : 1 ≤ dist x y := by
    calc
      1 ≤ A * Real.log (2 / ε) := hstep
      _ ≤ dist x y * ε ^ k := hmain
      _ ≤ dist x y := mul_le_of_le_one_right dist_nonneg (pow_le_one₀ hε.le hε₁)
  have hwidth : ε / (d + 1) ≤ dist x y :=
    (div_le_self hε.le hD).trans (hε₁.trans hxy₁)
  obtain ⟨B, hBW, hBvol, hBk⟩ := exists_segment_box hε hwidth
  have hBWpos := B.width_pos
  have hlogB : Real.log (2 + 1 / B.width) ≤ K * Real.log (2 / ε) := by
    have he : 2 + 1 / B.width ≤ (D + 1) * (2 / ε) := by
      have hW : 1 / B.width ≤ D / ε := by
        apply (div_le_div_iff₀ hBWpos hε).2
        change ε / D ≤ B.width at hBW
        linarith [(div_le_iff₀ hD0).mp hBW]
      calc
        2 + 1 / B.width ≤ 2 + D / ε := add_le_add_right hW 2
        _ ≤ (D + 1) * (2 / ε) := by
          rw [← mul_div_assoc]
          apply (le_div_iff₀ hε).2
          rw [add_mul, div_mul_cancel₀ _ hε.ne']
          linarith
    have harg : 0 < 2 + 1 / B.width := by positivity
    calc
      Real.log (2 + 1 / B.width) ≤ Real.log ((D + 1) * (2 / ε)) := Real.log_le_log harg he
      _ = Real.log (D + 1) + Real.log (2 / ε) := Real.log_mul (by positivity) (by positivity)
      _ ≤ K * Real.log (2 / ε) := by
        dsimp only [K]
        rw [add_mul, one_mul]
        have hcoeff : 0 ≤ Real.log (D + 1) / H :=
          div_nonneg (Real.log_nonneg (by linarith)) hH.le
        have hm := mul_le_mul_of_nonneg_left hlog hcoeff
        rw [div_mul_cancel₀ _ hH.ne'] at hm
        linarith
  have hBth : C * Real.log (2 + 1 / B.width) ≤ B.vol := by
    have hh : (C * K + H⁻¹) * Real.log (2 / ε) ≤ B.vol := by
      rw [hBvol]
      change (C * K + H⁻¹) * Real.log (2 / ε) ≤ dist x y * (ε / D) ^ k
      rw [div_pow, ← mul_div_assoc]
      apply (le_div_iff₀ (pow_pos hD0 k)).2
      simpa only [A, mul_assoc, mul_left_comm, mul_comm] using hmain
    calc
      _ ≤ C * (K * Real.log (2 / ε)) := mul_le_mul_of_nonneg_left hlogB hC.le
      _ ≤ (C * K + H⁻¹) * Real.log (2 / ε) := by
        rw [← mul_assoc, add_mul]
        exact le_add_of_nonneg_right (by positivity)
      _ ≤ B.vol := hh
  have hcnt := hF B hBth
  have hpos := B.vol_pos
  have hne : (F ∩ B.carrier).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_pos hpos] at hcnt
    exact (not_lt_of_ge hcnt) (mul_lt_of_lt_one_left hpos hτ)
  obtain ⟨z, hzF, hzB⟩ := hne
  exact ⟨z, hzF, hBk z hzB⟩

end DenseForests
