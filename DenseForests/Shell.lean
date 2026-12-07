module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-! Volume bounds for the intersection of a thin spherical shell and a cube. -/

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators

namespace DenseForests

variable {d : ℕ}
local notation "ℰ[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The closed shell between radii \(R\) and \(R+h\). -/
def shell (R h : ℝ) : Set (ℰ[d]) :=
  {x | R ≤ ‖x‖ ∧ ‖x‖ ≤ R + h}

/-- The support cube of a Cartesian tent of scale \(s\). -/
def shellCube (c : ℰ[d]) (s : ℝ) : Set (ℰ[d]) :=
  {x | ∀ i, |x i - c i| ≤ s}

theorem isClosed_shell (R h : ℝ) : IsClosed (shell (d := d) R h) :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

theorem isClosed_shellCube (c : ℰ[d]) (s : ℝ) : IsClosed (shellCube c s) := by
  rw [show shellCube c s = ⋂ i, {x | |x i - c i| ≤ s} by ext x; simp [shellCube]]
  exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const

def shellSign (b : Bool) : ℝ := if b then 1 else -1

theorem abs_shellSign (b : Bool) : |shellSign b| = 1 := by
  cases b <;> norm_num [shellSign]

private theorem sign_sq (b : Bool) : shellSign b ^ 2 = 1 := by
  cases b <;> norm_num [shellSign]

private theorem coord_sq (x : ℰ[d]) : ‖x‖ ^ 2 = ∑ i, (x i) ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x

theorem exists_large_shell_coord {x : ℰ[d]} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    (hx : R ≤ ‖x‖) : ∃ i, R / (d : ℝ) ≤ |x i| := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  by_contra! h
  have hsum : (∑ i : Fin d, (x i)^2) < ∑ _ : Fin d, (R / d)^2 := by
    classical
    have hn : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    refine Finset.sum_lt_sum_of_nonempty hn fun i _ ↦ sq_lt_sq.mpr ?_
    simpa only [abs_of_nonneg (by positivity : 0 ≤ R / (d : ℝ))] using h i
  rw [← coord_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hsq : ‖x‖ ^ 2 ≥ R ^ 2 := (sq_le_sq₀ hR.le (norm_nonneg _)).2 hx
  have hb : (d : ℝ) * (R / (d : ℝ)) ^ 2 ≤ R ^ 2 := by
    have hdpos' : 0 < (d : ℝ)^2 := by positivity
    apply (le_of_mul_le_mul_right ?_ hdpos')
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hd') (sq_nonneg R), sq_nonneg (d : ℝ)]
  linarith

theorem shell_norm_sq_diff_le {x y : ℰ[d]} {R h : ℝ} (hR : 0 < R)
    (hh : 0 ≤ h) (hl : h ≤ R) (hx : x ∈ shell R h) (hy : y ∈ shell R h) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ 3 * R * h := by
  obtain ⟨xl, xu⟩ := hx
  obtain ⟨yl, yu⟩ := hy
  have hx1 := (sq_le_sq₀ hR.le (norm_nonneg x)).2 xl
  have hy1 := (sq_le_sq₀ hR.le (norm_nonneg y)).2 yl
  have hx2 := (sq_le_sq₀ (norm_nonneg x) (by positivity : 0 ≤ R+h)).2 xu
  have hy2 := (sq_le_sq₀ (norm_nonneg y) (by positivity : 0 ≤ R+h)).2 yu
  have hz : h * h ≤ R * h := mul_le_mul_of_nonneg_right hl hh
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private theorem chart_coord_diff_le {R : ℝ} (hR : 0 < R) {h : ℝ} (hh : 0 ≤ h)
    (hl : h ≤ R) {n : ℕ} (i : Fin (n+1)) (b : Bool)
    {x y : ℰ[n+1]} (hx : x ∈ shell R h) (hy : y ∈ shell R h)
    (hxi : R / ((n+1 : ℕ) : ℝ) ≤ shellSign b * x i)
    (hyi : R / ((n+1 : ℕ) : ℝ) ≤ shellSign b * y i)
    (hfiber : ∀ k : Fin n, x (i.succAbove k) = y (i.succAbove k)) :
    |x i - y i| ≤ 2 * ((n+1 : ℕ) : ℝ) * h := by
  have hn : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have hb : R / ((n+1 : ℕ) : ℝ) > 0 := by positivity
  have heq : ‖x‖ ^ 2 - ‖y‖ ^ 2 = x i ^ 2 - y i ^ 2 := by
    rw [coord_sq, coord_sq, Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
    simp_rw [hfiber]
    ring
  have hfactor : |x i - y i| * (shellSign b * x i + shellSign b * y i)
      = |x i ^ 2 - y i ^ 2| := by
    rw [← abs_of_nonneg (show 0 ≤ shellSign b * x i + shellSign b * y i by linarith),
      ← abs_mul]
    rw [show (x i - y i) * (shellSign b * x i + shellSign b * y i)
      = shellSign b * (x i ^ 2 - y i ^ 2) by ring, abs_mul, abs_shellSign, one_mul]
  have hmul : |x i - y i| * (R / ((n+1 : ℕ) : ℝ)) ≤ 2 * R * h := by
    have hz := mul_le_mul_of_nonneg_left
      (show 2 * (R / ((n+1 : ℕ) : ℝ)) ≤ shellSign b * x i + shellSign b * y i by linarith)
      (abs_nonneg (x i - y i))
    rw [hfactor, ← heq] at hz
    nlinarith [hz.trans (shell_norm_sq_diff_le hR hh hl hx hy), mul_nonneg hR.le hh]
  apply (le_of_mul_le_mul_right ?_ hR)
  calc
    |x i - y i| * R = (|x i - y i| * (R / ((n+1 : ℕ) : ℝ))) * ((n+1 : ℕ) : ℝ) := by
      field_simp
    _ ≤ (2 * R * h) * ((n+1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hmul hn.le
    _ = _ := by ring

private def chart (R h : ℝ) (c : ℰ[d]) (s : ℝ) (i : Fin d) (b : Bool) : Set (ℰ[d]) :=
  {x | x ∈ shell R h ∧ x ∈ shellCube c s ∧ R / (d : ℝ) ≤ shellSign b * x i}

private theorem measurableSet_chart (R h : ℝ) (c : ℰ[d]) (s : ℝ) (i : Fin d)
    (b : Bool) : MeasurableSet (chart R h c s i b) := by
  change MeasurableSet (shell R h ∩ (shellCube c s ∩ {x : ℰ[d] | R / (d : ℝ) ≤ shellSign b * x i}))
  exact ((isClosed_shell R h).inter ((isClosed_shellCube c s).inter
    (isClosed_le continuous_const (by fun_prop)))).measurableSet

private def splitCoord (n : ℕ) (i : Fin (n+1)) : ℰ[n+1] ≃ᵐ ℝ × (Fin n → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i)

private theorem volPres_splitCoord (n : ℕ) (i : Fin (n+1)) :
    MeasurePreserving (splitCoord n i) volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).trans
    (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) i)

private theorem insert_coord_same {n : ℕ} (i : Fin (n+1)) (q : ℝ × (Fin n → ℝ)) :
    (splitCoord n i).symm q i = q.1 := by
  rcases q with ⟨a, v⟩
  change (Fin.insertNthEquiv (fun _ ↦ ℝ) i) (a, v) i = a
  simp

private theorem insert_coord_other {n : ℕ} (i : Fin (n+1)) (q : ℝ × (Fin n → ℝ)) (j : Fin n) :
    (splitCoord n i).symm q (i.succAbove j) = q.2 j := by
  rcases q with ⟨a, v⟩
  change (Fin.insertNthEquiv (fun _ ↦ ℝ) i) (a, v) (i.succAbove j) = v j
  simp

private theorem volume_chart {n : ℕ} {R h s : ℝ} (hR : 0 < R) (hh : 0 ≤ h)
    (hl : h ≤ R) (c : ℰ[n+1]) (i : Fin (n+1)) (b : Bool) :
    volume (chart R h c s i b) ≤ ENNReal.ofReal (4 * ((n+1 : ℕ) : ℝ) * h) *
      ENNReal.ofReal (2*s) ^ n := by
  let e := splitCoord n i
  let A : Set (ℝ × (Fin n → ℝ)) := e.symm ⁻¹' chart R h c s i b
  let Q : Set (Fin n → ℝ) := Set.univ.pi fun j ↦ Icc (c (i.succAbove j) - s) (c (i.succAbove j) + s)
  let L := 2 * ((n+1 : ℕ) : ℝ) * h
  have hp := (volPres_splitCoord n i).symm
  have ha : MeasurableSet A := e.symm.measurable (measurableSet_chart R h c s i b)
  have hmeasure : volume (chart R h c s i b) = volume A :=
    (hp.measure_preimage (measurableSet_chart R h c s i b).nullMeasurableSet).symm
  have hQ : MeasurableSet Q := MeasurableSet.pi (to_countable _) fun _ _ ↦ measurableSet_Icc
  rw [hmeasure]
  change ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) A ≤ _
  rw [Measure.prod_apply_symm ha]
  have hfiber (v : Fin n → ℝ) :
      volume ((fun t : ℝ ↦ (t, v)) ⁻¹' A) ≤ Q.indicator (fun _ ↦ ENNReal.ofReal (2*L)) v := by
    let Y := (fun t : ℝ ↦ (t, v)) ⁻¹' A
    change volume Y ≤ _
    by_cases hv : v ∈ Q
    · rw [Set.indicator_of_mem hv]
      by_cases hy : Y.Nonempty
      · obtain ⟨a, ha⟩ := hy
        have hsub : Y ⊆ Icc (a-L) (a+L) := by
          intro t ht
          have hxt : e.symm (t,v) ∈ chart R h c s i b := ht
          have hxa : e.symm (a,v) ∈ chart R h c s i b := ha
          obtain ⟨ht1, _, ht2⟩ := hxt
          obtain ⟨ha1, _, ha2⟩ := hxa
          have hk := chart_coord_diff_le hR hh hl i b ht1 ha1 ht2 ha2
            (fun j ↦ by change (splitCoord n i).symm (t,v) (i.succAbove j) =
              (splitCoord n i).symm (a,v) (i.succAbove j)
                        rw [insert_coord_other, insert_coord_other])
          change |(splitCoord n i).symm (t,v) i - (splitCoord n i).symm (a,v) i| ≤ L at hk
          rw [insert_coord_same, insert_coord_same] at hk
          have hb := abs_le.mp hk
          exact ⟨by linarith, by linarith⟩
        exact (measure_mono hsub).trans
          (by rw [Real.volume_Icc, show (a+L) - (a-L) = 2*L by ring])
      · rw [Set.not_nonempty_iff_eq_empty.mp hy, measure_empty]
        exact zero_le
    · rw [Set.indicator_of_notMem hv]
      suffices Y = ∅ by rw [this, measure_empty]
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hsC : e.symm (t,v) ∈ shellCube c s := (show e.symm (t,v) ∈ chart R h c s i b from ht).2.1
      apply hv
      intro j _
      have h := abs_le.mp (hsC (i.succAbove j))
      change -s ≤ (splitCoord n i).symm (t,v) (i.succAbove j) - c (i.succAbove j) ∧
        (splitCoord n i).symm (t,v) (i.succAbove j) - c (i.succAbove j) ≤ s at h
      rw [insert_coord_other] at h
      exact ⟨by linarith, by linarith⟩
  refine (lintegral_mono hfiber).trans ?_
  have hvolQ : volume Q = ENNReal.ofReal (2*s) ^ n := by
    rw [show Q = Set.univ.pi fun j ↦ Icc (c (i.succAbove j) - s) (c (i.succAbove j) + s) from rfl,
      volume_pi_pi]
    have hsize (j : Fin n) :
        (volume : Measure ℝ) (Icc (c (i.succAbove j) - s) (c (i.succAbove j) + s)) =
          ENNReal.ofReal (2*s) := by rw [Real.volume_Icc]; congr 1; ring
    simp_rw [hsize]
    simp
  rw [lintegral_indicator_const hQ, hvolQ, show 2*L = 4 * ((n+1 : ℕ) : ℝ) * h by unfold L; ring]

/-- Thin shells occupy at most a fixed multiple of \(s^{d-1}h\) inside the
support cube of a tent. The ambient dimension contributes only to the constant. -/
theorem volume_shell_inter_shellCube {R h s : ℝ} (hR : 0 < R) (hh : 0 ≤ h)
    (hl : h ≤ R) {n : ℕ} (c : ℰ[n+1]) :
    volume (shell R h ∩ shellCube c s) ≤
      ENNReal.ofReal (8 * ((n+1 : ℕ) : ℝ)^2 * h) * ENNReal.ofReal (2*s) ^ n := by
  let A (k : Fin (n+1) × Bool) := chart R h c s k.1 k.2
  have hsub : shell R h ∩ shellCube c s ⊆ ⋃ k, A k := by
    intro x hx
    obtain ⟨i, hi⟩ := exists_large_shell_coord (Nat.succ_pos n) hR hx.1.1
    by_cases hs : 0 ≤ x i
    · refine mem_iUnion.mpr ⟨(i,true), hx.1, hx.2, ?_⟩
      rw [abs_of_nonneg hs] at hi
      simpa only [shellSign, Bool.true_eq, ite_true, one_mul] using hi
    · refine mem_iUnion.mpr ⟨(i,false), hx.1, hx.2, ?_⟩
      simpa [shellSign, abs_of_neg (lt_of_not_ge hs)] using hi
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _k : Fin (n+1) × Bool, ENNReal.ofReal (4 * ((n+1 : ℕ) : ℝ) * h) *
        ENNReal.ofReal (2*s) ^ n := Finset.sum_le_sum fun k _ ↦ volume_chart hR hh hl c k.1 k.2
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      push_cast
      ring_nf

end DenseForests
