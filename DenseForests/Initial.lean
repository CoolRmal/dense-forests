module

public import DenseForests.Periodic
public import DenseForests.CountSandwich
public import DenseForests.BoxAverage
public import DenseForests.BoxStage
public import DenseForests.FieldPeriod
import Mathlib.Tactic

/-! # Initial short-box tests -/

@[expose] public section

open MeasureTheory Finset
open scoped Topology BigOperators Classical

noncomputable section

namespace DenseForests

open Thinning

variable {d P : ℕ}

/-- Euclidean realization of a lattice site. -/
def latticeE (z : Site d) : E d := WithLp.toLp 2 (lattice z)

/-- Centres of the initial field are the lattice sites that survive thinning. -/
def initialCenters (ω : Residue d P → Bool) (z : {z : Site d // retained ω z}) : E d :=
  latticeE z.val

theorem initialCenters_separated (ω : Residue d P → Bool)
    (z w : {z : Site d // retained ω z}) (h : z ≠ w) :
    5 ≤ dist (initialCenters ω z).ofLp (initialCenters ω w).ofLp :=
  retained_cast_separated z.property w.property (fun hh ↦ h (Subtype.ext hh))

private theorem tentAt_lattice_zero {U : Set (E d)} {x : E d} (hx : x ∈ U)
    {z : Site d} (hz : z ∉ candidates U) : tentAt 1 (latticeE z) x = 0 := by
  by_contra hn
  have hdist : dist x.ofLp (latticeE z).ofLp < 1 :=
    productTent_translate_ne_zero_imp (by norm_num) hn
  apply hz
  refine ⟨x,hx,fun i ↦ ?_⟩
  have h := (dist_pi_lt_iff (by norm_num : 0 < (1 : ℝ))).mp hdist i
  simpa only [Real.dist_eq, latticeE, WithLp.ofLp_toLp, lattice] using h.le

/-- The tent partition of unity integrated over a bounded region.
Only sites at coordinate distance at most one can contribute. -/
theorem sum_average_lattice_tents (B : Box d) [Fintype (candidates B.carrier)] :
    (∑ z : candidates B.carrier, B.average (tentAt 1 (latticeE z))) = 1 := by
  change (∑ z : candidates B.carrier, (∫ x in B.carrier, tentAt 1 (latticeE z) x) /
    B.vol) = 1
  rw [← sum_div, ← integral_finsetSum (μ := volume.restrict B.carrier)
    (f := fun z : candidates B.carrier ↦ tentAt 1 (latticeE z)) Finset.univ
    (fun z _ ↦ (integrable_tentAt (by norm_num) (latticeE z.val)).integrableOn)]
  have he (x : E d) (hx : x ∈ B.carrier) :
      ∑ z : candidates B.carrier, tentAt 1 (latticeE z) x = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional _)
      (fun z : candidates B.carrier ↦ tentAt 1 (latticeE z) x),
      _root_.tsum_subtype (candidates B.carrier) (fun z ↦ tentAt 1 (latticeE z) x)]
    have h (z : Site d) :
        Set.indicator (candidates B.carrier) (fun z ↦ tentAt 1 (latticeE z) x) z =
          tentAt 1 (latticeE z) x := by
      by_cases hz : z ∈ candidates B.carrier
      · exact Set.indicator_of_mem hz _
      · rw [Set.indicator_of_notMem hz, tentAt_lattice_zero hx hz]
    simp_rw [h]
    exact tsum_productTent_lattice x.ofLp
  rw [setIntegral_congr_fun B.isClosed_carrier.measurableSet he, setIntegral_const]
  simp [Measure.real, B.volume_carrier, B.vol_pos.ne']

/-- The initial field is the sum over exactly the candidates retained in the
chosen periodic pattern. -/
theorem average_initialField (ω : Residue d P → Bool) (B : Box d)
    [Fintype (candidates B.carrier)] :
    B.average (euclideanField (initialCenters ω) 1) =
      ∑ z : candidates B.carrier, atSite (B.average (tentAt 1 (latticeE z))) z ω := by
  have he (x : E d) (hx : x ∈ B.carrier) : euclideanField (initialCenters ω) 1 x =
      ∑ z : candidates B.carrier, atSite (tentAt 1 (latticeE z) x) z ω := by
    unfold euclideanField
    let f (z : Site d) := tentAt 1 (latticeE z) x
    change (∑' z : {z : Site d | retained ω z}, f z.val) =
      ∑ z : candidates B.carrier, atSite (f z.val) z ω
    rw [_root_.tsum_subtype, ← tsum_fintype (L := SummationFilter.unconditional _)
      (fun z : candidates B.carrier ↦ atSite (f z.val) z ω),
      _root_.tsum_subtype (candidates B.carrier) (fun z ↦ atSite (f z) z ω)]
    apply tsum_congr
    intro z
    by_cases hz : z ∈ candidates B.carrier
    · rw [Set.indicator_of_mem hz]
      rfl
    · rw [Set.indicator_of_notMem hz]
      by_cases h : retained ω z
      · simp [h, f, tentAt_lattice_zero hx hz]
      · simp [h]
  unfold Box.average
  rw [setIntegral_congr_fun B.isClosed_carrier.measurableSet he]
  have hi (z : candidates B.carrier) :
      IntegrableOn (fun x ↦ atSite (tentAt 1 (latticeE z) x) z ω) B.carrier := by
    by_cases h : retained ω z.val
    · simpa [atSite, h] using (integrable_tentAt (by norm_num) (latticeE z.val)).integrableOn
    · simp [atSite, h]
  rw [integral_finsetSum Finset.univ (fun z _ ↦ hi z), sum_div]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : retained ω z.val <;> simp [atSite, h]

/-- Choose initial periodic marks controlling a finite family of small boxes. -/
theorem choose_initial_boxes (hd : 0 < d) [NeZero P] (hP : 10 ∣ P) (s : Finset (Box d))
    (hsize : ∀ B ∈ s, ∀ x ∈ B.carrier, ∀ y ∈ B.carrier, dist x y + 2 < P)
    (u : Box d → ℝ) (hu : ∀ B ∈ s, 0 ≤ u B)
    (hbudget : ∑ B ∈ s, (10:ℝ)^d *
      (2 * Real.exp (-(u B ^ 2 / ((2*(d:ℝ))^d / ∏ i, max (B.side i) 1)))) < 1) :
    ∃ ω : Residue d P → Bool, ∀ B ∈ s,
      |Real.sqrt (B.average (euclideanField (initialCenters ω) 1)) -
       Real.sqrt ((1/2 : ℝ) ^ (9 ^ d))| ≤ Real.sqrt ((10:ℝ)^d) * u B := by
  let I (B : Box d) := candidates B.carrier
  let (B : Box d) : Fintype (I B) := (finite_candidates B.isCompact_carrier.isBounded).fintype
  let v (B : Box d) (z : I B) := B.average (tentAt 1 (latticeE z))
  let b (B : Box d) := (2 * (d : ℝ))^d / ∏ i, max (B.side i) 1
  have hb (B : Box d) : 0 < b B := by
    refine div_pos (pow_pos (by have h := (Nat.cast_pos.mpr hd : (0 : ℝ) < d); positivity) _) ?_
    exact Finset.prod_pos fun _ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hres (B : Box d) (hB : B ∈ s) :
      Function.Injective (fun z : I B ↦ residue P z.val) :=
    fun z w h ↦ Subtype.ext (residues_inj_on_candidates (hsize B hB) z.property w.property h)
  have hv (B : Box d) (z : I B) : 0 ≤ v B z ∧ v B z ≤ b B :=
    ⟨B.average_nonneg (tentAt_nonneg (by norm_num) _),
      tent_box_average_bound hd (by norm_num) B (latticeE z)⟩
  obtain ⟨ω, hω⟩ := exists_initial_sample hP s (fun B : Box d ↦ (I B : Type))
    (fun _ z ↦ z.val) hres v b u (fun B _ ↦ hb B) hu (fun B _ ↦ hv B) hbudget
  refine ⟨ω, fun B hB ↦ ?_⟩
  have hh := hω B hB
  change |Real.sqrt (∑ z : I B, atSite (v B z) z ω) -
    Real.sqrt (∑ z : I B, (1/2 : ℝ) ^ (9 ^ d) * v B z)| ≤ _ at hh
  have hs : ∑ z : I B, v B z = 1 := sum_average_lattice_tents B
  rw [← average_initialField ω B, ← mul_sum, hs, mul_one] at hh
  exact hh

/-- Initialize the periodic construction with every box test satisfied. -/
theorem exists_initial_stage (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℕ}, 1 ≤ a →
      ∃ ω : Residue d (period d a 0) → Bool, ∀ B : Box d,
        |Real.sqrt (B.average (euclideanField (initialCenters ω) 1)) -
          Real.sqrt ((1/2 : ℝ) ^ (9 ^ d))| ≤ boxStageError C a B 0 := by
  have hp : 0 < d := by omega
  let U := 2 * (10 : ℝ)^d
  have hU : 1 ≤ U := by
    dsimp [U]
    have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (n := d)
    linarith
  let L := boxNetRate d + Real.log (4*U) + 1
  have hL : 0 ≤ L := by
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have := Real.log_nonneg (show 1 ≤ 4*U by linarith)
    have := Real.log_nonneg (show 1 ≤ 10*(d:ℝ) by linarith)
    have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    have := Real.log_nonneg (show (1:ℝ) ≤ 3 by norm_num)
    unfold L boxNetRate
    positivity
  let Q := (10:ℝ)^d * ((2*(d:ℝ))^d * L)
  obtain ⟨C,hC,htransfer⟩ := boxStage_of_net (K := d) (Q := Q) hd
    (by positivity) (by dsimp [Q]; positivity)
  refine ⟨C,hC,?_⟩
  intro a ha
  let P := period d a 0
  let D := (maxSide d a 0 : ℝ)
  let q := (1/2 : ℝ) ^ (9 ^ d)
  let b (B : Box d) := (2 * (d:ℝ))^d / B.effectiveVolume 1
  let u (B : Box d) := Real.sqrt (b B * (L*(a:ℝ)))
  let _ : NeZero P := ⟨(period_pos hp).ne'⟩
  obtain ⟨A,hcard,hsize,hnet⟩ := exists_stage_net (a := a) (m := 0) hp
  have hvol (B : Box d) : 0 < b B := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hp
    exact div_pos (by positivity) (B.effectiveVolume_pos 1)
  have hbudget : ∑ B ∈ A, (10:ℝ)^d *
      (2 * Real.exp (-(u B ^ 2 / b B))) < 1 := by
    have he (B : Box d) : u B ^ 2 / b B = L*(a:ℝ) := by
      dsimp [u]
      rw [Real.sq_sqrt (mul_nonneg (hvol B).le (mul_nonneg hL (Nat.cast_nonneg _))),
        mul_comm, mul_div_cancel_right₀ _ (hvol B).ne']
    simp_rw [he]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hb := box_net_budget (U := U) hp ha hcard hU
    have heq : (10:ℝ)^d * (2 * Real.exp (-(L*(a:ℝ)))) = U * Real.exp (-L*(a:ℝ)) := by
      rw [neg_mul]
      unfold U
      ring
    rw [heq]
    exact (by simpa only [Nat.cast_zero, add_zero, L] using hb :
      (A.card : ℝ) * (U * Real.exp (-L*(a:ℝ))) < 1/4).trans (by norm_num)
  have hdiam (B : Box d) (hB : B ∈ A) (x : E d) (hx : x ∈ B.carrier)
      (y : E d) (hy : y ∈ B.carrier) : dist x y + 2 < P := by
    have hxy := box_diameter_le B (hsize B hB).2 hx hy
    have hs := short_box_period_lt (a := a) (m := 0) hp
    have hs' : (d : ℝ) * (D+2) < P := by
      dsimp only [D,P]
      exact_mod_cast hs
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    linarith
  obtain ⟨ω,hω⟩ := choose_initial_boxes hp (ten_dvd_period d a 0) A hdiam u
    (fun B _ ↦ Real.sqrt_nonneg _) hbudget
  let F := euclideanField (initialCenters ω) 1
  let G : E d → ℝ := fun _ ↦ q
  have hF : LipschitzWith (d : NNReal) F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (F x) (F y) ≤ (d:ℝ) * dist x y
    rw [Real.dist_eq]
    have h := abs_euclideanField_sub_le (c := initialCenters ω)
      (by norm_num : (0:ℝ) < 1)
      (fun i j hij ↦ (by norm_num : (2:ℝ)*1 ≤ 5).trans
        (initialCenters_separated ω i j hij)) x y
    simpa only [inv_one, one_pow, mul_one] using h
  have hG : LipschitzWith 0 G := LipschitzWith.const' q
  have hperF : Box.Periodic P F :=
    siteField_periodic (cellPeriodic_retained ω) (centerPeriodic_lattice P) 1
  have hperG : Box.Periodic P G := fun _ _ ↦ rfl
  have havG (B : Box d) : B.average G = q := by
    unfold Box.average G
    rw [setIntegral_const]
    simp [Measure.real, B.volume_carrier, B.vol_pos.ne', mul_comm]
  have htest (B : Box d) (hB : B ∈ A) :
      |Real.sqrt (B.average F) - Real.sqrt (B.average G)| ≤
        Real.sqrt (Q*((a:ℝ)+0) / B.effectiveVolume (stepSize 0)) := by
    rw [havG, show stepSize 0 = 1 by simp [stepSize], add_zero]
    have hu := hω B hB
    change |Real.sqrt (B.average F) - Real.sqrt q| ≤ Real.sqrt ((10:ℝ)^d) * u B at hu
    refine hu.trans_eq ?_
    unfold u
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    unfold b Q
    ring
  refine ⟨ω, fun B ↦ ?_⟩
  have he := htransfer (a := a) (m := 0) ha A (fun x h ↦ (hsize x h).2) hnet
    hF hG (by simp) (by simp) (euclideanField_nonneg _ zero_le_one)
    (fun _ ↦ by dsimp [G,q]; positivity) hperF hperG (by simpa using htest) B
  rwa [havG] at he

end DenseForests
