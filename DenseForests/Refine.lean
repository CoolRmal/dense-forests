module

public import DenseForests.FieldPeriod
public import DenseForests.PeriodicRegions
public import DenseForests.BoxStage

/-! One successful refinement of a periodic configuration. -/

@[expose] public section

noncomputable section
open Set Finset MeasureTheory Real

namespace DenseForests
open Thinning

private def boxFactor (d : ℕ) : ℝ := (2 * (d : ℝ)) ^ d

private def rate (d : ℕ) : ℝ := boxNetRate d + log 8 + 1

private theorem rate_pos {d : ℕ} (hd : 0 < d) : 0 < rate d := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold rate boxNetRate
  positivity [Real.log_nonneg (by linarith : 1 ≤ (10:ℝ)*d)]

private theorem inv_stepSize_eq_pow (m : ℕ) : (stepSize m)⁻¹ = (2:ℝ)^m := by
  rw [show stepSize m = ((2 : ℝ)^m)⁻¹ from inv_pow (2 : ℝ) m, inv_inv]

private theorem le_lipschitz_previous (d m : ℕ) :
    (d:ℝ) * (stepSize m)⁻¹ ^ (d+1) ≤ (d:ℝ) * (2:ℝ)^((d+1)*(m+1)) := by
  rw [inv_stepSize_eq_pow, ← pow_mul, mul_comm m]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_succ _))) (by positivity)

set_option maxHeartbeats 1600000 in
theorem exists_box_refinement (d : ℕ) (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a m : ℕ), 1 ≤ a →
      ∀ (S : Set (Site d)) (c : Site d → Fin d → ℝ),
      CellPeriodic (period d a m) S → CenterPeriodic (period d a m) c →
      (∀ i j : S, i ≠ j → 5 ≤ dist (lattice i.val) (lattice j.val)) →
      (∀ z, dist (c z) (lattice z) ≤ 1-stepSize m) →
      ∀ (T : Type) [Fintype T] (U : T → Set (E d)) (V b u : T → ℝ),
      (∀ t, MeasurableSet (U t)) → (∀ t, Bornology.IsBounded (U t)) →
      (∀ t, ∀ x ∈ U t, ∀ y ∈ U t, dist x y + 2 < period d a (m+1)) →
      (∀ t, 0 < b t) → (∀ t, 0 ≤ u t) → (∀ t, 0 < V t) →
      (∀ t z, regionAverage (U t) (V t) (tentAt (stepSize (m+1)) z) ≤ b t) →
      (∑ t, 2 * exp (-(u t ^ 2 / b t))) ≤ 1/2 →
      ∃ c' : Site d → Fin d → ℝ,
        CellPeriodic (period d a (m+1)) S ∧ CenterPeriodic (period d a (m+1)) c' ∧
        (∀ z, dist (c z) (c' z) ≤ stepSize (m+1)) ∧
        (∀ z, dist (c' z) (lattice z) ≤ 1-stepSize (m+1)) ∧
        (∀ B : Box d,
          |√(B.average (siteField S c' (stepSize (m+1)))) -
            √(B.average (siteField S c (stepSize m)))| ≤ boxStageError K a B (m+1)) ∧
        (∀ t,
          |√(regionAverage (U t) (V t) (siteField S c' (stepSize (m+1)))) -
            √(regionAverage (U t) (V t) (siteField S c (stepSize m)))| ≤ u t) := by
  classical
  have hd0 : 0 < d := by omega
  have hQ : 0 < boxFactor d * rate d := by
    have hdR : (0:ℝ) < d := by exact_mod_cast hd0
    unfold boxFactor
    exact mul_pos (by positivity) (rate_pos hd0)
  obtain ⟨K,hK,hbox⟩ := boxStage_of_net hd (K := (d:ℝ)) (Q := boxFactor d * rate d)
    (Nat.cast_nonneg d) hQ.le
  refine ⟨K,hK,?_⟩
  intro a m ha S c hp hcp hsep hc T _ U V b u hm hbounded hdiam hb hu hV hcap hbudget
  let P := period d a (m+1)
  let s := stepSize (m+1)
  have hs : 0 < s := stepSize_pos _
  have hs' : 2*s = stepSize m := by dsimp [s]; rw [stepSize_succ]; ring
  let _ : NeZero P := ⟨(period_pos hd0).ne'⟩
  obtain ⟨A, hA, hAs, hnet⟩ := exists_stage_net (a := a) (m := m+1) hd0
  let I := (↑A : Type)
  let UW : I → Set (E d) := fun B ↦ B.val.carrier
  let WV : I → ℝ := fun B ↦ B.val.vol
  let WB : I → ℝ := fun B ↦ boxFactor d / B.val.effectiveVolume s
  let WU : I → ℝ := fun B ↦ √(boxFactor d * rate d * ((a:ℝ)+(m+1:ℕ)) /
    B.val.effectiveVolume s)
  let Z : (I ⊕ T) → Set (E d) := Sum.elim UW U
  let ZV : (I ⊕ T) → ℝ := Sum.elim WV V
  let ZB : (I ⊕ T) → ℝ := Sum.elim WB b
  let ZU : (I ⊕ T) → ℝ := Sum.elim WU u
  have hD (B : I) : ∀ x ∈ UW B, ∀ y ∈ UW B, dist x y + 2 < P := by
    intro x hx y hy
    have h1 := box_diameter_le B.val (hAs _ B.property).2 hx hy
    have h2 : (d:ℝ) * ((maxSide d a (m+1):ℝ)+2) < (P:ℝ) := by
      exact_mod_cast short_box_period_lt (a:=a) (m:=m+1) hd0
    have h3 : (1:ℝ) ≤ d := by exact_mod_cast hd0
    linarith
  have hW (B : I) : 0 < B.val.effectiveVolume s :=
    Finset.prod_pos fun i _ ↦ (B.val.pos i).trans_le (le_max_left _ _)
  have hquot (B : I) : WU B ^ 2 / WB B = rate d * ((a:ℝ)+(m+1:ℕ)) := by
    unfold WU WB
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg hQ.le (by positivity)) (hW B).le)]
    have hb0 : boxFactor d ≠ 0 := by
      unfold boxFactor
      have hdp : (0:ℝ) < d := by exact_mod_cast hd0
      positivity
    field_simp [(hW B).ne', hb0]
  have hexp : ∑ i : I, 2 * exp (-(WU i ^ 2 / WB i)) < 1/4 := by
    simp_rw [hquot]
    simpa only [Finset.sum_const, Finset.card_univ, I, Fintype.card_coe, nsmul_eq_mul, rate,
      show (4:ℝ)*2 = 8 by norm_num, neg_mul] using
      (box_net_budget hd0 ha hA (U := 2) (by norm_num))
  have hZbudget : (∑ i, 2 * exp (-(ZU i ^ 2 / ZB i))) < 1 := by
    rw [Fintype.sum_sum_type]
    change (∑ i : I, 2 * exp (-(WU i ^ 2 / WB i))) +
      (∑ i : T, 2 * exp (-(u i ^ 2 / b i))) < 1
    linarith
  have hzbd (i : I ⊕ T) (z : E d) :
      regionAverage (Z i) (ZV i) (tentAt s z) ≤ ZB i := by
    rcases i with B | t
    · exact tent_box_average_bound hd0 hs B.val z
    · exact hcap t z
  obtain ⟨w, hw⟩ := exists_region_refinement S c hs
    (fun z ↦ by rw [hs']; exact hc z) Z ZV ZB ZU
    (fun i ↦ i.rec (fun B ↦ B.val.isClosed_carrier.measurableSet) hm)
    (fun i ↦ i.rec (fun B ↦ B.val.isCompact_carrier.isBounded) hbounded)
    (fun i ↦ i.rec hD hdiam)
    (fun i ↦ i.rec (fun B ↦ div_pos (by
      unfold boxFactor
      have : (0:ℝ) < d := by exact_mod_cast hd0
      positivity) (hW B)) hb)
    (fun i ↦ i.rec (fun B ↦ Real.sqrt_nonneg _) hu)
    (fun i ↦ i.rec (fun B ↦ B.val.vol_pos) hV)
    hzbd hZbudget
  let c' := displace c s w
  obtain ⟨k, hk⟩ := period_dvd_succ d a m
  have hp' : CellPeriodic P S := by
    change CellPeriodic (period d a (m+1)) S
    rw [hk]
    exact cellPeriodic_mul hp k
  have hcp' : CenterPeriodic P c := by
    change CenterPeriodic (period d a (m+1)) c
    rw [hk]
    exact centerPeriodic_mul hcp k
  have hstep (z : Site d) : dist (c z) (c' z) ≤ s := displace_dist (c := c) hs w z
  have hstay (z : Site d) : dist (c' z) (lattice z) ≤ 1-s := by
    rw [← hs'] at hc
    have hh := dist_triangle (c' z) (c z) (lattice z)
    rw [dist_comm (c' z) (c z)] at hh
    linarith [hstep z, hc z]
  have hc'p : CenterPeriodic P c' := displace_periodic hcp' s w
  have hall (B : Box d) : |√(B.average (siteField S c' s)) -
      √(B.average (siteField S c (stepSize m)))| ≤ boxStageError K a B (m+1) := by
    have hf := lipschitz_siteField hs hsep hstay
    have hg := lipschitz_siteField (stepSize_pos m) hsep hc
    have hnf := euclideanField_nonneg (fun i : S ↦ coords c' i.val) hs.le
    have hng := euclideanField_nonneg (fun i : S ↦ coords c i.val) (stepSize_pos m).le
    have hLip : (d:ℝ) * s⁻¹ ^ (d+1) ≤ (d:ℝ) * (2:ℝ)^((d+1)*(m+1)) := by
      unfold s
      rw [inv_stepSize_eq_pow, ← pow_mul, mul_comm (m+1)]
    apply hbox ha A (fun b hb ↦ (hAs b hb).2) hnet hf hg hLip
      (le_lipschitz_previous d m) hnf hng (siteField_periodic hp' hc'p s)
      (siteField_periodic hp' hcp' (stepSize m)) _ B
    intro b hb
    have hh := hw (Sum.inl (⟨b,hb⟩ : I))
    rw [hs'] at hh
    exact hh
  refine ⟨c',hp',hc'p,hstep,hstay,hall,fun t ↦ ?_⟩
  have hh := hw (Sum.inr t)
  rw [hs'] at hh
  exact hh

end DenseForests
