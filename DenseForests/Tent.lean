module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Tactic

/-! The one-dimensional tent, its product in coordinate space, and dyadic refinement. -/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators
noncomputable section

namespace DenseForests

/-- The triangular probability density of width two. -/
def tent (x : ℝ) : ℝ := max (1 - |x|) 0

theorem tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_right _ _

theorem tent_le_one (x : ℝ) : tent x ≤ 1 :=
  max_le (by linarith [abs_nonneg x]) zero_le_one

theorem tent_eq_zero {x : ℝ} (hx : 1 ≤ |x|) : tent x = 0 := by
  unfold tent
  exact max_eq_right (sub_nonpos.mpr hx)

@[simp] theorem tent_neg (x : ℝ) : tent (-x) = tent x := by simp [tent]

theorem abs_tent_sub_le (x y : ℝ) : |tent x - tent y| ≤ |x-y| := by
  unfold tent
  calc
    _ ≤ |(1 - |x|) - (1 - |y|)| := abs_max_sub_max_le_abs _ _ _
    _ = |(|x| - |y|)| := by rw [show 1 - |x| - (1 - |y|) = -(|x| - |y|) by ring, abs_neg]
    _ ≤ _ := abs_abs_sub_abs_le_abs_sub _ _

theorem continuous_tent : Continuous tent := by
  unfold tent
  exact (continuous_const.sub continuous_abs).max continuous_const

/-- A rescaled tent with respect to Lebesgue measure. Only positive scales are used. -/
def tentScale (s x : ℝ) : ℝ := s⁻¹ * tent (x/s)

theorem tentScale_nonneg {s : ℝ} (hs : 0 ≤ s) (x : ℝ) : 0 ≤ tentScale s x :=
  mul_nonneg (inv_nonneg.mpr hs) (tent_nonneg (x/s))

theorem tentScale_le_inv {s : ℝ} (hs : 0 ≤ s) (x : ℝ) : tentScale s x ≤ s⁻¹ := by
  simpa only [tentScale, mul_one] using
    mul_le_mul_of_nonneg_left (tent_le_one (x/s)) (inv_nonneg.mpr hs)

theorem tentScale_eq_zero {s x : ℝ} (hs : 0 < s) (hx : s ≤ |x|) : tentScale s x = 0 := by
  unfold tentScale
  rw [tent_eq_zero, mul_zero]
  rwa [abs_div, abs_of_pos hs, le_div_iff₀ hs, one_mul]

theorem abs_tentScale_sub_le {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    |tentScale s x - tentScale s y| ≤ s⁻¹ * s⁻¹ * |x - y| := by
  rw [tentScale, tentScale, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hs)]
  calc
    _ ≤ s⁻¹ * |x/s - y/s| :=
      mul_le_mul_of_nonneg_left (abs_tent_sub_le (x/s) (y/s)) (inv_nonneg.mpr hs.le)
    _ = _ := by
      rw [← sub_div, abs_div, abs_of_pos hs, div_eq_mul_inv]
      ring

theorem continuous_tentScale (s : ℝ) : Continuous (tentScale s) := by
  unfold tentScale
  exact continuous_const.mul (continuous_tent.comp (continuous_id.div_const s))

private theorem integral_tent_unit : (∫ x in (-1 : ℝ)..1, tent x) = 1 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (continuous_tent.intervalIntegrable _ _) (continuous_tent.intervalIntegrable _ _)]
  have hm : (∫ x in (-1 : ℝ)..0, tent x) = ∫ x in (-1:ℝ)..0, 1+x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
    rw [tent, abs_of_nonpos hx.2, sub_neg_eq_add, max_eq_left]
    linarith [hx.1]
  have hp : (∫ x in (0 : ℝ)..1, tent x) = ∫ x in (0:ℝ)..1, 1-x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    rw [tent, abs_of_nonneg hx.1, max_eq_left]
    linarith [hx.2]
  rw [hm, hp, intervalIntegral.integral_add, intervalIntegral.integral_sub]
  · norm_num [integral_id, integral_one]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem integral_tentScale {s : ℝ} (hs : 0 < s) : (∫ x : ℝ, tentScale s x) = 1 := by
  have hS : Function.support (tentScale s) ⊆ Set.Ioc (-s) s := by
    intro x hx
    change tentScale s x ≠ 0 at hx
    exact ⟨by by_contra! hb; exact hx (tentScale_eq_zero hs (by rw [abs_of_nonpos (by linarith)]; linarith)),
      by by_contra! hb; exact hx (tentScale_eq_zero hs (by rw [abs_of_pos (lt_trans hs hb)]; exact hb.le))⟩
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hS]
  unfold tentScale
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ hs.ne']
  simp only [smul_eq_mul, neg_div, div_self hs.ne', integral_tent_unit, mul_one, inv_mul_cancel₀ hs.ne']

/-- Shift digits take the values -1, 0 and 1. -/
def digit (i : Fin 3) : ℝ := (i.val : ℝ) - 1

/-- The three probabilities are 1/4, 1/2 and 1/4. -/
def digitWeight (i : Fin 3) : ℝ := if i = 1 then 1/2 else 1/4

theorem digit_abs_le (i : Fin 3) : |digit i| ≤ 1 := by
  fin_cases i <;> norm_num [digit]

theorem digitWeight_nonneg (i : Fin 3) : 0 ≤ digitWeight i := by
  fin_cases i <;> norm_num [digitWeight]

theorem sum_digitWeight : (∑ i : Fin 3, digitWeight i) = 1 := by
  rw [Fin.sum_univ_three]
  norm_num [digitWeight]

private theorem tent_refine_pos {x : ℝ} (hx : 0 ≤ x) :
    tent (x+1)/2 + tent x + tent (x-1)/2 = tent (x/2) := by
  have h0 : tent (x+1) = 0 := tent_eq_zero (by
    rw [abs_of_nonneg (by linarith)]; linarith)
  rw [h0, zero_div, zero_add]
  by_cases h1 : x ≤ 1
  · rw [tent, abs_of_nonneg hx, max_eq_left (by linarith)]
    rw [tent, abs_of_nonpos (by linarith : x-1 ≤ 0), max_eq_left (by linarith)]
    rw [tent, abs_of_nonneg (by positivity), max_eq_left (by linarith)]
    ring
  · have hh : tent x = 0 := tent_eq_zero (by rw [abs_of_nonneg hx]; linarith)
    rw [hh, zero_add]
    by_cases h2 : x ≤ 2
    · rw [tent, abs_of_nonneg (by linarith : 0 ≤ x-1), max_eq_left (by linarith)]
      rw [tent, abs_of_nonneg (by positivity), max_eq_left (by linarith)]
      ring
    · rw [tent_eq_zero (x := x-1) (by rw [abs_of_nonneg (by linarith)]; linarith)]
      rw [tent_eq_zero (x := x/2) (by rw [abs_of_nonneg (by positivity)]; linarith), zero_div]

theorem tent_refine (x : ℝ) :
    tent (x+1)/2 + tent x + tent (x-1)/2 = tent (x/2) := by
  rcases le_total 0 x with hx | hx
  · exact tent_refine_pos hx
  · have h := tent_refine_pos (neg_nonneg.mpr hx)
    rw [show -x + 1 = -(x-1) by ring, show -x-1 = -(x+1) by ring, neg_div,
      tent_neg, tent_neg, tent_neg, tent_neg] at h
    linarith

theorem tentScale_refine {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (∑ a : Fin 3, digitWeight a * tentScale s (x - s * digit a)) =
      tentScale (2*s) x := by
  rw [Fin.sum_univ_three]
  norm_num [digit, digitWeight, tentScale, mul_inv_rev]
  have h0 : (x+s)/s = x/s+1 := by field_simp
  have h1 : (x-s)/s = x/s-1 := by field_simp
  rw [h0, h1, show x / (2 * s) = (x/s)/2 by ring]
  linarith [congrArg (fun y ↦ s⁻¹ * y) (tent_refine (x/s))]

/-- Product of the scaled tents along the coordinate axes. -/
def productTent {d : ℕ} (s : ℝ) (x : Fin d → ℝ) : ℝ := ∏ i, tentScale s (x i)

theorem productTent_refine {d : ℕ} {s : ℝ} (hs : 0 < s) (x : Fin d → ℝ) :
    (∑ a : Fin d → Fin 3, (∏ i, digitWeight (a i)) *
      productTent s (fun i ↦ x i - s * digit (a i))) = productTent (2*s) x := by
  classical
  unfold productTent
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (f := fun i a ↦ digitWeight a * tentScale s (x i - s * digit a))]
  simp_rw [tentScale_refine hs]

theorem sum_productDigitWeight (d : ℕ) :
    (∑ a : Fin d → Fin 3, ∏ i, digitWeight (a i)) = 1 := by
  classical
  rw [← Fintype.prod_sum (f := fun (_ : Fin d) a ↦ digitWeight a)]
  simp [sum_digitWeight]

theorem productTent_nonneg {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (x : Fin d → ℝ) :
    0 ≤ productTent s x :=
  prod_nonneg fun i _ ↦ tentScale_nonneg hs (x i)

theorem productTent_le_inv_pow {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (x : Fin d → ℝ) :
    productTent s x ≤ s⁻¹ ^ d := by
  unfold productTent
  calc
    _ ≤ ∏ _ : Fin d, s⁻¹ :=
      prod_le_prod₀ (fun _ _ ↦ tentScale_nonneg hs _) (fun _ _ ↦ tentScale_le_inv hs _)
    _ = _ := by simp

theorem productTent_eq_zero {d : ℕ} {s : ℝ} (hs : 0 < s) {x : Fin d → ℝ}
    (hf : ∃ i, s ≤ |x i|) : productTent s x = 0 := by
  obtain ⟨i, hi⟩ := hf
  exact prod_eq_zero (mem_univ i) (tentScale_eq_zero hs hi)

theorem continuous_productTent {d : ℕ} (s : ℝ) :
    Continuous (productTent (d := d) s) :=
  continuous_finsetProd _ fun i _ ↦ (continuous_tentScale s).comp (continuous_apply i)

theorem integral_productTent {d : ℕ} {s : ℝ} (hs : 0 < s) :
    (∫ x : Fin d → ℝ, productTent s x) = 1 := by
  unfold productTent
  rw [integral_fintype_prod_volume_eq_pow]
  simp [integral_tentScale hs]

private theorem abs_prod_sub_le_card_mul {ι : Type*} (F : Finset ι) (f g : ι → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (h : ∀ i, |f i - g i| ≤ r) :
    |(∏ i ∈ F, f i) - (∏ i ∈ F, g i)| ≤ F.card * r := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    let Ff := ∏ i ∈ F, f i
    let Fg := ∏ i ∈ F, g i
    have hg₀ : 0 ≤ Fg := prod_nonneg fun i _ ↦ (hg i).1
    have hg₁ : Fg ≤ 1 := by
      calc
        _ ≤ ∏ _ ∈ F, (1 : ℝ) := prod_le_prod₀ (fun _ _ ↦ (hg _).1) (fun _ _ ↦ (hg _).2)
        _ = _ := by simp
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    change |f a * Ff - g a * Fg| ≤ _
    rw [show f a * Ff - g a * Fg = f a * (Ff-Fg) + (f a-g a)*Fg by ring]
    calc
      _ ≤ |f a * (Ff-Fg)| + |(f a-g a)*Fg| := abs_add_le _ _
      _ = f a * |Ff-Fg| + |f a-g a| * Fg := by
        rw [abs_mul, abs_of_nonneg (hf a).1, abs_mul, abs_of_nonneg hg₀]
      _ ≤ 1 * (F.card * r) + r * 1 := by
        exact add_le_add (mul_le_mul (hf a).2 ih (abs_nonneg _) zero_le_one)
          (mul_le_mul (h a) hg₁ hg₀ hr)
      _ = _ := by push_cast; ring

theorem abs_productTent_sub_le {d : ℕ} {s : ℝ} (hs : 0 < s) (x y : Fin d → ℝ) :
    |productTent s x - productTent s y| ≤ (d : ℝ) * (s⁻¹)^(d+1) * dist x y := by
  classical
  unfold productTent tentScale
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  let K := ∏ i : Fin d, tent (x i / s)
  let L := ∏ i : Fin d, tent (y i / s)
  have hxy : |K - L| ≤ (d : ℝ) * (dist x y / s) := by
    simpa only [K, L, card_univ, Fintype.card_fin] using
      abs_prod_sub_le_card_mul univ (fun i ↦ tent (x i / s)) (fun i ↦ tent (y i / s))
        (r := dist x y / s) (by positivity)
        (fun i ↦ ⟨tent_nonneg _, tent_le_one _⟩)
        (fun i ↦ ⟨tent_nonneg _, tent_le_one _⟩)
        (fun i ↦ calc
          _ ≤ |x i / s - y i / s| := abs_tent_sub_le _ _
          _ = dist (x i) (y i) / s := by
            rw [← sub_div, abs_div, abs_of_pos hs, Real.dist_eq]
          _ ≤ _ := div_le_div_of_nonneg_right (dist_le_pi_dist x y i) hs.le)
  calc
    _ ≤ s⁻¹ ^ d * (d * (dist x y / s)) :=
      mul_le_mul_of_nonneg_left hxy (by positivity)
    _ = _ := by rw [pow_succ, div_eq_mul_inv]; ring

theorem productTent_zero_outside {d : ℕ} {s : ℝ} (hs : 0 < s) {x : Fin d → ℝ}
    (hx : s ≤ ‖x‖) : productTent s x = 0 := by
  by_contra hn
  have hc : ∀ i, |x i| < s := fun i ↦
    lt_of_not_ge (fun hi ↦ hn (productTent_eq_zero hs ⟨i, hi⟩))
  have hnorm : ‖x‖ < s := by
    rw [← dist_zero_right]
    apply (dist_pi_lt_iff hs).mpr
    intro i
    simpa only [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs] using hc i
  exact not_lt_of_ge hx hnorm

theorem productTent_hasCompactSupport {d : ℕ} {s : ℝ} (hs : 0 < s) :
    HasCompactSupport (productTent (d := d) s) :=
  HasCompactSupport.intro (isCompact_closedBall 0 s) fun x hx ↦
    (productTent_zero_outside hs (by
      have h : s < ‖x‖ := by
        simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
      exact h.le))

theorem integrable_productTent {d : ℕ} {s : ℝ} (hs : 0 < s) :
    Integrable (productTent (d := d) s) :=
  (continuous_productTent s).integrable_of_hasCompactSupport (productTent_hasCompactSupport hs)

theorem integral_translate_productTent {d : ℕ} {s : ℝ} (hs : 0 < s) (z : Fin d → ℝ) :
    (∫ x : Fin d → ℝ, productTent s (x - z)) = 1 := by
  rw [integral_sub_right_eq_self, integral_productTent hs]

theorem integrable_translate_productTent {d : ℕ} {s : ℝ} (hs : 0 < s) (z : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ ↦ productTent s (x-z)) := by
  apply ((continuous_productTent s).comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (isCompact_closedBall z s) fun x hx ↦
    productTent_zero_outside hs ?_
  change s ≤ ‖x-z‖
  exact (show s < ‖x-z‖ by simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hx).le

/-- Only these neighboring integer translates can contribute at x. -/
def tentNeighbors (x : ℝ) : Finset ℤ := {⌊x⌋, ⌊x⌋ + 1}

theorem tent_eq_zero_of_notMem_neighbors {x : ℝ} {z : ℤ} (hz : z ∉ tentNeighbors x) :
    tent (x-z) = 0 := by
  have hn : z ≠ ⌊x⌋ ∧ z ≠ ⌊x⌋ + 1 := by simpa [tentNeighbors] using hz
  have h0 := Int.floor_le x
  have h1 := Int.lt_floor_add_one x
  apply tent_eq_zero
  rw [le_abs]
  have h : z + 1 ≤ ⌊x⌋ ∨ ⌊x⌋ + 2 ≤ z := by omega
  rcases h with h | h
  · left
    have h' : (z : ℝ) + 1 ≤ (⌊x⌋ : ℤ) := by exact_mod_cast h
    linarith
  · right
    have h' : (⌊x⌋ : ℤ) + (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast h
    linarith

theorem sum_tent_neighbors (x : ℝ) : (∑ z ∈ tentNeighbors x, tent (x-z)) = 1 := by
  have h0 := Int.floor_le x
  have h1 := Int.lt_floor_add_one x
  simp only [tentNeighbors, sum_pair (by omega : ⌊x⌋ ≠ ⌊x⌋ + 1)]
  push_cast
  rw [tent, abs_of_nonneg (by linarith : 0 ≤ x - ↑⌊x⌋), max_eq_left (by linarith)]
  rw [tent, abs_of_nonpos (by linarith : x - (↑⌊x⌋ + 1) ≤ 0), max_eq_left (by linarith)]
  ring

theorem tsum_tent_translate (x : ℝ) : (∑' z : ℤ, tent (x - z)) = 1 := by
  rw [tsum_eq_sum (s := tentNeighbors x) (fun _ hz ↦ tent_eq_zero_of_notMem_neighbors hz)]
  exact sum_tent_neighbors x

/-- The product of the two-coordinate neighbor sets is a finite support bound. -/
def tentLatticeNeighbors {d : ℕ} (x : Fin d → ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ tentNeighbors (x i)

theorem lattice_productTent_zero_of_notMem {d : ℕ} {x : Fin d → ℝ} {z : Fin d → ℤ}
    (hz : z ∉ tentLatticeNeighbors x) : productTent 1 (fun i ↦ x i - z i) = 0 := by
  classical
  simp only [tentLatticeNeighbors, Fintype.mem_piFinset, not_forall] at hz
  obtain ⟨i, hi⟩ := hz
  exact prod_eq_zero (mem_univ i)
    (by simpa [tentScale] using tent_eq_zero_of_notMem_neighbors hi)

theorem sum_productTent_lattice_neighbors {d : ℕ} (x : Fin d → ℝ) :
    (∑ z ∈ tentLatticeNeighbors x, productTent 1 (fun i ↦ x i - z i)) = 1 := by
  classical
  simp only [tentLatticeNeighbors, productTent, tentScale, inv_one, div_one, one_mul]
  rw [← Finset.prod_univ_sum (fun i ↦ tentNeighbors (x i)) (fun i (z : ℤ) ↦ tent (x i - z))]
  simp_rw [sum_tent_neighbors, prod_const_one]

theorem tsum_productTent_lattice {d : ℕ} (x : Fin d → ℝ) :
    (∑' z : Fin d → ℤ, productTent 1 (fun i ↦ x i - z i)) = 1 := by
  rw [tsum_eq_sum (s := tentLatticeNeighbors x) (fun _ hz ↦ lattice_productTent_zero_of_notMem hz)]
  exact sum_productTent_lattice_neighbors x

end DenseForests
