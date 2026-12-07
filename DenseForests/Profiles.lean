module

public import DenseForests.Digits
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Tent fields and limiting centres

Uniform separation keeps the tents disjoint. The field is therefore the supremum of its
individual nonnegative tents. Its integrals can still be written as finite sums on bounded sets.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators
noncomputable section

namespace DenseForests

/-- The sum of the tents of scale \(s\) with indexed centres \(c\). -/
def tentField {ι : Type*} {d : ℕ} (c : ι → Fin d → ℝ) (s : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑' i, productTent s (x-c i)

theorem productTent_translate_ne_zero_imp {d : ℕ} {s : ℝ} (hs : 0 < s) {x y : Fin d → ℝ}
    (h : productTent s (x-y) ≠ 0) : dist x y < s := by
  rw [dist_eq_norm]
  exact lt_of_not_ge (fun hx ↦ h (productTent_zero_outside hs hx))

theorem tentField_eq_active {ι : Type*} {d : ℕ} {c : ι → Fin d → ℝ} {s : ℝ}
    (hs : 0 < s) (hsep : ∀ i j, i ≠ j → 2*s ≤ dist (c i) (c j))
    {x : Fin d → ℝ} {i : ι} (hi : productTent s (x-c i) ≠ 0) :
    tentField c s x = productTent s (x-c i) := by
  classical
  unfold tentField
  rw [tsum_eq_sum (s := {i})]
  · simp
  intro j hj
  by_contra hne
  have h₁ := productTent_translate_ne_zero_imp hs hi
  have h₂ := productTent_translate_ne_zero_imp hs hne
  have ht := dist_triangle_left (c j) (c i) x
  simp only [Finset.mem_singleton] at hj
  linarith [hsep j i hj]

theorem tentField_eq_zero {ι : Type*} {d : ℕ} {c : ι → Fin d → ℝ} {s : ℝ} {x : Fin d → ℝ}
    (h : ∀ i, productTent s (x-c i) = 0) : tentField c s x = 0 := by
  simp only [tentField, h, tsum_zero]

theorem tentField_nonneg {ι : Type*} {d : ℕ} (c : ι → Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (x : Fin d → ℝ) : 0 ≤ tentField c s x :=
  tsum_nonneg fun _ ↦ productTent_nonneg hs _

theorem tentField_le {ι : Type*} {d : ℕ} {c : ι → Fin d → ℝ} {s : ℝ}
    (hs : 0 < s) (hsep : ∀ i j, i ≠ j → 2*s ≤ dist (c i) (c j)) (x : Fin d → ℝ) :
    tentField c s x ≤ s⁻¹ ^ d := by
  by_cases he : ∃ i, productTent s (x - c i) ≠ 0
  · obtain ⟨i, hi⟩ := he
    rw [tentField_eq_active hs hsep hi]
    exact productTent_le_inv_pow hs.le _
  · push Not at he
    rw [tentField_eq_zero he]
    positivity

theorem productTent_le_field {ι : Type*} {d : ℕ} {c : ι → Fin d → ℝ} {s : ℝ}
    (hs : 0 < s) (hsep : ∀ i j, i ≠ j → 2*s ≤ dist (c i) (c j)) (x : Fin d → ℝ) (i : ι) :
    productTent s (x-c i) ≤ tentField c s x := by
  by_cases h : productTent s (x-c i) = 0
  · rw [h]; exact tentField_nonneg c hs.le x
  · rw [tentField_eq_active hs hsep h]

theorem abs_tentField_sub_le {ι : Type*} {d : ℕ} {c : ι → Fin d → ℝ} {s : ℝ}
    (hs : 0 < s) (hsep : ∀ i j, i ≠ j → 2*s ≤ dist (c i) (c j)) (x y : Fin d → ℝ) :
    |tentField c s x - tentField c s y| ≤ (d : ℝ) * (s⁻¹)^(d+1) * dist x y := by
  let K := (d : ℝ) * (s⁻¹)^(d+1)
  have hle (u v : Fin d → ℝ) : tentField c s u - tentField c s v ≤ K * dist u v := by
    by_cases he : ∃ i, productTent s (u-c i) ≠ 0
    · obtain ⟨i, hi⟩ := he
      rw [tentField_eq_active hs hsep hi]
      have hp := abs_productTent_sub_le hs (u-c i) (v-c i)
      rw [dist_sub_right] at hp
      linarith [(le_abs_self (_-_)).trans hp, productTent_le_field hs hsep v i]
    · push Not at he
      rw [tentField_eq_zero he]
      exact (sub_nonpos.mpr (tentField_nonneg c hs.le v)).trans (by unfold K; positivity)
  rw [abs_le]
  refine ⟨?_, hle x y⟩
  have h := hle y x
  rw [dist_comm y x] at h
  dsimp [K] at h
  linarith only [h]

theorem lipschitzWith_tentField {ι : Type*} {d : ℕ} {c : ι → Fin d → ℝ} {s : ℝ}
    (hs : 0 < s) (hsep : ∀ i j, i ≠ j → 2*s ≤ dist (c i) (c j)) :
    LipschitzWith ⟨(d : ℝ) * (s⁻¹)^(d+1), by positivity⟩ (tentField c s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  exact abs_tentField_sub_le hs hsep x y

theorem exists_dyadic_center_limit {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    (c : ℕ → ι → X) (hstep : ∀ n i, dist (c n i) (c (n+1) i) ≤ (2:ℝ)⁻¹ ^ (n+1)) :
    ∃ a : ι → X, (∀ i, Tendsto (fun n ↦ c n i) atTop (𝓝 (a i))) ∧
      ∀ n i, dist (c n i) (a i) ≤ (2:ℝ)⁻¹ ^ n := by
  have h (i : ι) (n : ℕ) : dist (c n i) (c (n+1) i) ≤ (1:ℝ) / 2 / 2^n := by
    simpa only [div_eq_mul_inv, one_mul, inv_pow, pow_succ, mul_inv_rev, mul_comm] using hstep n i
  choose a ha using fun i ↦ cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (h i))
  refine ⟨a, ha, fun n i ↦ ?_⟩
  simpa only [inv_pow, one_div] using dist_le_of_le_geometric_two_of_tendsto (h i) (ha i) n

theorem dyadic_centers_dist_origin {ι X : Type*} [PseudoMetricSpace X]
    (c : ℕ → ι → X) (hstep : ∀ n i, dist (c n i) (c (n+1) i) ≤ (2:ℝ)⁻¹ ^ (n+1))
    (n : ℕ) (i : ι) : dist (c n i) (c 0 i) ≤ 1 - (2:ℝ)⁻¹ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := dist_triangle (c (n+1) i) (c n i) (c 0 i)
    rw [dist_comm (c (n+1) i) (c n i)] at ht
    have h := hstep n i
    rw [pow_succ] at h ⊢
    linarith

theorem separated_of_dist_le {ι X : Type*} [PseudoMetricSpace X]
    {c a : ι → X} {r e : ℝ} (hsep : ∀ i j, i ≠ j → r ≤ dist (c i) (c j))
    (hd : ∀ i, dist (c i) (a i) ≤ e) (i j : ι) (hne : i ≠ j) :
    r - 2*e ≤ dist (a i) (a j) := by
  have h := dist_triangle4 (c i) (a i) (a j) (c j)
  rw [dist_comm (a j) (c j)] at h
  linarith [hsep i j hne, hd i, hd j]

theorem injective_of_separated {ι X : Type*} [PseudoMetricSpace X] {c : ι → X} {r : ℝ}
    (hr : 0 < r) (hsep : ∀ i j, i ≠ j → r ≤ dist (c i) (c j)) : Function.Injective c := by
  intro i j h
  by_contra hne
  have hx := hsep i j hne
  rw [h, dist_self] at hx
  linarith

theorem finite_preimage_compact_of_separated {ι X : Type*} [PseudoMetricSpace X] {c : ι → X}
    {r : ℝ} (hr : 0 < r) (hsep : ∀ i j, i ≠ j → r ≤ dist (c i) (c j))
    {K : Set X} (hK : IsCompact K) : (c ⁻¹' K).Finite := by
  classical
  let S := c ⁻¹' K
  obtain ⟨U, _, hUF, hcover⟩ := hK.finite_cover_balls (e := r/2) (by positivity)
  let _ : Fintype U := hUF.fintype
  have he (i : S) : ∃ u : U, c i ∈ Metric.ball u.val (r/2) := by
    simpa only [mem_iUnion, exists_prop, Subtype.exists] using hcover i.property
  choose u hu using he
  have hinj : Function.Injective u := by
    intro i j hij
    by_contra hne
    have hdist := dist_triangle (c i.val) (u i).val (c j.val)
    have h₁ := Metric.mem_ball.mp (hu i)
    have h₂ := Metric.mem_ball.mp (hu j)
    rw [← hij] at h₂
    rw [dist_comm (u i).val (c j.val)] at hdist
    exact (not_lt_of_ge (hsep i.val j.val (fun h ↦ hne (Subtype.ext h)))) (by linarith)
  exact Set.finite_coe_iff.mp (Finite.of_injective u hinj)

end DenseForests
