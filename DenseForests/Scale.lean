module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Filter Finset
open scoped Topology

namespace DenseForests

/-- The spatial resolution after stage m. The base resolution is one. -/
def stepSize (m : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ m

theorem stepSize_pos (m : ℕ) : 0 < stepSize m := by
  unfold stepSize
  positivity

theorem stepSize_succ (m : ℕ) : stepSize (m + 1) = stepSize m / 2 := by
  simp [stepSize, pow_succ, div_eq_mul_inv]

theorem stepSize_mul (m n : ℕ) : stepSize (m + n) = stepSize m * stepSize n := by
  simp [stepSize, pow_add]

theorem stepSize_le_one (m : ℕ) : stepSize m ≤ 1 := by
  unfold stepSize
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem stepSize_tendsto : Tendsto stepSize atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem geometric_sqrt_bound (N : ℕ) :
    (∑ m ∈ range N, Real.sqrt (stepSize m)) ≤ 4 := by
  let t := Real.sqrt ((2 : ℝ)⁻¹)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht : t ≤ 3/4 := (Real.sqrt_le_iff).mpr (by norm_num)
  have hseries : (∑ m ∈ range N, (3/4 : ℝ) ^ m) ≤ 4 := by
    have hh := geom_sum_mul_neg (3/4 : ℝ) N
    have hp : 0 ≤ (3/4 : ℝ) ^ N := by positivity
    nlinarith
  apply le_trans _ hseries
  apply sum_le_sum
  intro m _
  have he (m : ℕ) : Real.sqrt (stepSize m) = t ^ m := by
    induction m with
    | zero => simp [stepSize]
    | succ m ih => rw [stepSize_mul, Real.sqrt_mul (stepSize_pos m).le, ih, pow_succ]; simp [stepSize, t]
  rw [he]
  exact pow_le_pow_left₀ ht0 ht _

theorem fine_error_sum {a V w L : ℝ} (_ha : 0 ≤ a) (hV : 0 < V) (_hw : 0 < w)
    (hL : 0 < L) {N : ℕ} (hres : w ≤ L * stepSize N) :
    (∑ m ∈ range (N+1), Real.sqrt ((a + m) / V) * min 1 (Real.sqrt (w / stepSize m))) ≤
      4 * Real.sqrt L * Real.sqrt ((a + N) / V) := by
  calc
    _ ≤ ∑ m ∈ range (N+1),
        (Real.sqrt L * Real.sqrt ((a + N) / V)) * Real.sqrt (stepSize (N-m)) := by
      apply sum_le_sum
      intro m hm
      have hm' : m ≤ N := by simpa [Nat.lt_succ_iff] using mem_range.mp hm
      have heq : stepSize N = stepSize m * stepSize (N-m) := by
        nth_rw 1 [← Nat.add_sub_of_le hm']
        exact stepSize_mul _ _
      have hratio : w / stepSize m ≤ L * stepSize (N-m) := by
        apply (div_le_iff₀ (stepSize_pos m)).mpr
        rw [heq] at hres
        convert hres using 1; ring
      have hbound : min 1 (Real.sqrt (w / stepSize m)) ≤
          Real.sqrt L * Real.sqrt (stepSize (N-m)) :=
        (min_le_right _ _).trans (by simpa only [Real.sqrt_mul hL.le] using Real.sqrt_le_sqrt hratio)
      have ha' : a + (m : ℝ) ≤ a + (N : ℝ) := by gcongr
      have hmul := mul_le_mul (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ha' hV.le)) hbound
        (le_min zero_le_one (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      exact hmul.trans (by ring_nf; exact le_rfl)
    _ ≤ _ := by
      rw [← mul_sum]
      have hseries : (∑ m ∈ range (N+1), Real.sqrt (stepSize (N-m))) ≤ 4 := by
        convert geometric_sqrt_bound (N+1) using 1
        simpa only [Nat.add_sub_cancel] using
          (sum_range_reflect (fun m ↦ Real.sqrt (stepSize m)) (N+1))
      calc
        _ ≤ (Real.sqrt L * Real.sqrt ((a + N) / V)) * 4 :=
          mul_le_mul_of_nonneg_left hseries (by positivity)
        _ = _ := by ring

theorem coarse_error_sum {a : ℕ} (ha : 1 ≤ a) (N : ℕ) :
    (∑ m ∈ range (N+1), Real.sqrt (((a : ℝ) + m) * stepSize a * stepSize m ^ 3)) ≤
      4 * Real.sqrt ((a : ℝ) * stepSize a) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hp (m : ℕ) : (m+1 : ℝ) ≤ (2:ℝ)^m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ]
      have hm : 0 ≤ (m : ℝ) := by positivity
      linarith
  calc
    _ ≤ ∑ m ∈ range (N+1), Real.sqrt ((a : ℝ) * stepSize a) * Real.sqrt (stepSize m) := by
      apply sum_le_sum
      intro m _
      rw [← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg a) (stepSize_pos a).le)]
      apply Real.sqrt_le_sqrt
      have hs : (m+1 : ℝ) * stepSize m ≤ 1 := by
        unfold stepSize
        rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
        exact hp m
      have hmul : ((a:ℝ) + m) * stepSize m ^ 2 ≤ a := by
        calc
          _ ≤ (a * (m+1)) * stepSize m ^ 2 := by gcongr; nlinarith
          _ = (a * ((m+1) * stepSize m)) * stepSize m := by ring
          _ ≤ a * 1 * 1 := by
            apply mul_le_mul _ (stepSize_le_one m) (stepSize_pos m).le (by positivity)
            exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
          _ = _ := by ring
      convert mul_le_mul_of_nonneg_right hmul (mul_nonneg (stepSize_pos a).le (stepSize_pos m).le)
        using 1 <;> ring
    _ ≤ _ := by
      rw [← mul_sum, mul_comm (4 : ℝ)]
      exact mul_le_mul_of_nonneg_left (geometric_sqrt_bound _) (Real.sqrt_nonneg _)

theorem coarse_error_tendsto :
    Tendsto (fun a : ℕ ↦ 4 * Real.sqrt ((a : ℝ) * stepSize a)) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num : (2:ℝ)⁻¹ < 1)
  simpa [stepSize, pow_one] using
    (tendsto_const_nhds (x := (4 : ℝ))).mul ((Real.continuous_sqrt.tendsto 0).comp h)

theorem telescoping {f : ℕ → ℝ} {b : ℕ → ℝ}
    (h : ∀ m, |f (m+1) - f m| ≤ b m) (N : ℕ) :
    |f N - f 0| ≤ ∑ m ∈ range N, b m := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have he : f (n+1) - f 0 = (f (n+1) - f n) + (f n - f 0) := by ring
    rw [he]
    exact (abs_add_le _ _).trans (by linarith [h n])

end DenseForests
