module

public import DenseForests.Scale

/-! Accumulating the square-root deviations of means on one shell. -/

@[expose] public section

noncomputable section

open Finset

namespace DenseForests

private theorem sqrt_steps_le (n : ℕ) :
    (∑ m ∈ range n, Real.sqrt (stepSize m)) ≤ 4 := by
  let t := Real.sqrt ((2 : ℝ)⁻¹)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht : t ≤ 3/4 := (Real.sqrt_le_iff).mpr (by norm_num)
  have hseries : (∑ m ∈ range n, (3/4 : ℝ) ^ m) ≤ 4 := by
    have hh := geom_sum_mul_neg (3/4 : ℝ) n
    have hp : 0 ≤ (3/4 : ℝ) ^ n := by positivity
    nlinarith
  apply le_trans _ hseries
  apply sum_le_sum
  intro m _
  have he (m : ℕ) : Real.sqrt (stepSize m) = t ^ m := by
    induction m with
    | zero => simp [stepSize]
    | succ m ih =>
      rw [stepSize_mul, Real.sqrt_mul (stepSize_pos m).le, ih, pow_succ]
      simp [stepSize, t]
  rw [he]
  exact pow_le_pow_left₀ ht0 ht _

/-- For a shell of width h, stages coarser than h contribute a geometric series. -/
theorem shell_error_sum {L h : ℝ} (hL : 0 < L) (hh : 0 ≤ h)
    {m₀ N : ℕ} (hm : m₀ ≤ N) (hscale : h ≤ L * stepSize N) :
    (∑ j ∈ range (N - m₀), Real.sqrt (h / max h (stepSize (m₀+j+1)))) ≤ 4 * Real.sqrt L := by
  calc
    _ ≤ ∑ j ∈ range (N - m₀),
        Real.sqrt L * Real.sqrt (stepSize ((N - m₀) - 1 - j)) := by
      apply sum_le_sum
      intro j hj
      have hjlt := mem_range.mp hj
      have hdecomp : N = (m₀+j+1) + ((N - m₀)-1-j) := by omega
      have hsplit : stepSize N = stepSize (m₀+j+1) * stepSize ((N - m₀)-1-j) := by
        rw [← stepSize_mul, ← hdecomp]
      have h₁ : h / max h (stepSize (m₀+j+1)) ≤ h / stepSize (m₀+j+1) :=
        div_le_div_of_nonneg_left hh (stepSize_pos _) (le_max_right ..)
      have h₂ : h / stepSize (m₀+j+1) ≤ L * stepSize ((N - m₀)-1-j) := by
        apply (div_le_iff₀ (stepSize_pos _)).2
        rw [hsplit] at hscale
        exact hscale.trans_eq (by ring)
      rw [← Real.sqrt_mul hL.le]
      exact Real.sqrt_le_sqrt (h₁.trans h₂)
    _ ≤ _ := by
      rw [← mul_sum, sum_range_reflect (fun i ↦ Real.sqrt (stepSize i)) (N - m₀), mul_comm 4]
      exact mul_le_mul_of_nonneg_left (sqrt_steps_le _) (Real.sqrt_nonneg _)

/-- The final mean is bounded by the square of the starting square root plus the
sum of all square-root deviations. -/
theorem shell_average_le {f : ℕ → ℝ} {L h K M : ℝ} (hL : 0 < L) (hh : 0 ≤ h)
    (hK : 0 ≤ K) (hM : 0 ≤ M) {m₀ N : ℕ} (hm : m₀ ≤ N)
    (hscale : h ≤ L * stepSize N) (hstart : Real.sqrt (f m₀) ≤ M)
    (hstep : ∀ m, m₀ < m → m ≤ N →
      |Real.sqrt (f m) - Real.sqrt (f (m-1))| ≤ K * Real.sqrt (h / max h (stepSize m))) :
    f N ≤ (M + 4 * K * Real.sqrt L) ^ 2 := by
  have ht (n : ℕ) (hn : m₀+n ≤ N) :
      Real.sqrt (f (m₀+n)) ≤ Real.sqrt (f m₀) +
        K * (∑ j ∈ range n, Real.sqrt (h / max h (stepSize (m₀+j+1)))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ← Nat.add_assoc]
      have he : m₀ + n + 1 - 1 = m₀ + n := by omega
      have hs := hstep (m₀+n+1) (by omega) hn
      rw [he] at hs
      have hh := (le_abs_self _).trans hs
      linarith [ih (by omega)]
  have h₁ := ht (N-m₀) (by omega)
  rw [Nat.add_sub_of_le hm] at h₁
  have h₂ : Real.sqrt (f N) ≤ M + 4 * K * Real.sqrt L := by
    have hbound := mul_le_mul_of_nonneg_left (shell_error_sum hL hh hm hscale) hK
    linarith [h₁, hstart, hbound]
  by_cases hf : 0 ≤ f N
  · have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity :
      0 ≤ M + 4 * K * Real.sqrt L)).2 h₂
    simpa only [Real.sq_sqrt hf] using hsq
  · exact (le_of_not_ge hf).trans (sq_nonneg _)

end DenseForests
