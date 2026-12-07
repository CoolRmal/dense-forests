module

public import DenseForests.Scale

/-! Dyadic cutoff and a common margin for upper and lower box counts. -/

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace DenseForests

/-- The first stage fine enough for a box has index bounded by a logarithm of its width. -/
theorem exists_cutoff {L a : ℝ} (hL : 1 ≤ L) (ha : 1 ≤ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ w : ℝ, 0 < w → ∃ N : ℕ,
      L * stepSize N ≤ w ∧ (0 < N → w ≤ 2 * L * stepSize N) ∧
      a + N ≤ K * Real.log (2 + 1 / w) := by
  let H := Real.log 2
  have hH : 0 < H := Real.log_pos (by norm_num)
  let T : ℝ := a + 2 + Real.log L / H
  let K := T / H
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro w hw
  have ht : Tendsto (fun n ↦ L * stepSize n) atTop (𝓝 0) := by
    simpa using stepSize_tendsto.const_mul L
  have hb : ∃ n : ℕ, L * stepSize n ≤ w :=
    ((ht.eventually (gt_mem_nhds hw)).mono fun _ hn ↦ hn.le).exists
  let N := Nat.find hb
  have hN : L * stepSize N ≤ w := Nat.find_spec hb
  let Y := Real.log (2 + 1 / w)
  have hY : H ≤ Y := Real.log_le_log (by norm_num) (by
    linarith [one_div_pos.mpr hw])
  have hYpos : 0 < Y := hH.trans_le hY
  have hY' : 1 ≤ Y / H := (one_le_div hH).2 hY
  have hprev {m : ℕ} (hm : N = m + 1) : w < L * stepSize m := by
    apply lt_of_not_ge
    intro hc
    have := Nat.find_min' hb hc
    change N ≤ m at this
    omega
  refine ⟨N, hN, ?_, ?_⟩
  · cases hNm : N with
    | zero => simp
    | succ m =>
      intro _
      have h := (hprev hNm).le
      rw [stepSize_succ]
      linarith
  · have hnum : a + (N : ℝ) ≤ (a+1) + (Real.log L + Y) / H := by
      cases hNm : N with
      | zero =>
        simp only [Nat.cast_zero, add_zero]
        have : 0 ≤ (Real.log L + Y) / H := by positivity
        linarith
      | succ m =>
        have hp := hprev hNm
        have hinv : (2 : ℝ) ^ m < L * (1 / w) := by
          unfold stepSize at hp
          rw [inv_pow, ← div_eq_mul_inv] at hp
          have hp' := (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^m)).1 hp
          rw [← mul_div_assoc, lt_div_iff₀ hw]
          linarith
        have hlog := Real.log_le_log (by positivity) hinv.le
        rw [Real.log_pow, Real.log_mul hL0.ne' (by positivity)] at hlog
        have hlogW : Real.log (1 / w) ≤ Y :=
          Real.log_le_log (by positivity) (by linarith)
        have hm : (m : ℝ) ≤ (Real.log L + Y) / H :=
          (le_div_iff₀ hH).2 (by nlinarith)
        rw [Nat.cast_succ]
        linarith
    calc
      _ ≤ (a+1) + (Real.log L + Y) / H := hnum
      _ = (a + 1 + Real.log L / H) + Y / H := by ring
      _ ≤ (a + 1 + Real.log L / H) * (Y / H) + Y / H := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) hY'
      _ = K * Y := by dsimp only [K, T]; ring

/-- A single relative margin suffices to compare both inward and outward changes. -/
theorem exists_counting_margin (d : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧
      1 - τ ≤ (1 - ρ) ^ (d + 2) ∧ (1 + ρ) ^ (d + 2) ≤ 1 + τ := by
  have h₁ : Tendsto (fun n ↦ (1 - stepSize n) ^ (d+2)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub stepSize_tendsto).pow (d+2)
  have h₂ : Tendsto (fun n ↦ (1 + stepSize n) ^ (d+2)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add stepSize_tendsto).pow (d+2)
  obtain ⟨n, hn₀, hn₁, hn₂⟩ := ((stepSize_tendsto.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))).and
      ((h₁.eventually (lt_mem_nhds (by linarith : 1-τ < 1))).and
      (h₂.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1+τ))))).exists
  exact ⟨stepSize n, stepSize_pos n, hn₀, hn₁.le, hn₂.le⟩

end DenseForests
