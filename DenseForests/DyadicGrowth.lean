module

public import DenseForests.Annulus

/-! Dyadic radial coverage and the displacement estimate for narrow shells. -/

@[expose] public section

namespace DenseForests

/-- The dyadic annuli above the initial radius cover its entire exterior. -/
theorem exists_dyadic_annulus {J : ℕ} {r : ℝ} (hr : (2 : ℝ)^J ≤ r) :
    ∃ j : ℕ, J ≤ j ∧ (2 : ℝ)^j ≤ r ∧ r < (2 : ℝ)^(j+1) := by
  have hp (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb : ∃ n : ℕ, J ≤ n ∧ r < (2 : ℝ)^n := by
    obtain ⟨a, ha⟩ := exists_nat_gt r
    refine ⟨max J a, le_max_left .., ?_⟩
    apply ha.trans_le
    have h : (a : ℝ) ≤ ((max J a : ℕ) : ℝ) := by exact_mod_cast le_max_right J a
    exact h.trans ((le_add_of_nonneg_right zero_le_one).trans (hp _))
  let N := Nat.find hb
  have hN := Nat.find_spec hb
  change J ≤ N ∧ r < (2 : ℝ)^N at hN
  have hJN : J < N := lt_of_le_of_ne hN.1 (fun h ↦ not_lt_of_ge (h ▸ hr) hN.2)
  let j := N - 1
  have hjN : j+1 = N := by dsimp [j]; omega
  have hJj : J ≤ j := by dsimp [j]; omega
  refine ⟨j, hJj, ?_, hjN ▸ hN.2⟩
  by_contra! hbad
  have hmin := Nat.find_min' hb ⟨hJj, hbad⟩
  change N ≤ j at hmin
  omega

/-- A shell with radial width at most twice its dyadic target width has
displacement bounded by a logarithm divided by the radius after scaling. -/
theorem dyadic_shell_width_upper {d j : ℕ} (hd : 2 ≤ d) {D b t : ℝ}
    (hD : 1 ≤ D) (_hj : 1 ≤ j)
    (hb : b ≤ 2 * (j : ℝ) / ((2 : ℝ)^j)^(d-1))
    (htl : (2 : ℝ)^j ≤ t) (htu : t ≤ 2 * (2 : ℝ)^j) :
    D * b ≤ (4*D^2 / Real.log 2) * Real.log (2 + D*t) / (D*t) := by
  let R : ℝ := (2 : ℝ)^j
  have hR0 : 0 < R := by dsimp [R]; positivity
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hD0 := zero_lt_one.trans_le hD
  have ht0 := hR0.trans_le htl
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hRd : R ≤ R ^ (d-1) := le_self_pow₀ hR1 (by omega)
  have hb' : b ≤ 2 * (j : ℝ) / R :=
    hb.trans (div_le_div_of_nonneg_left (by positivity) hR0 hRd)
  have hlog : (j : ℝ) ≤ Real.log (2 + D*t) / Real.log 2 := by
    apply (le_div_iff₀ hlog2).2
    rw [← Real.log_pow]
    apply Real.log_le_log hR0
    exact htl.trans ((le_mul_of_one_le_left ht0.le hD).trans (by linarith))
  have hinv : 1 / R ≤ 2 / t := by
    apply (div_le_div_iff₀ hR0 ht0).2
    linarith
  calc
    _ ≤ D * (2 * (j : ℝ) / R) := mul_le_mul_of_nonneg_left hb' hD0.le
    _ = (2 * D * (j : ℝ)) * (1 / R) := by ring
    _ ≤ (2 * D * (j : ℝ)) * (2 / t) := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (4*D^2 * (j : ℝ)) / (D*t) := by field_simp; ring
    _ ≤ (4*D^2 / Real.log 2) * Real.log (2 + D*t) / (D*t) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hlog (by positivity)

end DenseForests
