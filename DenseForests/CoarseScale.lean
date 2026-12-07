module

public import DenseForests.Scale

/-! Comparison of coarse shell lengths and polynomial stage errors. -/

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace DenseForests

private theorem eventually_poly_le_sqrt_dyadic {V : ℝ} (hV : 0 < V) (a : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      ((m:ℝ)+1)^2*((a:ℝ)+m) ≤ V * (Real.sqrt 2)^m := by
  let c := Real.sqrt 2
  have hc : 1 < c := by
    unfold c
    exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hc0 : 0 < c := zero_lt_one.trans hc
  let b := c⁻¹
  have hb : 0 < b := inv_pos.mpr hc0
  have hbt : b < 1 := inv_lt_one_of_one_lt₀ hc
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 3 hb.le hbt
  have ht' := ht.comp (tendsto_add_atTop_nat 1)
  have hz : Tendsto (fun m : ℕ ↦ ((a:ℝ)+1)*((m:ℝ)+1)^3*b^m) atTop (𝓝 0) := by
    have hf := ht'.const_mul (((a:ℝ)+1)*c)
    rw [mul_zero] at hf
    convert hf using 1
    ext m
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ]
    unfold b
    field_simp
  filter_upwards [hz.eventually (gt_mem_nhds hV)] with m hm
  have hM : ((a:ℝ)+m) ≤ ((a:ℝ)+1)*((m:ℝ)+1) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) m)]
  have hq : ((m:ℝ)+1)^2*((a:ℝ)+m) ≤ ((a:ℝ)+1)*((m:ℝ)+1)^3 :=
    (mul_le_mul_of_nonneg_left hM (sq_nonneg _)).trans_eq (by ring)
  apply hq.trans
  apply (div_le_iff₀ (pow_pos hc0 m)).1
  rw [div_eq_mul_inv]
  exact le_of_lt (by simpa only [b, inv_pow] using hm)

/-- At the first usable shell scale, all tangent boxes in the thick-shell cover
have volume large enough to absorb a coarse polynomial bound in the scale index. -/
theorem eventually_tangent_volume {n : ℕ} (hn : 1 ≤ n) (a : ℕ) {V : ℝ} (hV : 0 < V) :
    ∀ᶠ j : ℕ in atTop, ∀ h : ℝ, stepSize (j/4) ≤ h →
      (((j/4 : ℕ) : ℝ)+1)^2*((a:ℝ)+(j/4 : ℕ)) ≤
        V * h * (Real.sqrt ((2 : ℝ)^j * h))^n := by
  have hfilter := Nat.tendsto_div_const_atTop (by decide : (4:ℕ) ≠ 0)
  filter_upwards [hfilter.eventually (eventually_poly_le_sqrt_dyadic hV a)] with j hj h hh
  let m := j/4
  let R : ℝ := (2:ℝ)^j
  let u : ℝ := (2:ℝ)^m
  let t := Real.sqrt (R*h)
  have hR0 : 0 < R := by dsimp [R]; positivity
  have hu : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hs : stepSize m = u⁻¹ := by simp [u, stepSize, inv_pow]
  have hh' : u⁻¹ ≤ h := hs ▸ hh
  have hh0 : 0 < h := (inv_pos.mpr hu0).trans_le hh'
  have hR : u^4 ≤ R := by
    dsimp [R, u, m]
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ht : 1 ≤ t := by
    change 1 ≤ Real.sqrt (R*h)
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    have h₁ : u^4 * u⁻¹ ≤ R*h := mul_le_mul hR hh' (by positivity) hR0.le
    have h₂ : u^4 * u⁻¹ = u^3 := by field_simp
    rw [h₂] at h₁
    simpa using (one_le_pow₀ hu).trans h₁
  have huht : Real.sqrt u ≤ h*t := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)]
    rw [Real.sq_sqrt hu0.le, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ R*h)]
    have h₁ : u^4 * (u⁻¹)^3 ≤ R*h^3 :=
      mul_le_mul hR (pow_le_pow_left₀ (by positivity) hh' 3) (by positivity) hR0.le
    have h₂ : u^4 * (u⁻¹)^3 = u := by field_simp
    rw [h₂] at h₁
    linarith only [h₁]
  have hu' : Real.sqrt u = (Real.sqrt 2)^m := by
    dsimp only [u]
    induction m with
    | zero => norm_num
    | succ m ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  change ((m:ℝ)+1)^2*((a:ℝ)+m) ≤ V * h * t^n
  calc
    _ ≤ V * (Real.sqrt 2)^m := hj
    _ ≤ V * (h*t) := by rw [← hu']; exact mul_le_mul_of_nonneg_left huht hV.le
    _ ≤ V * h * t^n := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ ht (by omega)) (by positivity)

theorem eventually_tangent_volume_half {n : ℕ} (hn : 1 ≤ n) (a : ℕ)
    {V : ℝ} (hV : 0 < V) :
    ∀ᶠ j : ℕ in atTop, ∀ h : ℝ, stepSize (j/4) ≤ h →
      (((j/4 : ℕ) : ℝ)+1)^2*((a:ℝ)+(j/4 : ℕ)) ≤
        V * h * (Real.sqrt (((2 : ℝ)^j / 2) * h))^n := by
  filter_upwards [eventually_tangent_volume hn a
      (V := V * (Real.sqrt (1/2))^n) (by positivity)] with j hj h hh
  refine (hj h hh).trans_eq ?_
  have he : Real.sqrt (((2 : ℝ)^j / 2) * h) = Real.sqrt (1/2) * Real.sqrt ((2 : ℝ)^j * h) := by
    rw [show ((2 : ℝ)^j / 2) * h = (1/2) * ((2 : ℝ)^j * h) by ring,
      Real.sqrt_mul (by norm_num)]
  rw [he, mul_pow]
  ring

/-- Mesh at the first usable shell test is coarser than the target thin width. -/
theorem eventually_thin_width_le_stage {d : ℕ} (hd : 2 ≤ d) :
    ∀ᶠ j : ℕ in atTop, (j : ℝ)/((2 : ℝ)^j)^(d-1) ≤ stepSize (j/4) := by
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with j hj
  let m := j/4
  let R : ℝ := (2:ℝ)^j
  let u : ℝ := (2:ℝ)^m
  have hu : 2 ≤ u := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ m by dsimp [m]; omega))
  have hu0 : 0 < u := by linarith
  have hR : u^4 ≤ R := by
    dsimp [R, u, m]
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR' := le_self_pow₀ hR1 (show d-1 ≠ 0 by omega)
  have hjm : (j : ℝ) ≤ 4*(m+1 : ℕ) := by
    exact_mod_cast (show j ≤ 4*(m+1) by dsimp [m]; omega)
  have hum : (m : ℝ)+1 ≤ u := by
    dsimp only [u]
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hj3 : (j : ℝ) ≤ u^3 := by
    have hU2 : 4 ≤ u^2 := by nlinarith [sq_nonneg (u-2)]
    have hU3 := mul_le_mul_of_nonneg_right hU2 hu0.le
    push_cast at hjm
    nlinarith only [hU3, hjm, hum]
  change (j : ℝ)/R^(d-1) ≤ stepSize m
  have hs : stepSize m = u⁻¹ := by simp [u, stepSize, inv_pow]
  rw [hs, div_eq_mul_inv, ← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity : 0 < R^(d-1))).2
  calc
    _ ≤ u^3 := hj3
    _ = u⁻¹ * u^4 := by field_simp
    _ ≤ u⁻¹ * R^(d-1) := mul_le_mul_of_nonneg_left (hR.trans hR') (by positivity)

end DenseForests
