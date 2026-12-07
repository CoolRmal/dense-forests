module

public import DenseForests.Scale

/-! The growth and comparison estimates for the nested periods. -/

@[expose] public section

noncomputable section

namespace DenseForests

def maxSide (d a m : ℕ) : ℕ := 2 ^ (a + (d + 2) * m)

def period (d a m : ℕ) : ℕ := 10 * d * maxSide d a m

variable {d a m e j : ℕ}

theorem maxSide_pos (d a m : ℕ) : 0 < maxSide d a m := by
  unfold maxSide
  positivity

theorem period_pos (hd : 0 < d) : 0 < period d a m := by
  unfold period
  exact Nat.mul_pos (Nat.mul_pos (by decide) hd) (maxSide_pos _ _ _)

theorem maxSide_le_period (hd : 0 < d) : maxSide d a m ≤ period d a m := by
  unfold period
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hd)

theorem period_dvd_succ (d a m : ℕ) : period d a m ∣ period d a (m+1) := by
  refine ⟨2 ^ (d+2), ?_⟩
  simp [period, maxSide, Nat.mul_succ, ← Nat.add_assoc, pow_add, mul_assoc]

theorem ten_dvd_period (d a m : ℕ) : 10 ∣ period d a m := by
  use d * maxSide d a m
  simp [period, mul_assoc]

theorem pow_le_period (hd : 0 < d) (he : e ≤ a+(d+2)*m) : 2 ^ e ≤ period d a m :=
  (Nat.pow_le_pow_right (by decide) he).trans (maxSide_le_period hd)

theorem short_box_period_lt (hd : 0 < d) :
    d * (maxSide d a m + 2) < period d a m := by
  let D := maxSide d a m
  have hD : 0 < D := maxSide_pos _ _ _
  change d * (D + 2) < 10 * d * D
  calc
    _ < d * (10 * D) := Nat.mul_lt_mul_of_pos_left (by omega) hd
    _ = _ := by ring

theorem shell_period_lt (hd : 2 ≤ d) (hj : j ≤ 4*m) :
    6 * 2^j < period d a m := by
  have hmul := Nat.mul_le_mul_right m (show 4 ≤ d+2 by omega)
  have hD : 2^j ≤ maxSide d a m := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ < 10 * 2^j := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ ≤ period d a m := by
      unfold period
      apply Nat.mul_le_mul _ hD
      omega

theorem half_side_effectiveVolume (hd : 0 < d) :
    ((maxSide d a m : ℕ) : ℝ) / 2 * stepSize m ^ (d-1) =
      (2 : ℝ) ^ (a + 3*m) / 2 := by
  have he : a+(d+2)*m = (a+3*m)+m*(d-1) := by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  simp only [maxSide, stepSize, inv_pow, ← pow_mul, he, pow_add]
  push_cast
  field_simp

theorem net_mesh_le_stepSize (hd : 0 < d) :
    ((period d a m : ℕ) : ℝ) ^ (-8 : ℤ) ≤ stepSize m := by
  have he : m ≤ a + (d+2)*m := by
    have h := Nat.mul_le_mul_right m (show 1 ≤ d+2 by omega)
    omega
  have hP : (2 : ℝ)^m ≤ period d a m := by
    exact_mod_cast pow_le_period hd he
  have hP1 : (1 : ℝ) ≤ period d a m := by exact_mod_cast period_pos hd
  have hp : (2 : ℝ)^m ≤ ((period d a m : ℕ) : ℝ)^8 :=
    hP.trans (le_self_pow₀ hP1 (by decide : (8:ℕ) ≠ 0))
  rw [zpow_neg, stepSize, inv_pow]
  exact inv_anti₀ (by positivity) hp

theorem log_period_le (hd : 0 < d) (ha : 1 ≤ a) :
    Real.log (period d a m) ≤
      (Real.log (10 * (d : ℝ)) + (d+2)*Real.log 2) * ((a : ℝ)+m) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hL := Real.log_nonneg (show 1 ≤ 10 * (d : ℝ) by linarith)
  have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  simp only [period, maxSide, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  have hA : Real.log (10 * (d : ℝ)) ≤ Real.log (10 * (d : ℝ)) * ((a : ℝ) + m) :=
    le_mul_of_one_le_right hL (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hB : (a : ℝ) + ((d : ℝ) + 2)*m ≤ ((d : ℝ) + 2) * (a+m) := by
    nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) + 1 by linarith) (Nat.cast_nonneg (α := ℝ) a)]
  nlinarith [mul_le_mul_of_nonneg_right hB hlog]

end DenseForests
