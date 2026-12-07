module

public import DenseForests.Box
public import DenseForests.Spiral
public import DenseForests.Shell
public import DenseForests.Scale
public import Mathlib.MeasureTheory.Measure.Real

/-! Disjoint radial partitions and shell-volume lower bounds. -/

@[expose] public section

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal

namespace DenseForests

/-- A half-open interval of length R can be partitioned into equally sized intervals
of lengths between h and 2h. -/
theorem exists_annular_partition {R h : ℝ} (hh : 0 < h) (hhR : h ≤ R) :
    ∃ (n : ℕ) (b : ℝ), 0 < n ∧ h ≤ b ∧ b ≤ 2 * h ∧ (n : ℝ) ≤ R / h ∧
      (n : ℝ) * b = R ∧
      (∀ r ∈ Ico R (2 * R), ∃ i : Fin n, r ∈ Ico (R + i.val * b) (R + (i.val + 1) * b)) ∧
      Pairwise (fun i j : Fin n ↦
        Disjoint (Ico (R + i.val * b) (R + (i.val + 1) * b))
          (Ico (R + j.val * b) (R + (j.val + 1) * b))) := by
  have hR := hh.trans_le hhR
  let N := ⌊R / h⌋₊
  have hN : 0 < N := (Nat.le_floor_iff (by positivity)).2 ((le_div_iff₀ hh).2 (by simpa))
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNle : (N : ℝ) ≤ R / h := Nat.floor_le (by positivity)
  have hNge : R / h ≤ 2 * N := by
    have he := Nat.lt_floor_add_one (R / h)
    change R / h < (N : ℝ) + 1 at he
    linarith
  let b := R / N
  have hb : 0 < b := div_pos hR hN0
  have hNb : (N : ℝ) * b = R := by dsimp [b]; field_simp
  have hhb : h ≤ b := (le_div_iff₀ hN0).2 (by
    have h := (le_div_iff₀ hh).mp hNle
    linarith)
  have hbh : b ≤ 2*h := (div_le_iff₀ hN0).2 (by
    have h := (div_le_iff₀ hh).mp hNge
    linarith)
  refine ⟨N, b, hN, hhb, hbh, hNle, hNb, ?_, ?_⟩
  · intro r hr
    have hs : 0 ≤ (r - R) / b := div_nonneg (sub_nonneg.mpr hr.1) hb.le
    let i := ⌊(r - R) / b⌋₊
    have hi : (i : ℝ) ≤ (r-R)/b := Nat.floor_le hs
    have hj : (r-R)/b < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hin : i < N := by
      have hNlt : (r-R) / b < (N : ℝ) :=
        (div_lt_iff₀ hb).2 (by rw [hNb]; linarith [hr.2])
      exact_mod_cast hi.trans_lt hNlt
    refine ⟨⟨i, hin⟩, ⟨?_, ?_⟩⟩
    · linarith [(le_div_iff₀ hb).1 hi]
    · linarith [(div_lt_iff₀ hb).1 hj]
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro t hit hjt
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with ilt | jlt
    · have hij' : (i.val : ℝ) + 1 ≤ j.val := by
        exact_mod_cast Nat.succ_le_of_lt ilt
      linarith [mul_le_mul_of_nonneg_right hij' hb.le, hit.2, hjt.1]
    · have hij' : (j.val : ℝ) + 1 ≤ i.val := by
        exact_mod_cast Nat.succ_le_of_lt jlt
      linarith [mul_le_mul_of_nonneg_right hij' hb.le, hjt.2, hit.1]

/-- A dyadic annulus at scale j is covered by at most (2^j)^d shells, each of
radial width comparable to j / (2^j)^(d-1). -/
theorem exists_dyadic_annular_partition {d j : ℕ} (hd : 0 < d) (hj : 0 < j) :
    let R : ℝ := (2 : ℝ) ^ j
    let h : ℝ := j / R ^ (d - 1)
    ∃ (n : ℕ) (b : ℝ), 0 < n ∧ h ≤ b ∧ b ≤ 2 * h ∧ n ≤ 2 ^ (j*d) ∧
      (n : ℝ) * b = R ∧
      (∀ r ∈ Ico R (2 * R), ∃ i : Fin n, r ∈ Ico (R + i.val * b) (R + (i.val + 1) * b)) ∧
      Pairwise (fun i j : Fin n ↦
        Disjoint (Ico (R + i.val * b) (R + (i.val + 1) * b))
          (Ico (R + j.val * b) (R + (j.val + 1) * b))) := by
  dsimp only
  let R : ℝ := (2 : ℝ) ^ j
  let h : ℝ := j / R ^ (d - 1)
  have hR0 : 0 < R := by dsimp [R]; positivity
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hpos : 0 < h := by dsimp [h]; positivity
  have he : R * R ^ (d - 1) = R ^ d := by
    rw [← pow_succ']
    congr
    omega
  have hpower : (j : ℝ) ≤ R ^ d := by
    have haux (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
      induction k with
      | zero => norm_num
      | succ k hk =>
        rw [pow_succ, Nat.cast_succ]
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        linarith
    have hRle : (j : ℝ) ≤ R := by
      exact (le_add_of_nonneg_right zero_le_one).trans (haux j)
    exact hRle.trans (le_self_pow₀ hR hd.ne')
  have hhR : h ≤ R := by
    dsimp only [h]
    rw [div_le_iff₀ (pow_pos hR0 _), he]
    exact hpower
  obtain ⟨n, b, hn, hl, hu, hnle, hNb, hcov, hdisj⟩ := exists_annular_partition hpos hhR
  have hn' : (n : ℝ) ≤ (2 : ℝ) ^ (j*d) := by
    calc
      _ ≤ R / h := hnle
      _ = R ^ d / j := by
        dsimp only [h]
        rw [div_div_eq_mul_div, he]
      _ ≤ R ^ d := div_le_self (by positivity) hj'
      _ = (2 : ℝ) ^ (j*d) := by simp [R, pow_mul]
  exact ⟨n, b, hn, hl, hu, by exact_mod_cast hn', hNb, hcov, hdisj⟩

/-- The volume of a shell of width h is at least h times the derivative of the
volume of the inner ball. -/
theorem shell_volume_lower {d : ℕ} (hd : 0 < d) {R h : ℝ}
    (hR : 0 < R) (hh : 0 ≤ h) :
    ((volume : Measure (E d)).real (closedBall (0 : E d) 1)) *
      ((d : ℝ) * R ^ (d-1) * h) ≤ (volume : Measure (E d)).real (shell R h) := by
  let k := (volume : Measure (E d)).real (closedBall (0 : E d) 1)
  have hk : 0 ≤ k := measureReal_nonneg
  have hscale {r : ℝ} (hr : 0 ≤ r) :
      (volume : Measure (E d)).real (closedBall (0 : E d) r) = r ^ d * k := by
    rw [measureReal_def, Measure.addHaar_closedBall' (volume : Measure (E d)) _ hr]
    simp [k, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _)]
  have hsub : closedBall (0 : E d) (R+h) \ closedBall 0 R ⊆ shell R h := by
    intro x hx
    have hl : ¬ ‖x‖ ≤ R := by simpa using hx.2
    have hu : ‖x‖ ≤ R+h := by simpa using hx.1
    exact ⟨(lt_of_not_ge hl).le, hu⟩
  have hfin : (volume : Measure (E d)) (shell R h) ≠ ∞ := by
    apply ne_of_lt ((measure_mono (t := closedBall 0 (R+h)) ?_).trans_lt measure_closedBall_lt_top)
    intro x hx
    simpa using hx.2
  have hshell := measureReal_mono hsub hfin
  have hsmaller : closedBall (0 : E d) R ⊆ closedBall 0 (R+h) :=
    closedBall_subset_closedBall (by linarith)
  have hfin2 : (volume : Measure (E d)) (closedBall (0 : E d) (R+h)) ≠ ∞ :=
    measure_closedBall_lt_top.ne
  rw [measureReal_sdiff hsmaller measurableSet_closedBall hfin2,
    hscale (by positivity), hscale hR.le] at hshell
  calc
    _ ≤ k * ((R + h) ^ d - R ^ d) := by
      apply mul_le_mul_of_nonneg_left _ hk
      simpa using pow_sub_pow_lower hd hR.le (by linarith : R ≤ R+h)
    _ ≤ _ := by linarith

end DenseForests
