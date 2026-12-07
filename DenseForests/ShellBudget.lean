module

public import DenseForests.BoxStage
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Summing failure probabilities over the shells of each dyadic scale. -/

@[expose] public section

open Finset Real
noncomputable section

namespace DenseForests

/-- Assign a separate exponential tolerance to each geometric shell scale.
Only a finite collection of the positive scales is needed at each step. -/
theorem shell_net_budget (d : ℕ) {C U : ℝ} (hC : 1 ≤ C) (hU : 1 ≤ U) :
    ∃ E : ℝ, 0 < E ∧ ∀ (J : Finset ℕ) (_hJ : ∀ j ∈ J, 0 < j) (n : ℕ → ℕ),
      (∀ j ∈ J, (n j : ℝ) ≤ C * (2:ℝ)^(d*j)) →
      ∑ j ∈ J, ((n j : ℝ)*(U*Real.exp (-E*j))) < 1/4 := by
  let E := (d:ℝ)*Real.log 2 + Real.log (C*U) + Real.log 16
  have hd0 : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have hC0 : 0 < C := by linarith
  have hU0 : 0 < U := by linarith
  have hCU : 1 ≤ C*U := by nlinarith only [hC,hU,mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hU)]
  have hE : 0 < E := by
    dsimp [E]
    have h2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have h16 := Real.log_pos (by norm_num : (1:ℝ) < 16)
    linarith only [mul_nonneg hd0 h2, Real.log_nonneg hCU, h16]
  refine ⟨E,hE,?_⟩
  intro J hJ n hn
  have pointwise (j : ℕ) (hj : j ∈ J) :
      (n j : ℝ)*(U*Real.exp (-E*j)) ≤ (1/16:ℝ)^j := by
    have h1 : (1:ℝ) ≤ j := by exact_mod_cast hJ j hj
    have hrate : Real.log (C*U) ≤ Real.log (C*U)*(j:ℝ) :=
      le_mul_of_one_le_right (Real.log_nonneg hCU) h1
    calc
      _ ≤ (C*(2:ℝ)^(d*j))*(U*Real.exp (-E*j)) :=
        mul_le_mul_of_nonneg_right (hn j hj) (by positivity)
      _ = (C*U)*Real.exp (-(Real.log (C*U)+Real.log 16)*(j:ℝ)) := by
        have hpow : (2:ℝ)^(d*j) = Real.exp ((d:ℝ)*Real.log 2*(j:ℝ)) := by
          rw [show (d:ℝ)*Real.log 2*(j:ℝ) = ((d*j:ℕ):ℝ)*Real.log 2 by push_cast; ring,
            Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
        rw [hpow, show C*Real.exp ((d:ℝ)*Real.log 2*(j:ℝ))*(U*Real.exp (-E*j)) =
          (C*U)*(Real.exp ((d:ℝ)*Real.log 2*(j:ℝ))*Real.exp (-E*j)) by ring, ← Real.exp_add]
        dsimp [E]
        congr 2
        ring
      _ = Real.exp (Real.log (C*U) - (Real.log (C*U)+Real.log 16)*(j:ℝ)) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)]
        congr 2
        ring
      _ ≤ Real.exp (-(Real.log 16)*(j:ℝ)) := by
        apply Real.exp_le_exp.mpr
        linarith only [hrate]
      _ = (1/16:ℝ)^j := by
        rw [mul_comm, Real.exp_natCast_mul, Real.exp_neg,
          Real.exp_log (by norm_num : (0:ℝ) < 16), one_div]
  have hgeom : Summable (fun j : ℕ ↦ (1/16:ℝ)^j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : ∑ j ∈ J, (1/16:ℝ)^j ≤ 1/15 := by
    let K := J.image Nat.pred
    have hJ' : ∑ j ∈ J, (1/16:ℝ)^j = (1/16:ℝ) * ∑ k ∈ K, (1/16:ℝ)^k := by
      rw [mul_sum]
      unfold K
      rw [sum_image]
      · apply sum_congr rfl
        intro j hj
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hJ j hj).ne'
        simp [pow_succ, mul_comm]
      · intro x hx y hy h
        exact Nat.pred_inj (hJ x hx) (hJ y hy) h
    rw [hJ']
    have ht := hgeom.sum_le_tsum K (fun j _ ↦ show 0 ≤ (1/16:ℝ)^j by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16)
      (by norm_num : (1:ℝ)/16 < 1)] at ht
    norm_num at ht
    linarith only [ht]
  exact ((sum_le_sum pointwise).trans hsum).trans_lt (by norm_num)

end DenseForests
