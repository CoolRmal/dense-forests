module

public import DenseForests.BoxPartition
public import DenseForests.Counting
public import DenseForests.Params

/-! Deterministic transfer of a successful finite box test to all boxes at a stage. -/

@[expose] public section

open scoped Classical
open Finset Real
noncomputable section

namespace DenseForests

private theorem step_error_inv (a m : ℕ) :
    stepSize a * stepSize m^3 = ((2:ℝ)^(a+3*m))⁻¹ := by
  rw [stepSize, stepSize, ← pow_mul, mul_comm m 3, ← pow_add, inv_pow]

private theorem step_bound (d a m : ℕ) (hd : 2 ≤ d) :
    (2:ℝ)^((d+1)*m) *
      ((period d a m : ℝ) * ((period d a m : ℝ)^8)⁻¹) ≤ stepSize a * stepSize m^3 := by
  let P := (period d a m : ℝ)
  have hpow : (2:ℝ)^((d+1)*m) ≤ P := by
    dsimp [P]
    exact_mod_cast pow_le_period (by omega : 0 < d) (a:=a) (m:=m)
      (show (d+1)*m ≤ a+(d+2)*m by
        have : d+1 ≤ d+2 := by omega
        exact (Nat.mul_le_mul_right m this).trans (Nat.le_add_left _ _))
  have hgeom : (2:ℝ)^(a+3*m) ≤ P := by
    dsimp [P]
    exact_mod_cast pow_le_period (by omega : 0 < d) (a:=a) (m:=m)
      (show a+3*m ≤ a+(d+2)*m by
        have : 3 ≤ d+2 := by omega
        exact Nat.add_le_add_left (Nat.mul_le_mul_right m this) a)
  have hP1 : 1 ≤ P := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hgeom
  have hP : 0 < P := by linarith
  change _ * (P * (P^8)⁻¹) ≤ _
  rw [step_error_inv]
  calc
    _ ≤ P * (P * (P^8)⁻¹) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (P^6)⁻¹ := by field_simp
    _ ≤ P⁻¹ :=
      inv_anti₀ hP (le_self_pow₀ hP1 (by decide : (6:ℕ) ≠ 0))
    _ ≤ _ := inv_anti₀ (by positivity) hgeom

/-- The two different stages use the same bound. The previous field at the first
stage can be a constant with Lipschitz constant zero. -/
theorem boxStage_of_net {d : ℕ} (hd : 2 ≤ d) {K Q : ℝ} (hK : 0 ≤ K) (hQ : 0 ≤ Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a m : ℕ} (_ha : 1 ≤ a)
      (A : Finset (Box d))
      (_hA : ∀ c ∈ A, ∀ i, c.side i ≤ (maxSide d a m : ℝ))
      (_hnet : ∀ b : Box d, (∀ i, |b.center i| ≤ (period d a m : ℝ)) →
        (∀ i, b.side i ≤ (maxSide d a m : ℝ)) →
          ∃ c ∈ A, Box.ParameterClose ((period d a m : ℝ)^8)⁻¹ b c)
      {f g : E d → ℝ} {Kf Kg : NNReal} (_hf : LipschitzWith Kf f) (_hg : LipschitzWith Kg g)
      (_hKf : (Kf:ℝ) ≤ K * (2:ℝ)^((d+1)*m)) (_hKg : (Kg:ℝ) ≤ K * (2:ℝ)^((d+1)*m))
      (_hnf : ∀ x, 0 ≤ f x) (_hng : ∀ x, 0 ≤ g x)
      (_hpf : Box.Periodic (period d a m : ℝ) f) (_hpg : Box.Periodic (period d a m : ℝ) g)
      (_he : ∀ c ∈ A, |√(c.average f)-√(c.average g)| ≤ √(Q*((a:ℝ)+m) / c.effectiveVolume (stepSize m))),
        ∀ b, |√(b.average f) - √(b.average g)| ≤ boxStageError C a b m := by
  let κ := 2*(d:ℝ)^2+1
  let C0 := √((2:ℝ)^d*Q)
  let C1 := √(K*κ)
  let C := C0*√2+2*C1+1
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hC0 : 0 ≤ C0 := sqrt_nonneg _
  have hC1 : 0 ≤ C1 := sqrt_nonneg _
  have h2 : 1 ≤ √(2:ℝ) := by norm_num
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro a m ha A hA hnet f g Kf Kg hf hg hKf hKg hnf hng hpf hpg he b
  let P := period d a m
  let D := (maxSide d a m : ℝ)
  let s := stepSize m
  let T := ((a:ℝ)+m) * stepSize a * stepSize m ^ 3
  have ht : 0 ≤ T := by dsimp [T]; positivity [stepSize_pos a, stepSize_pos m]
  have hA1 : 1 ≤ (a:ℝ)+m := by
    exact (by exact_mod_cast ha : (1:ℝ) ≤ a).trans (le_add_of_nonneg_right (Nat.cast_nonneg m))
  have hP1 : 1 ≤ P := by
    exact period_pos (by omega : 0 < d)
  have hD : D ≤ P := by
    dsimp [P,D,period]
    exact_mod_cast Nat.le_mul_of_pos_left (maxSide d a m) (by omega : 0 < 10*d)
  have hds : 0 < D := by dsimp [D,maxSide]; positivity
  have hs : 0 ≤ s := (stepSize_pos _).le
  have hm : ((P:ℝ)^8)⁻¹ ≤ s := by
    have hh := net_mesh_le_stepSize (a:=a) (m:=m) (by omega : 0 < d)
    rw [show (-8:ℤ) = -((8:ℕ):ℤ) by rfl,zpow_neg,zpow_natCast] at hh
    exact hh
  have hnoise (L : NNReal) (hL : (L:ℝ) ≤ K * (2:ℝ)^((d+1)*m)) :
      √((L:ℝ) * (κ*(P:ℝ)*((P:ℝ)^8)⁻¹)) ≤ C1*√T := by
    dsimp only [C1]
    rw [← Real.sqrt_mul (mul_nonneg hK hκ)]
    apply Real.sqrt_le_sqrt
    have h := step_bound d a m hd
    dsimp [P] at *
    calc
      _ ≤ (K * (2:ℝ)^((d+1)*m)) * (κ*(period d a m:ℝ)*((period d a m:ℝ)^8)⁻¹) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
      _ = (K*κ) * ((2:ℝ)^((d+1)*m)*((period d a m:ℝ)*((period d a m:ℝ)^8)⁻¹)) := by ring
      _ ≤ (K*κ) * (stepSize a * stepSize m^3) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ (K*κ) * T := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hrs : 0 ≤ stepSize a * stepSize m^3 := by positivity [stepSize_pos a, stepSize_pos m]
        simpa only [T,mul_assoc,one_mul] using mul_le_mul_of_nonneg_right hA1 hrs
  have hshort (c : Box d) (hc : ∀ i, c.side i ≤ D) :
      |√(c.average f)-√(c.average g)| ≤ C0*√(((a:ℝ)+m)/c.effectiveVolume s)+2*C1*√T := by
    have ht' := Box.sqrt_average_net_transfer hP1 hD hm (mul_nonneg hQ (by positivity))
      A hA hnet hf hg hnf hng hpf hpg he hc
    have heq : √((2:ℝ)^d*(Q*((a:ℝ)+m))/c.effectiveVolume s) =
        C0*√(((a:ℝ)+m)/c.effectiveVolume s) := by
      dsimp only [C0]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    rw [heq] at ht'
    linarith only [ht',hnoise Kf hKf,hnoise Kg hKg]
  unfold boxStageError
  by_cases hb : ∀ i, b.side i ≤ D
  · have h0 : C0 ≤ C := by
      have h0 := mul_le_mul_of_nonneg_left h2 hC0
      dsimp [C]
      linarith
    have h1 : 2*C1 ≤ C := by
      dsimp only [C]
      linarith [mul_nonneg hC0 (sqrt_nonneg 2)]
    exact (hshort _ hb).trans (add_le_add
      (mul_le_mul_of_nonneg_right h0 (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right h1 (sqrt_nonneg T)))
  · have hbig : ∃ i, D ≤ b.side i := by
      push Not at hb
      exact hb.imp fun i hi ↦ hi.le
    have hlong := Box.sqrt_average_bound_long hds hs hbig hf.continuous hg.continuous
      hnf hng (show 0 ≤ (C0*√2+2*C1)*√T by positivity) ?_
    · apply hlong.trans
      have hi := mul_le_mul_of_nonneg_right (show C0*√2+2*C1 ≤ C by dsimp [C]; linarith) (sqrt_nonneg T)
      have hnon : 0 ≤ C * √(((a:ℝ)+m) / b.effectiveVolume (stepSize m)) :=
        mul_nonneg hC.le (sqrt_nonneg _)
      linarith only [hi, hnon]
    · intro c hcap hwidth
      have ht₁ : √(((a:ℝ)+m)/c.effectiveVolume s) ≤ √2*√T := by
        rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
        apply Real.sqrt_le_sqrt
        have hbound : ((2:ℝ)^(a+3*m))/2 ≤ c.effectiveVolume s :=
          (half_side_effectiveVolume (a:=a) (m:=m) (by omega : 0 < d)).ge.trans hwidth
        apply (div_le_iff₀ (c.effectiveVolume_pos s)).mpr
        have hr : 0 ≤ 2*T := by positivity
        have hmul := mul_le_mul_of_nonneg_left hbound hr
        have heq : 2*T*(((2:ℝ)^(a+3*m))/2) = (a:ℝ)+m := by
          rw [show T = ((a:ℝ)+m) / (2:ℝ)^(a+3*m) by
            dsimp [T]; rw [mul_assoc,step_error_inv,div_eq_mul_inv]]
          field_simp
        rwa [heq] at hmul
      refine (hshort c hcap).trans ?_
      have := mul_le_mul_of_nonneg_left ht₁ hC0
      nlinarith only [this]

/-- Exponent for the number of parameter cells. -/
def boxNetRate (d : ℕ) : ℝ :=
  (2*(d:ℝ)+d*d) * (Real.log 3 + 9*(Real.log (10*d)+(d+2)*Real.log 2))

theorem box_card_le_exp {d a m n : ℕ} (hd : 0 < d) (ha : 1 ≤ a)
    (hn : n ≤ (2*(period d a m)^9+1)^(2*d+d*d)) :
    (n:ℝ) ≤ Real.exp (boxNetRate d*((a:ℝ)+m)) := by
  let P := period d a m
  let N := 2*d+d*d
  let L := (a:ℝ)+m
  have hP : 0 < (P:ℝ) := by
    dsimp only [P]
    exact_mod_cast period_pos (a:=a) (m:=m) hd
  have hP1 : (1:ℝ) ≤ P := by
    dsimp only [P]
    exact_mod_cast period_pos (a:=a) (m:=m) hd
  have hL : 1 ≤ L := by
    exact (by exact_mod_cast ha : (1:ℝ) ≤ a).trans (le_add_of_nonneg_right (Nat.cast_nonneg m))
  have h := log_period_le (d:=d) (a:=a) (m:=m) hd ha
  have hp9 : 1 ≤ (P:ℝ)^9 := one_le_pow₀ hP1
  have hL3 := le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)) hL
  have hLlog : Real.log (3*(P:ℝ)^9) ≤
      (Real.log 3 + 9*(Real.log (10*(d:ℝ)) + (d+2)*Real.log 2))*L := by
    rw [Real.log_mul (by norm_num) (pow_pos hP _).ne', Real.log_pow]
    change Real.log (P:ℝ) ≤ _ at h
    change Real.log 3 ≤ Real.log 3 * L at hL3
    norm_num at *
    linarith only [h,hL3]
  calc
    (n:ℝ) ≤ ((2*(P:ℝ)^9+1)^N) := by
      dsimp only [P,N]
      exact_mod_cast hn
    _ ≤ (3*(P:ℝ)^9)^N := pow_le_pow_left₀ (by positivity) (by linarith only [hp9]) _
    _ = Real.exp ((N:ℝ)*Real.log (3*(P:ℝ)^9)) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]
    _ ≤ Real.exp (boxNetRate d*L) := by
      apply Real.exp_le_exp.mpr
      simpa only [boxNetRate, N, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
        mul_le_mul_of_nonneg_left hLlog (Nat.cast_nonneg (α:=ℝ) N)

/-- A net with exponentially many cells admits a uniform exponential test budget.
The multiplicative prefactor U can include the number of colors used at the first stage. -/
theorem box_net_budget {d a m n : ℕ} (hd : 0 < d) (ha : 1 ≤ a)
    (hn : n ≤ (2*(period d a m)^9+1)^(2*d+d*d)) {U : ℝ} (hU : 1 ≤ U) :
    (n:ℝ) * (U * Real.exp (-(boxNetRate d + Real.log (4*U) + 1)*((a:ℝ)+m))) < 1/4 := by
  let L := (a:ℝ)+m
  let R := boxNetRate d
  have hL : 1 ≤ L := by
    exact (by exact_mod_cast ha : (1:ℝ) ≤ a).trans (le_add_of_nonneg_right (Nat.cast_nonneg m))
  have hU0 : 0 < U := by linarith
  have hUlog := Real.log_nonneg (show 1 ≤ 4*U by linarith)
  have hLlog : -(Real.log (4*U) + 1)*L < -Real.log (4*U) := by
    have h := mul_le_mul_of_nonneg_left hL (show 0 ≤ Real.log (4*U)+1 by positivity)
    linarith only [h]
  change (n:ℝ)*(U*Real.exp (-(R+Real.log (4*U)+1)*L)) < 1/4
  calc
    _ ≤ Real.exp (R*L)*(U*Real.exp (-(R+Real.log (4*U)+1)*L)) :=
      mul_le_mul_of_nonneg_right (box_card_le_exp hd ha hn) (by positivity)
    _ = U*Real.exp (-(Real.log (4*U)+1)*L) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ < U*Real.exp (-Real.log (4*U)) := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hLlog) hU0
    _ = 1/4 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

/-- Representatives for all admissible short boxes in a single period. -/
theorem exists_stage_net {d a m : ℕ} (hd : 0 < d) :
    ∃ A : Finset (Box d), A.card ≤ (2*(period d a m)^9+1)^(2*d+d*d) ∧
      (∀ c ∈ A, (∀ i, |c.center i| ≤ (period d a m : ℝ)) ∧
        (∀ i, c.side i ≤ (maxSide d a m : ℝ))) ∧
      ∀ b : Box d, (∀ i, |b.center i| ≤ (period d a m : ℝ)) →
        (∀ i, b.side i ≤ (maxSide d a m : ℝ)) →
        ∃ c ∈ A, Box.ParameterClose ((period d a m : ℝ)^8)⁻¹ b c := by
  exact Box.parameters_net_bounded (period_pos hd) (by exact_mod_cast maxSide_le_period (a:=a) (m:=m) hd)

end DenseForests
