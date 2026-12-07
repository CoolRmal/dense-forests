module

public import DenseForests.SpiralCompletion

/-!
# Assembling a spiral from shell counts and small radial moves

The input is a shell decomposition sufficiently far out. The number of
points in a shell cannot exceed its number of available radii. The shell
widths control the displacement and hence the visibility of the result.
-/

@[expose] public section

namespace DenseForests

open Set

/-- The quantitative scale in the visibility bound. -/
noncomputable def visibilityScale (d : ℕ) (ε : ℝ) : ℝ :=
  ε ^ (1 - (d : ℤ)) * Real.log (2 / ε)

theorem visibilityScale_ge_log_two {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) : Real.log 2 ≤ visibilityScale d ε := by
  have hp : 1 ≤ ε ^ (1 - (d : ℤ)) := one_le_zpow_of_nonpos₀ hε hε₁ (by omega)
  have hl : Real.log 2 ≤ Real.log (2 / ε) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hε).mpr (by linarith))
  unfold visibilityScale
  exact hl.trans (le_mul_of_one_le_left ((Real.log_pos (by norm_num)).le.trans hl) hp)

theorem visibilityScale_half_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    visibilityScale d (ε / 2) ≤
      (2 / (2 : ℝ) ^ (1 - (d : ℤ))) * visibilityScale d ε := by
  have hl : Real.log 2 ≤ Real.log (2 / ε) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hε).mpr (by linarith))
  have he : 2 / (ε / 2) = (2 / ε) * 2 := by ring
  have hh : Real.log (2 / (ε / 2)) ≤ 2 * Real.log (2 / ε) := by
    rw [he, Real.log_mul (by positivity : 2 / ε ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    linarith
  unfold visibilityScale
  rw [div_zpow]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)

/-- A displacement bound with a controlled cutoff preserves the entire
logarithmic visibility estimate. -/
theorem logVisibility_of_far_displacement {d : ℕ} (hd : 1 ≤ d)
    {S T : Set (E d)} (hvis : LogVisibility S) {K : ℝ} (hK : 0 ≤ K)
    (hmove : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ R : ℝ, 0 ≤ R ∧ R ≤ K * visibilityScale d ε ∧
        ∀ x ∈ S, R ≤ ‖x‖ → ∃ y ∈ T, dist y x ≤ ε / 2) :
    LogVisibility T := by
  obtain ⟨A, hA, hAv⟩ := hvis
  let B : ℝ := 2 * (K + A * (2 / (2 : ℝ) ^ (1 - (d : ℤ))) + (Real.log 2)⁻¹)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro ε hε hε₁
  obtain ⟨R, hR, hRbound, hlarge⟩ := hmove ε hε hε₁
  have he : 0 < ε / 2 := by positivity
  have he' : ε / 2 ≤ 1 := by linarith
  have hL : 0 < A * visibilityScale d (ε / 2) :=
    mul_pos hA (hlog2.trans_le (visibilityScale_ge_log_two hd he he'))
  have hAv' : Visible S (ε / 2) (A * visibilityScale d (ε / 2)) := by
    simpa only [visibilityScale, mul_assoc] using hAv (ε / 2) he he'
  have hdis : ∀ x ∈ S, R ≤ ‖x‖ → ∃ y ∈ T, dist y x ≤ ε - ε / 2 := by
    intro x hx hxr
    obtain ⟨y, hy, hdy⟩ := hlarge x hx hxr
    exact ⟨y, hy, hdy.trans (by linarith)⟩
  have hva := visible_of_far_displacement hL hR he.le hAv' hdis
  have hel : ε / 2 ≤ (Real.log 2)⁻¹ * visibilityScale d ε := by
    have hl := mul_le_mul_of_nonneg_left (visibilityScale_ge_log_two hd hε hε₁)
      (inv_nonneg.mpr hlog2.le)
    rw [inv_mul_cancel₀ hlog2.ne'] at hl
    exact (by linarith : ε / 2 ≤ 1).trans hl
  have hLEN : 2 * (R + A * visibilityScale d (ε / 2) + ε / 2) ≤
      B * visibilityScale d ε := by
    dsimp only [B]
    nlinarith only [hRbound, hel, mul_le_mul_of_nonneg_left
      (visibilityScale_half_le d hε hε₁) hA.le]
  intro x y hxy
  apply hva x y
  exact hLEN.trans (by simpa only [visibilityScale, mul_assoc] using hxy)

/-- Matching and moving all sufficiently distant points of a forest, then
filling unused radii, produces a separated spiral with the same order
of visibility. -/
theorem spiral_of_radial_shells {d : ℕ} (hd : 2 ≤ d) {F : Set (E d)}
    {ρ : ℝ} (hρ : 0 < ρ) (hF : Separated F ρ) (hvis : LogVisibility F)
    {ι : Type*} {a b : ι → ℝ} (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Ico (a i) (b i)) (Ico (a j) (b j)))
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hcover : ∀ x ∈ F, R₀ ≤ ‖x‖ → ∃ i, x ∈ radialShell (a i) (b i))
    (hfinite : ∀ i, (F ∩ radialShell (a i) (b i)).Finite)
    (hcount : ∀ i, (F ∩ radialShell (a i) (b i)).ncard ≤
      (radialIndices d (a i) (b i)).ncard)
    (hwidth : ∀ i, b i - a i ≤ ρ / 4)
    {K : ℝ} (hK : 0 ≤ K)
    (hdistant : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ R : ℝ, R₀ ≤ R ∧ R ≤ K * visibilityScale d ε ∧
        ∀ i, R ≤ b i → b i - a i ≤ ε / 2) :
    ∃ u : ℕ → E d, (∀ n, ‖u n‖ = 1) ∧
      (∃ γ : ℝ, 0 < γ ∧ Separated (range (fun n ↦ spiralRadius d n • u n)) γ) ∧
      LogVisibility (range (fun n ↦ spiralRadius d n • u n)) := by
  classical
  let S := F ∩ {x | R₀ ≤ ‖x‖}
  have hS : Separated S ρ := fun _ hx _ hy hne ↦ hF hx.1 hy.1 hne
  have hsub : ∀ i, S ∩ radialShell (a i) (b i) ⊆ F ∩ radialShell (a i) (b i) :=
    fun _ _ hx ↦ ⟨hx.1.1, hx.2⟩
  obtain ⟨index, hindex⟩ := match_radial_indices (by omega : 0 < d)
    (fun i ↦ (ha i).le) (fun i ↦ (ha i).le.trans (hab i)) hdisj
    (S := S) (fun x hx ↦ hcover x hx.1 hx.2)
    (fun i ↦ (hfinite i).subset (hsub i))
    (fun i ↦ (ncard_le_ncard (hsub i) (hfinite i)).trans (hcount i))
  obtain ⟨p, hpnorm, hpdist⟩ := relocate_by_matching ha index hindex
  have hpsep : Separated (range p) (ρ - 2 * (ρ / 4)) :=
    separated_image_of_small_displacement hS p (fun x ↦ by
      obtain ⟨i, _, hi⟩ := hpdist x
      exact hi.trans (hwidth i))
  have hp_inj : Function.Injective p := by
    intro x y h
    exact index.injective ((spiralRadius_strictMono (by omega : 0 < d)).injective
      ((hpnorm x).symm.trans ((congrArg norm h).trans (hpnorm y))))
  let eqv : S ≃ range p := Equiv.ofInjective p hp_inj
  let ix : range p ↪ ℕ := eqv.symm.toEmbedding.trans index
  have hix (y : range p) : ‖y.val‖ = spiralRadius d (ix y) := by
    let x := eqv.symm y
    have hx : p x = y.val := congrArg Subtype.val (eqv.apply_symm_apply y)
    change ‖y.val‖ = spiralRadius d (index x)
    exact hx ▸ hpnorm x
  obtain ⟨u, hu, hkeep, γ, hγ, hsep⟩ := complete_spiral hd (by linarith) hpsep ix hix
  refine ⟨u, hu, ⟨γ, hγ, hsep⟩,
    logVisibility_of_far_displacement (by omega) hvis hK ?_⟩
  intro ε hε hε'
  obtain ⟨R, hR, hRscale, hw⟩ := hdistant ε hε hε'
  refine ⟨R, hR₀.trans hR, hRscale, fun x hx hRx ↦ ?_⟩
  let x' : S := ⟨x, hx, hR.trans hRx⟩
  obtain ⟨i, hi, hid⟩ := hpdist x'
  have hib : ‖x‖ < b i := hi.2
  exact ⟨p x', hkeep ⟨x', rfl⟩, hid.trans (hw i (hRx.trans hib.le))⟩

end DenseForests
