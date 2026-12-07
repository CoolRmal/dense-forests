module

public import DenseForests.ShellFinish
public import DenseForests.ShellTest
public import DenseForests.MainBox

/-!
# A uniformly discrete spiral with logarithmic visibility

Run the box and shell tests together and apply the dyadic shell matching
to the resulting limiting forest.
-/

@[expose] public section

namespace DenseForests

open Set Filter MeasureTheory Thinning

noncomputable section

private def scheduledTests {d : ℕ} (hd : 2 ≤ d) (P : DyadicShellPartition d)
    (S : ShellSchedule d) {K E₀ : ℝ} (hK : 0 < K)
    (hbound : ∀ {m : ℕ} (t : S.Label P m) (z : E d),
      (∫ x in S.region P t, tentAt (stepSize m) z x) / (S.volume P t) ≤
        ShellSchedule.cap (d := d) K m t.1.val)
    (hbudget : ∀ m : ℕ, ∑ t : S.Label P m,
      2 * Real.exp (-(ShellSchedule.tolerance (d := d) K E₀ m t.1.val)^2 /
        ShellSchedule.cap (d := d) K m t.1.val) < 1/4) (a m : ℕ) :
    ExtraTests d a m := by
  classical
  refine ⟨S.Label P m, inferInstance, S.region P, S.volume P,
    (fun t ↦ ShellSchedule.cap (d := d) K m t.1.val),
    (fun t ↦ ShellSchedule.tolerance (d := d) K E₀ m t.1.val),
    S.measurable_region P, S.bounded_region P, fun t ↦ S.region_diameter P a t hd,
    (fun t ↦ ShellSchedule.cap_pos hK m t.1.val),
    (fun _ ↦ Real.sqrt_nonneg _), S.volume_pos P,
    (fun t z ↦ hbound t z), ?_⟩
  simpa only [neg_div] using (hbudget m).le.trans (show (1/4 : ℝ) ≤ 1/2 by norm_num)

private theorem logVisibility_of_intensity {d : ℕ} [NeZero d] {F : Set (E d)} {q C τ : ℝ}
    (hq : 0 < q) (hq₁ : q ≤ 1) (hC : 0 < C) (hτ : τ < 1)
    (hbox : ∀ B : Box d, C * Real.log (2 + 1 / B.width) ≤ B.vol →
      |((F ∩ B.carrier).ncard : ℝ) - q * B.vol| ≤ τ * (q * B.vol)) :
    LogVisibility F := by
  let t : ℝ := q ^ (1 / (d : ℝ))
  let G : Set (E d) := ((t • ·) : E d → E d) '' F
  have ht : 0 < t := Real.rpow_pos_of_pos hq _
  have ht₁ : t ≤ 1 := Real.rpow_le_one hq.le hq₁ (by positivity)
  have htq : t ^ d = q := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    rw [div_mul_cancel₀ (1 : ℝ) (by exact_mod_cast (NeZero.ne d)), Real.rpow_one]
  have htinv : 0 < t⁻¹ := inv_pos.mpr ht
  have hinv₁ : 1 ≤ t⁻¹ := (one_le_inv₀ ht).2 ht₁
  have hG : LogVisibility G := by
    apply logVisibility_of_boxCount hC hτ
    intro B hB
    let P := B.scale t⁻¹ htinv
    have hPB : P.scale t ht = B := by
      dsimp only [P]
      rw [B.scale_scale]
      simp [mul_inv_cancel₀ ht.ne']
    have hvol : q * P.vol = B.vol := by rw [← htq, ← P.vol_scale t ht, hPB]
    have hW : B.width ≤ P.width := by
      dsimp only [P]
      rw [B.scale_width]
      exact le_mul_of_one_le_left B.width_pos.le hinv₁
    have hL : C * Real.log (2 + 1 / P.width) ≤ C * Real.log (2 + 1 / B.width) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.log_le_log (by have hp := P.width_pos; positivity)
      gcongr
      exact B.width_pos
    have hsmall := hbox P (hL.trans (hB.trans (hvol ▸ mul_le_of_le_one_left P.vol_pos.le hq₁)))
    have hc := P.ncard_inter_scale ht F
    rw [hPB] at hc
    rw [hvol] at hsmall
    simpa only [G, hc] using hsmall
  have hback : ((t⁻¹ • ·) : E d → E d) '' G = F := by
    rw [show G = ((t • ·) : E d → E d) '' F from rfl, Set.image_image]
    simp only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul,
      Set.image_id']
  rw [← hback]
  exact logVisibility_smul hG hinv₁

set_option maxHeartbeats 400000 in
private theorem spiral_of_scheduled_profiles {n : ℕ} (hn : 1 ≤ n)
    (P : DyadicShellPartition (n+1)) (S : ShellSchedule (n+1)) {ι : Type*}
    (c : ℕ → ι → E (n+1)) (f : ι → E (n+1)) {q K : ℝ} (hK : 0 ≤ K) {a : ℕ}
    (ha : 1 ≤ a)
    (hsep : ∀ m i k, i ≠ k → 2*stepSize m ≤ dist (c m i).ofLp (c m k).ofLp)
    {ρ : ℝ} (hρ : 0 < ρ) (hlimSep : ∀ i k, i ≠ k → ρ ≤ dist (f i) (f k))
    (hinit : ∀ B : Box (n+1),
      |Real.sqrt (B.average (euclideanField (c 0) 1)) - Real.sqrt q| ≤ boxStageError K a B 0)
    (hstage : ∀ (m : ℕ) (B : Box (n+1)),
      |Real.sqrt (B.average (euclideanField (c (m+1)) (stepSize (m+1)))) -
        Real.sqrt (B.average (euclideanField (c m) (stepSize m)))| ≤ boxStageError K a B (m+1))
    (hclose : ∀ m i, dist (f i).ofLp (c m i).ofLp ≤ stepSize m)
    (hvis : LogVisibility (range f)) {K' E₀ : ℝ} (hK' : 0 ≤ K') (hE₀ : 0 ≤ E₀)
    (hshell : ∀ j ≥ S.start, ∀ (i : Fin (P.n j)) (m : ℕ), j/4 < m → m ≤ S.stop j →
      |Real.sqrt (shellMean P c j i m) - Real.sqrt (shellMean P c j i (m-1))| ≤
        ShellSchedule.tolerance (d := n+1) K' E₀ m j) :
    ∃ (u : ℕ → E (n+1)) (r : ℝ), (∀ k, ‖u k‖ = 1) ∧ 0 < r ∧
      let F := Set.range fun k : ℕ ↦ ((k + 1 : ℝ) ^ (1 / ((n+1 : ℕ) : ℝ))) • u k
      Separated F r ∧ LogVisibility F := by
  let e (j : ℕ) := (((n+1 : ℕ) : ℝ)+1) * stepSize (S.stop j)
  have hstop : ∀ᶠ j in atTop, j/4 ≤ S.stop j ∧
      thinShellWidth n j ≤ (16 * ((n+1 : ℕ) : ℝ)) * stepSize (S.stop j) ∧
      ((n+1 : ℕ) : ℝ) * stepSize (S.stop j) + e j ≤ thinShellWidth n j := by
    filter_upwards [eventually_ge_atTop S.start] with j hj
    refine ⟨(S.active j hj).le, ?_, ?_⟩
    · simpa [thinShellWidth, shellWidth] using S.fine j hj
    · have hf : (8 * ((n+1 : ℕ) : ℝ)) * stepSize (S.stop j) ≤ thinShellWidth n j := by
        simpa [thinShellWidth, shellWidth] using S.final j hj
      have hnm : (1 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ n+1 by omega)
      have hs := stepSize_pos (S.stop j)
      have ht := mul_le_mul_of_nonneg_right hnm hs.le
      dsimp only [e]
      nlinarith only [hf, ht, hs]
  have hclose' : ∀ j i, dist (f i) (c (S.stop j) i) ≤ e j := by
    intro j i
    exact (euclidean_dist_le_scaled_ofLp _ _).trans
      (mul_le_mul_of_nonneg_left (hclose _ _) (by positivity))
  have hshell' : ∀ᶠ j in atTop, ∀ (i : Fin (P.n j)) (m : ℕ), j/4 < m → m ≤ S.stop j →
      |Real.sqrt (shellMean P c j i m) - Real.sqrt (shellMean P c j i (m-1))| ≤
        Real.sqrt (E₀*K') * Real.sqrt (thinShellWidth n j / max (thinShellWidth n j) (stepSize m)) := by
    filter_upwards [eventually_ge_atTop S.start] with j hj i m hm hml
    simpa [ShellSchedule.tolerance_eq hK' hE₀, thinShellWidth, shellWidth] using
      hshell j hj i m hm hml
  obtain ⟨J, C, hJ, hC, hcounts⟩ := shell_counts_of_stages hn P c f q K hK a ha hsep
    hρ hlimSep hinit hstage S.stop e (by positivity) (Real.sqrt_nonneg _) hstop hclose' hshell'
  have hsepF : Separated (range f) ρ := by
    rintro x ⟨i, rfl⟩ y ⟨k, rfl⟩ hne
    exact hlimSep i k (fun h ↦ hne (congrArg f h))
  obtain ⟨u, hu, ⟨r, hr, hsepu⟩, hlogu⟩ :=
    spiral_of_dyadic_shell_counts (by omega : 2 ≤ n+1) hρ hsepF hvis P hJ hC.le hcounts
  exact ⟨u, r, hu, hr, hsepu, hlogu⟩

set_option maxHeartbeats 400000 in
/-- The simultaneous tests give a spiral with one point at each prescribed radius. -/
theorem exists_spiral_forest_proof (d : ℕ) (hd : 2 ≤ d) :
    ∃ (u : ℕ → E d) (r : ℝ), (∀ n, ‖u n‖ = 1) ∧ 0 < r ∧
      let F := Set.range fun n : ℕ ↦ ((n + 1 : ℝ) ^ (1 / (d : ℝ))) • u n
      Separated F r ∧ LogVisibility F := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let _ : NeZero (n+1) := ⟨by omega⟩
  have hn : 1 ≤ n := by omega
  obtain ⟨P⟩ := dyadicShellPartition_nonempty (by omega : 0 < n+1)
  obtain ⟨S⟩ := shellSchedule_nonempty hd
  obtain ⟨K', hK', hbound⟩ := ShellSchedule.exists_cap_constant hd
  obtain ⟨E₀, hE₀, hbudget⟩ := ShellSchedule.exists_test_rate (n+1)
  obtain ⟨K, hK, a, ha, hrun⟩ := exists_forest_with_tests hd (show 0 < (1/2 : ℝ) by norm_num)
  let T (m : ℕ) : ExtraTests (n+1) a (m+1) :=
    scheduledTests hd P S hK' (hbound S P) (fun m ↦ hbudget S P m hK') a (m+1)
  obtain ⟨C, hC, hchoose⟩ := hrun a le_rfl
  obtain ⟨R⟩ := hchoose T
  have hvis : LogVisibility (range R.limit) :=
    logVisibility_of_intensity (initialDensity_pos _) (initialDensity_le_one _) hC (by norm_num)
      (fun B hB ↦ R.count B hB B.carrier B.openCarrier_subset_carrier Subset.rfl)
  apply spiral_of_scheduled_profiles hn P S R.center R.limit hK.le (by omega) R.stage_sep
    (show 0 < (3 : ℝ) by norm_num)
    (fun i j hij ↦ (R.limit_pairwise i j hij).trans (dist_ofLp_le_euclidean_dist _ _))
    R.initial R.stage_box (fun m i ↦ by rw [dist_comm]; exact R.close m i) hvis hK'.le hE₀.le
  intro j hj i m hm hm'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simpa only [T, scheduledTests, shellMean, shellTestRegion, thinShellWidth,
    ShellSchedule.region, ShellSchedule.widened, ShellSchedule.volume, shellRefVolume_eq,
    shellWidth, Nat.succ_sub_one, regionAverage, ShellSchedule.label] using
    R.stage_extra k (S.label P hj hm hm' i)

end

end DenseForests
