module

public import DenseForests.CountSandwich
public import DenseForests.BoxAverage
public import DenseForests.Cutoff

/-!
# Box counts from successive stage estimates

Stop at the first resolution at which a tent can fit well inside the shortest side.
The preceding errors form a geometric sum because short sides were clipped.
-/

@[expose] public section

open Filter MeasureTheory Finset Set
open scoped Topology
noncomputable section
namespace DenseForests

variable {d : ℕ}

/-- The allowed increment in square root density at stage m. -/
def boxStageError (K : ℝ) (a : ℕ) (B : Box d) (m : ℕ) : ℝ :=
  K * Real.sqrt (((a : ℝ)+m) / B.effectiveVolume (stepSize m)) +
  K * Real.sqrt (((a : ℝ)+m) * stepSize a * stepSize m ^ 3)

private theorem volume_le_effectiveVolume (B : Box d) (s : ℝ) :
    B.vol ≤ B.effectiveVolume s :=
  Finset.prod_le_prod₀ (fun i _ ↦ (B.pos i).le) (fun _ _ ↦ le_max_left _ _)

private theorem volume_mul_ratio_le_effectiveVolume [NeZero d] (B : Box d) {s : ℝ}
    (hs : 0 < s) : B.vol * (s / B.width) ≤ B.effectiveVolume s := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty B.side
  change B.width = B.side i at heq
  unfold Box.vol Box.effectiveVolume
  rw [heq, ← mul_prod_erase Finset.univ B.side hi,
    ← mul_prod_erase Finset.univ (fun j ↦ max (B.side j) s) hi]
  rw [show B.side i * (∏ j ∈ Finset.univ.erase i, B.side j) * (s / B.side i) =
    s * (∏ j ∈ Finset.univ.erase i, B.side j) by field_simp [(B.pos i).ne']]
  exact mul_le_mul (le_max_right _ _)
    (prod_le_prod₀ (fun j _ ↦ (B.pos j).le) (fun _ _ ↦ le_max_left _ _))
    (prod_nonneg fun j _ ↦ (B.pos j).le) ((B.pos i).le.trans (le_max_left _ _))

private theorem fine_stage_bound [NeZero d] (B : Box d) (a m : ℕ) :
    Real.sqrt (((a:ℝ)+m) / B.effectiveVolume (stepSize m)) ≤
      Real.sqrt (((a:ℝ)+m) / B.vol) * min 1 (Real.sqrt (B.width / stepSize m)) := by
  let V := B.vol
  let W := B.effectiveVolume (stepSize m)
  let s := stepSize m
  let A := ((a:ℝ)+m) / V
  have hV : 0 < V := B.vol_pos
  have hs : 0 < s := stepSize_pos m
  have hW : 0 < W := B.effectiveVolume_pos s
  have hw := B.width_pos
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hVW : V ≤ W := volume_le_effectiveVolume B s
  have hvw : V * (s / B.width) ≤ W := volume_mul_ratio_le_effectiveVolume B hs
  have hright : ((a:ℝ)+m) / W ≤ A * (B.width / s) := by
    dsimp [A]
    apply (div_le_iff₀ hW).mpr
    have he : ((a:ℝ)+m) =
        (((a:ℝ)+m) / V * (B.width / s)) * (V * (s / B.width)) := by
      field_simp
    calc
      _ = _ := he
      _ ≤ _ := mul_le_mul_of_nonneg_left hvw (by positivity)
  change Real.sqrt (((a : ℝ)+m)/W) ≤ Real.sqrt A * min 1 (Real.sqrt (B.width / s))
  rw [min_def]
  split
  · rw [mul_one]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hV hVW)
  · rw [← Real.sqrt_mul hA]
    exact Real.sqrt_le_sqrt hright

private theorem profile_telescoped_budget [NeZero d] {ι : Type*} (c : ℕ → ι → E d)
    (q K : ℝ) (a : ℕ)
    (hinit : ∀ B : Box d,
      |Real.sqrt (B.average (euclideanField (c 0) 1)) - Real.sqrt q| ≤ boxStageError K a B 0)
    (hstage : ∀ (m : ℕ) (B : Box d),
      |Real.sqrt (B.average (euclideanField (c (m+1)) (stepSize (m+1)))) -
        Real.sqrt (B.average (euclideanField (c m) (stepSize m)))| ≤ boxStageError K a B (m+1))
    (B : Box d) (N : ℕ) :
    |Real.sqrt (B.average (euclideanField (c N) (stepSize N))) - Real.sqrt q| ≤
      (∑ m ∈ range (N+1), boxStageError K a B m) := by
  let f : ℕ → ℝ
    | 0 => Real.sqrt q
    | n+1 => Real.sqrt (B.average (euclideanField (c n) (stepSize n)))
  have hinc (m : ℕ) : |f (m+1) - f m| ≤ boxStageError K a B m := by
    cases m with
    | zero => simpa [f, stepSize] using hinit B
    | succ m => exact hstage m B
  exact telescoping hinc (N+1)

theorem profile_sqrt_bound [NeZero d] {ι : Type*} (c : ℕ → ι → E d)
    (q K : ℝ) (hK : 0 ≤ K) (a : ℕ) (ha : 1 ≤ a)
    (hinit : ∀ B : Box d,
      |Real.sqrt (B.average (euclideanField (c 0) 1)) - Real.sqrt q| ≤ boxStageError K a B 0)
    (hstage : ∀ (m : ℕ) (B : Box d),
      |Real.sqrt (B.average (euclideanField (c (m+1)) (stepSize (m+1)))) -
        Real.sqrt (B.average (euclideanField (c m) (stepSize m)))| ≤ boxStageError K a B (m+1))
    (B : Box d) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N → B.width ≤ L * stepSize N) :
    |Real.sqrt (B.average (euclideanField (c N) (stepSize N))) - Real.sqrt q| ≤
      K * (1 + 4 * Real.sqrt L) * Real.sqrt (((a:ℝ)+N) / B.vol) +
      K * (4 * Real.sqrt ((a:ℝ) * stepSize a)) := by
  have hsum := profile_telescoped_budget c q K a hinit hstage B N
  have hfine :
      (∑ m ∈ range (N+1), Real.sqrt (((a:ℝ)+m) / B.effectiveVolume (stepSize m))) ≤
        (1 + 4 * Real.sqrt L) * Real.sqrt (((a:ℝ)+N) / B.vol) := by
    by_cases hn : 0 < N
    · have htmp :
          (∑ m ∈ range (N+1), Real.sqrt (((a:ℝ)+m) / B.effectiveVolume (stepSize m))) ≤
            ∑ m ∈ range (N+1), Real.sqrt (((a:ℝ)+m) / B.vol) *
              min 1 (Real.sqrt (B.width / stepSize m)) :=
        sum_le_sum fun m _ ↦ fine_stage_bound B a m
      refine htmp.trans ((fine_error_sum (by positivity) B.vol_pos B.width_pos hL (hN hn)).trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    · have h0 : N = 0 := by omega
      subst N
      simp only [Nat.zero_add, sum_range_one, Nat.cast_zero, add_zero]
      have hr := Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_left (Nat.cast_nonneg a) B.vol_pos
          (volume_le_effectiveVolume B (stepSize 0)))
      exact hr.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith [Real.sqrt_nonneg L]))
  have hcoarse := coarse_error_sum ha N
  refine hsum.trans ?_
  unfold boxStageError
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hn := add_le_add (mul_le_mul_of_nonneg_left hfine hK) (mul_le_mul_of_nonneg_left hcoarse hK)
  convert hn using 1; ring

theorem euclidean_dist_le_scaled_ofLp (x y : E d) :
    dist x y ≤ ((d : ℝ)+1) * dist x.ofLp y.ofLp := by
  let t := dist x.ofLp y.ofLp
  have ht : 0 ≤ t := dist_nonneg
  rw [EuclideanSpace.dist_eq]
  have hs : 0 ≤ ∑ i : Fin d, dist (x.ofLp i) (y.ofLp i) ^ 2 := by positivity
  have hsq : (∑ i : Fin d, dist (x.ofLp i) (y.ofLp i)^2) ≤ (d:ℝ) * t^2 := by
    calc
      _ ≤ ∑ _ : Fin d, t^2 :=
        sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist x.ofLp y.ofLp i) 2
      _ = _ := by simp
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, hsq.trans ?_⟩
  have hd : (d:ℝ) ≤ ((d:ℝ)+1)^2 := by nlinarith [sq_nonneg (d:ℝ)]
  simpa [mul_pow] using mul_le_mul_of_nonneg_right hd (sq_nonneg t)

private theorem normalized_average_bounds {q ρ u : ℝ} (hq : 0 < q) (hρ : ρ ≤ 1)
    (hu : 0 ≤ u) (he : |Real.sqrt u - Real.sqrt q| ≤ ρ * Real.sqrt q) :
    (1-ρ)^2 * q ≤ u ∧ u ≤ (1+ρ)^2 * q := by
  have h := abs_le.mp he
  have hl : (1-ρ)*Real.sqrt q ≤ Real.sqrt u := by nlinarith only [h.1]
  have hh : Real.sqrt u ≤ (1+ρ)*Real.sqrt q := by nlinarith only [h.2]
  have hlow := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hρ) (Real.sqrt_nonneg q)) hl 2
  have hhigh := pow_le_pow_left₀ (Real.sqrt_nonneg u) hh 2
  simpa only [mul_pow, Real.sq_sqrt hq.le, Real.sq_sqrt hu] using And.intro hlow hhigh


/-- Enough refinement levels, with the stated one-step errors, produce an
unscaled forest of intensity q. The required starting period can be fixed
before the refinement choices are made. -/
theorem box_counts_of_stages [NeZero d] {q K τ : ℝ}
    (hq : 0 < q) (hK : 0 < K) (hτ : 0 < τ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ a : ℕ, A ≤ a →
      ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) (c : ℕ → ι → E d),
        (∀ i j, i ≠ j → 5 ≤ dist (c 0 i).ofLp (c 0 j).ofLp) →
        (∀ n i, dist (c n i).ofLp (c (n+1) i).ofLp ≤ stepSize (n+1)) →
        (∀ B : Box d, |Real.sqrt (B.average (euclideanField (c 0) 1)) - Real.sqrt q| ≤
          boxStageError K a B 0) →
        (∀ m : ℕ, ∀ B : Box d,
          |Real.sqrt (B.average (euclideanField (c (m+1)) (stepSize (m+1)))) -
            Real.sqrt (B.average (euclideanField (c m) (stepSize m)))| ≤ boxStageError K a B (m+1)) →
        ∃ f : ι → E d, Separated (range f) 3 ∧
          (∀ n i, dist (c n i).ofLp (f i).ofLp ≤ stepSize n) ∧
          ∀ B : Box d, C * Real.log (2 + 1 / B.width) ≤ B.vol →
            ∀ S : Set (E d), B.openCarrier ⊆ S → S ⊆ B.carrier →
              |((range f ∩ S).ncard : ℝ) - q * B.vol| ≤ τ * (q * B.vol) := by
  obtain ⟨ρ, hρ, hρsmall, hρlow, hρhigh⟩ := exists_counting_margin d hτ
  have hρ₁ : 0 < 1-ρ := by linarith
  have hρ₂ : 0 < 1+ρ := by linarith
  let L := 8 * ((d : ℝ)+1) / ρ
  have hL : 1 ≤ L := by
    dsimp [L]
    apply (le_div_iff₀ hρ).mpr
    linarith [Nat.cast_nonneg (α := ℝ) d]
  let E0 := ρ * Real.sqrt q / 2
  have hE0 : 0 < E0 := by dsimp [E0]; positivity
  have hLim : Tendsto (fun a : ℕ ↦ K * (4 * Real.sqrt ((a:ℝ) * stepSize a))) atTop (𝓝 0) := by
    simpa using coarse_error_tendsto.const_mul K
  obtain ⟨B0, hB0⟩ := eventually_atTop.mp (hLim.eventually (gt_mem_nhds hE0))
  let A := max 2 B0
  refine ⟨A, le_max_left _ _, fun a ha ↦ ?_⟩
  have ha₂ : 2 ≤ a := (le_max_left 2 B0).trans ha
  have ha₁ : 1 ≤ a := by omega
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha₁
  have hcoarse : K * (4 * Real.sqrt ((a:ℝ) * stepSize a)) ≤ E0 :=
    (hB0 a ((le_max_right 2 B0).trans ha)).le
  obtain ⟨M, hM, hCut⟩ := exists_cutoff hL haR
  let k := K * (1 + 4 * Real.sqrt (4*L))
  let T := E0 / k
  let G := (1-ρ)^d
  have hk : 0 < k := by dsimp [k]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  let C := M / (G*T^2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hCE : G*T^2*C = M := by dsimp [C]; field_simp
  refine ⟨C, hC, fun ι c hsep hstep hinit hstage ↦ ?_⟩
  obtain ⟨f', _, htail⟩ := exists_dyadic_center_limit
    (fun n i ↦ (c n i).ofLp) hstep
  let f (i : ι) : E d := WithLp.toLp 2 (f' i)
  have htail' (n : ℕ) (i : ι) : dist (c n i).ofLp (f i).ofLp ≤ stepSize n := by
    simpa only [f, WithLp.ofLp_toLp, stepSize] using htail n i
  have hsepLim (i j : ι) (hij : i ≠ j) : 3 ≤ dist (f i) (f j) := by
    have tt := separated_of_dist_le hsep
      (fun i ↦ (htail' 0 i).trans (stepSize_le_one 0)) i j hij
    exact (show (3:ℝ) = 5-2*1 by norm_num) ▸ tt.trans (dist_ofLp_le_euclidean_dist _ _)
  have hfsep : Separated (range f) 3 := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
    exact hsepLim i j (fun h ↦ hij (congrArg f h))
  have hsepStage (n : ℕ) (i j : ι) (hij : i ≠ j) :
      2*stepSize n ≤ dist (c n i).ofLp (c n j).ofLp := by
    have hn (i : ι) : dist (c 0 i).ofLp (c n i).ofLp ≤ 1 - stepSize n := by
      rw [dist_comm]
      exact dyadic_centers_dist_origin (fun n i ↦ (c n i).ofLp) hstep n i
    linarith only [separated_of_dist_le hsep hn i j hij]
  refine ⟨f, hfsep, htail', ?_⟩
  intro B hVol S hS₁ hS₂
  obtain ⟨N, hRes, hPrev, hLog⟩ := hCut B.width B.width_pos
  have hm (t : ℝ) (ht : 0 < t) (hlt : 1-ρ ≤ t) (hut : t ≤ 1+ρ) :
      |Real.sqrt ((B.resize t ht).average (euclideanField (c N) (stepSize N))) -
        Real.sqrt q| ≤ ρ * Real.sqrt q := by
    let D := B.resize t ht
    have ht2 : t ≤ 2 := by linarith
    have hwr (hN : 0 < N) : D.width ≤ 4*L*stepSize N := by
      rw [Box.resize_width]
      calc
        _ ≤ 2 * B.width := mul_le_mul_of_nonneg_right ht2 B.width_pos.le
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (hPrev hN) (by norm_num : (0:ℝ) ≤ 2)]
    have hvolDim : D.vol = t^d*B.vol := B.vol_resize t ht
    have hvolD : G * B.vol ≤ D.vol := by
      rw [hvolDim]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ₁.le hlt _) B.vol_pos.le
    have hdiv : ((a:ℝ)+N) / D.vol ≤ T^2 := by
      apply (div_le_iff₀ D.vol_pos).mpr
      calc
        _ ≤ M * Real.log (2 + 1 / B.width) := hLog
        _ ≤ T^2 * (G * B.vol) := by
          have h := mul_le_mul_of_nonneg_left hVol (show 0 ≤ G*T^2 by positivity)
          have heq : (G*T^2) * (C * Real.log (2 + 1 / B.width)) =
              M * Real.log (2 + 1 / B.width) := by rw [← mul_assoc, hCE]
          rw [heq] at h
          linarith only [h]
        _ ≤ _ := mul_le_mul_of_nonneg_left hvolD (sq_nonneg T)
    have hFine : k * Real.sqrt (((a:ℝ)+N) / D.vol) ≤ E0 := by
      calc
        _ ≤ k * T := mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff).mpr ⟨hT.le, hdiv⟩) hk.le
        _ = E0 := by dsimp only [T]; field_simp
    have hL4 : 0 < 4*L := by positivity
    have hraw := profile_sqrt_bound c q K hK.le a ha₁ hinit hstage D hL4 hwr
    exact hraw.trans (by change k * _ + _ ≤ _; dsimp [E0] at hFine hcoarse; linarith only [hFine,hcoarse])
  let lowerB := B.resize (1-ρ) hρ₁
  let upperB := B.resize (1+ρ) hρ₂
  have hh_lower := normalized_average_bounds hq (by linarith : ρ ≤ 1)
    (lowerB.average_nonneg (euclideanField_nonneg _ (stepSize_pos N).le))
    (hm _ hρ₁ le_rfl (by linarith))
  have hh_upper := normalized_average_bounds hq (by linarith : ρ ≤ 1)
    (upperB.average_nonneg (euclideanField_nonneg _ (stepSize_pos N).le))
    (hm _ hρ₂ (by linarith) le_rfl)
  have hd (i : ι) : dist (f i) (c N i) ≤ ((d:ℝ)+1)*stepSize N := by
    rw [dist_comm (f i) (c N i)]
    exact (euclidean_dist_le_scaled_ofLp _ _).trans
      (mul_le_mul_of_nonneg_left (htail' N i) (by positivity))
  have hNear : (d:ℝ)*stepSize N + (((d:ℝ)+1)*stepSize N) < ρ * B.width / 2 := by
    have ht := mul_le_mul_of_nonneg_left hRes hρ.le
    have he : ρ * (L * stepSize N) = 8*((d:ℝ)+1)*stepSize N := by
      dsimp [L]
      field_simp
    rw [he] at ht
    nlinarith only [ht, stepSize_pos N, mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (stepSize_pos N).le]
  have htwo := box_count_sandwich (stepSize_pos N) (by norm_num : (0:ℝ) < 3)
    (hsepStage N) hsepLim hd B hρ₁ (by linarith : 1-ρ ≤ 1) (by linarith : 1 ≤ 1+ρ)
    (by nlinarith only [hNear]) (by nlinarith only [hNear]) hS₁ hS₂
  have hv_lower : lowerB.vol = (1-ρ)^d*B.vol := B.vol_resize _ _
  have hv_upper : upperB.vol = (1+ρ)^d*B.vol := B.vol_resize _ _
  have hlow := (le_div_iff₀ lowerB.vol_pos).mp hh_lower.1
  have hhigh := (div_le_iff₀ upperB.vol_pos).mp hh_upper.2
  have hlowEval : (1-ρ)^(d+2) * (q*B.vol) ≤ ∫ x in lowerB.carrier, euclideanField (c N) (stepSize N) x := by
    calc
      _ = ((1-ρ)^2*q)*lowerB.vol := by rw [hv_lower, pow_add]; ring
      _ ≤ _ := hlow
  have hhighEval : (∫ x in upperB.carrier, euclideanField (c N) (stepSize N) x) ≤
      (1+ρ)^(d+2) * (q*B.vol) := by
    calc
      _ ≤ ((1+ρ)^2*q)*upperB.vol := hhigh
      _ = _ := by rw [hv_upper, pow_add]; ring
  have hL' : (1-τ) * (q*B.vol) ≤ ((range f ∩ S).ncard : ℝ) := calc
    _ ≤ (1-ρ)^(d+2) * (q*B.vol) := mul_le_mul_of_nonneg_right hρlow (mul_nonneg hq.le B.vol_pos.le)
    _ ≤ _ := hlowEval.trans htwo.1
  have hH' : ((range f ∩ S).ncard : ℝ) ≤ (1+τ) * (q*B.vol) := calc
    _ ≤ (1+ρ)^(d+2) * (q*B.vol) := htwo.2.trans hhighEval
    _ ≤ _ := mul_le_mul_of_nonneg_right hρhigh (mul_nonneg hq.le B.vol_pos.le)
  rw [abs_le]
  constructor <;> nlinarith only [hL', hH']


/-- A box with volume above the cubic-in-stage threshold has uniformly bounded
mean, even when the current scale is much finer than every side. -/
theorem stage_integral_le_of_big_box [NeZero d] {ι : Type*} (c : ℕ → ι → E d)
    (q K : ℝ) (hK : 0 ≤ K) (a : ℕ) (ha : 1 ≤ a)
    (hinit : ∀ B : Box d,
      |Real.sqrt (B.average (euclideanField (c 0) 1)) - Real.sqrt q| ≤ boxStageError K a B 0)
    (hstage : ∀ (m : ℕ) (B : Box d),
      |Real.sqrt (B.average (euclideanField (c (m+1)) (stepSize (m+1)))) -
        Real.sqrt (B.average (euclideanField (c m) (stepSize m)))| ≤ boxStageError K a B (m+1))
    (B : Box d) (N : ℕ) (hVol : ((N:ℝ)+1)^2 * ((a:ℝ)+N) ≤ B.vol) :
    (∫ x in B.carrier, euclideanField (c N) (stepSize N) x) ≤
      (Real.sqrt q + K + 4 * K * Real.sqrt ((a:ℝ)*stepSize a))^2 * B.vol := by
  let G := euclideanField (c N) (stepSize N)
  let Z := (N:ℝ)+1
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hsum := profile_telescoped_budget c q K a hinit hstage B N
  have hsumF : (∑ m ∈ range (N+1),
      Real.sqrt (((a:ℝ)+m) / B.effectiveVolume (stepSize m))) ≤ 1 := by
    calc
      _ ≤ ∑ _m ∈ range (N+1), Z⁻¹ := by
        apply sum_le_sum
        intro m hm
        have hmN : (m:ℝ) ≤ N := by exact_mod_cast (Nat.lt_succ_iff.mp (mem_range.mp hm))
        apply (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
        rw [inv_pow, ← one_div]
        apply (div_le_div_iff₀ (B.effectiveVolume_pos _) (sq_pos_of_pos hZ)).mpr
        rw [one_mul]
        calc
          _ ≤ Z^2 * ((a:ℝ)+N) := by rw [mul_comm]; gcongr
          _ ≤ B.effectiveVolume (stepSize m) :=
            hVol.trans (volume_le_effectiveVolume B (stepSize m))
      _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
        exact mul_inv_cancel₀ hZ.ne'
  have hsumC := coarse_error_sum ha N
  have hsz : Real.sqrt (B.average G) ≤ Real.sqrt q + K + 4*K*Real.sqrt ((a:ℝ)*stepSize a) := by
    have hh := (le_abs_self _).trans hsum
    unfold boxStageError at hh
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hh
    change Real.sqrt (B.average G) - Real.sqrt q ≤ _ at hh
    nlinarith only [hh, mul_le_mul_of_nonneg_left hsumF hK, mul_le_mul_of_nonneg_left hsumC hK]
  have hnp := B.average_nonneg (euclideanField_nonneg (c N) (stepSize_pos N).le)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsz 2
  rw [Real.sq_sqrt hnp, Box.average] at hsq
  exact (div_le_iff₀ B.vol_pos).mp hsq

end DenseForests
