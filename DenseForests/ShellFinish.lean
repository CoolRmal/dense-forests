module

public import DenseForests.Counting
public import DenseForests.CoarseScale
public import DenseForests.ShellCounts
public import DenseForests.ShellSummation
public import DenseForests.SpiralDyadic

/-! Extract a uniform bound on the number of limiting centres in all thin
shells, from the simultaneous box and shell tests. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology

namespace DenseForests

/-- Reference width \(j/(2^j)^n\) for a band in dimension \(n+1\). -/
def thinShellWidth (n j : ℕ) : ℝ := (j : ℝ)/((2 : ℝ)^j)^n

/-- The test shell, enlarged in both radial directions by the reference width. -/
def shellTestRegion {n : ℕ} (P : DyadicShellPartition (n+1)) (j : ℕ)
    (i : Fin (P.n j)) : Set (E (n+1)) :=
  shell (P.inner j i - thinShellWidth n j) (P.b j + 2*thinShellWidth n j)

/-- The shell mean normalized by the reference volume \( (2^j)^n h_j = j \). -/
def shellMean {n : ℕ} {ι : Type*} (P : DyadicShellPartition (n+1))
    (c : ℕ → ι → E (n+1)) (j : ℕ) (i : Fin (P.n j)) (m : ℕ) : ℝ :=
  (∫ x in shellTestRegion P j i, euclideanField (c m) (stepSize m) x) / (j : ℝ)

private theorem eventually_initial_shell_sqrt_le {n : ℕ} (hn : 1 ≤ n)
    (P : DyadicShellPartition (n+1)) {ι : Type*} (c : ℕ → ι → E (n+1))
    (q K : ℝ) (hK : 0 ≤ K) (a : ℕ) (ha : 1 ≤ a)
    (hsep : ∀ m i k, i ≠ k → 2*stepSize m ≤ dist (c m i).ofLp (c m k).ofLp)
    (hinit : ∀ B : Box (n+1),
      |Real.sqrt (B.average (euclideanField (c 0) 1)) - Real.sqrt q| ≤ boxStageError K a B 0)
    (hstage : ∀ (m : ℕ) (B : Box (n+1)),
      |Real.sqrt (B.average (euclideanField (c (m+1)) (stepSize (m+1)))) -
        Real.sqrt (B.average (euclideanField (c m) (stepSize m)))| ≤ boxStageError K a B (m+1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in atTop, ∀ i : Fin (P.n j),
      Real.sqrt (shellMean P c j i (j/4)) ≤ M := by
  let A := (Real.sqrt q + K + 4*K*Real.sqrt ((a:ℝ)*stepSize a))^2
  have hA : 0 ≤ A := sq_nonneg _
  let D : ℝ := (n+1 : ℕ)
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨C,hC,hcomp⟩ := euclideanField_shell_compare n
  obtain ⟨C',V,hC',hV,hcover⟩ := integral_shell_le_of_tangent_boxes n
  let M := C*C'*A*2^n*(16+16*D)
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨Real.sqrt M, Real.sqrt_nonneg _, ?_⟩
  have hRlarge : ∀ᶠ j : ℕ in atTop, 16+16*D ≤ (2:ℝ)^j :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop _
  have hd : 2 ≤ n+1 := by omega
  filter_upwards [eventually_ge_atTop (1:ℕ), hRlarge, eventually_tangent_volume_half hn a hV,
    eventually_thin_width_le_stage (d := n+1) hd] with j hj hlarge hvolbig hhs i
  have hj0 : 0 < (j : ℝ) := by exact_mod_cast hj
  let R : ℝ := (2:ℝ)^j
  let h := thinShellWidth n j
  let s := stepSize (j/4)
  let r := P.inner j i - h
  let w := P.b j + 2*h
  let r' := r-2*D*s
  let w' := w+4*D*s
  let t := Real.sqrt (r'*w')
  change 16+16*D ≤ R at hlarge
  have hs : 0 < s := stepSize_pos _
  have hs1 : s ≤ 1 := stepSize_le_one _
  have hR : 0 < R := by unfold R; positivity
  have hh : 0 < h := by unfold h thinShellWidth; positivity
  have hle : h ≤ s := by simpa only [h, thinShellWidth, s, Nat.add_sub_cancel] using hhs
  have hb : h ≤ P.b j := by simpa only [h, thinShellWidth, Nat.add_sub_cancel] using P.lo j hj
  have hb' : P.b j ≤ 2*h := by simpa only [h, thinShellWidth, Nat.add_sub_cancel] using P.hi j hj
  have hinner : R ≤ P.inner j i := (P.bounds hj i).1
  have hinner' : P.inner j i ≤ 2*R := (P.bounds hj i).2.1.trans (P.bounds hj i).2.2
  have hw0 : 0 < w := by unfold w; linarith
  have hw : w ≤ 4*h := by unfold w; linarith
  have hw' : w' ≤ (4+4*D)*s := by
    dsimp only [w']
    nlinarith [hw.trans (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 4))]
  have hsw' : s ≤ w' := by
    have hd' : 1 ≤ D := by
      change (1:ℝ) ≤ ((n+1 : ℕ) : ℝ)
      exact_mod_cast (show 1 ≤ n+1 by omega)
    dsimp only [w']
    nlinarith [mul_nonneg (sub_nonneg.mpr hd') hs.le]
  have hr' : R/2 ≤ r' := by
    unfold r' r
    nlinarith [hle.trans hs1, mul_le_mul_of_nonneg_left hs1 hD.le]
  have hr'0 : 0 < r' := (half_pos hR).trans_le hr'
  have hr'2 : r' ≤ 2*R := by unfold r' r; nlinarith [mul_nonneg hD.le hs.le]
  have hw'0 : 0 < w' := hs.trans_le hsw'
  have hw'r' : w' ≤ r' := by
    have hu : (4+4*D)*s ≤ 4+4*D := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 4+4*D by positivity)
    linarith [hw'.trans hu]
  have hr0 : 0 < r := by
    have hh' : r' ≤ r := by unfold r'; nlinarith [mul_nonneg hD.le hs.le]
    exact hr'0.trans_le hh'
  have hwr : w ≤ r := by unfold r; linarith [hw.trans (by linarith [hle.trans hs1] : 4*h ≤ 4)]
  have hsq : t^2 = r'*w' := Real.sq_sqrt (by positivity)
  have hwt : w' ≤ t := (Real.le_sqrt hw'0.le (by positivity)).mpr
    (by simpa only [pow_two] using mul_le_mul_of_nonneg_right hw'r' hw'0.le)
  have htr : t ≤ r' := (Real.sqrt_le_iff).mpr ⟨hr'0.le, by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hw'r' hr'0.le⟩
  have hvolB {B : Box (n+1)} (hB : B.vol = V*w'*t^n) :
      (((j/4 : ℕ):ℝ)+1)^2 * ((a:ℝ)+(j/4 : ℕ)) ≤ B.vol := by
    refine (hvolbig w' hsw').trans ?_
    rw [hB]
    have ht : Real.sqrt ((R/2)*w') ≤ t :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hr' hw'0.le)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) ht _) (by positivity)
  have hboxes (B : Box (n+1)) (hB : B.vol = V*w'*t^n) (_ : w' ≤ B.width) :
      (∫ x in B.carrier, euclideanField (c (j/4)) s x) ≤ A*B.vol :=
    stage_integral_le_of_big_box c q K hK a ha hinit hstage B (j/4) (hvolB hB)
  have hf := continuous_euclideanField hs (hsep (j/4))
  have hedge := hcover hr'0 hw'0 hwt htr hsq.le hA hf
    (euclideanField_nonneg _ hs.le) hboxes
  have hthin := hcomp hs hr0 hw0.le hwr (hsep (j/4))
  have hcoarse : (∫ x in shell r' w', euclideanField (c (j/4)) s x) ≤
      C'*A*(2*R)^n*((4+4*D)*s) := by
    refine hedge.trans ?_
    gcongr
  have hnorm : R^n*h = (j : ℝ) := by unfold h thinShellWidth R; field_simp
  apply Real.sqrt_le_sqrt
  change (∫ x in shell r w, euclideanField (c (j/4)) s x) / (j:ℝ) ≤ M
  apply (div_le_iff₀ hj0).mpr
  calc
    _ ≤ C*(w/s)*(C'*A*(2*R)^n*((4+4*D)*s)) :=
      hthin.trans (mul_le_mul_of_nonneg_left hcoarse (by positivity))
    _ ≤ C*(4*h/s)*(C'*A*(2*R)^n*((4+4*D)*s)) := by
      gcongr
    _ = M*(R^n*h) := by unfold M; rw [mul_pow]; field_simp; ring
    _ = M*j := by rw [hnorm]

/-- Simultaneous control of the box stages and shell stages bounds the number
of limiting centres in each thin shell of all sufficiently large annuli. -/
theorem shell_counts_of_stages {n : ℕ} (hn : 1 ≤ n) (P : DyadicShellPartition (n+1))
    {ι : Type*} (c : ℕ → ι → E (n+1)) (f : ι → E (n+1))
    (q K : ℝ) (hK : 0 ≤ K) (a : ℕ) (ha : 1 ≤ a)
    (hsep : ∀ m i k, i ≠ k → 2*stepSize m ≤ dist (c m i).ofLp (c m k).ofLp)
    {ρ : ℝ} (hρ : 0 < ρ) (hlimSep : ∀ i k, i ≠ k → ρ ≤ dist (f i) (f k))
    (hinit : ∀ B : Box (n+1),
      |Real.sqrt (B.average (euclideanField (c 0) 1)) - Real.sqrt q| ≤ boxStageError K a B 0)
    (hstage : ∀ (m : ℕ) (B : Box (n+1)),
      |Real.sqrt (B.average (euclideanField (c (m+1)) (stepSize (m+1)))) -
        Real.sqrt (B.average (euclideanField (c m) (stepSize m)))| ≤ boxStageError K a B (m+1))
    (N : ℕ → ℕ) (e : ℕ → ℝ) {L Kₛ : ℝ} (hL : 0 < L) (hKₛ : 0 ≤ Kₛ)
    (hstop : ∀ᶠ j in atTop, j/4 ≤ N j ∧ thinShellWidth n j ≤ L*stepSize (N j) ∧
      ((n+1 : ℕ) : ℝ)*stepSize (N j) + e j ≤ thinShellWidth n j)
    (hclose : ∀ j i, dist (f i) (c (N j) i) ≤ e j)
    (hshell : ∀ᶠ j in atTop, ∀ (i : Fin (P.n j)) (m : ℕ), j/4 < m → m ≤ N j →
      |Real.sqrt (shellMean P c j i m) - Real.sqrt (shellMean P c j i (m-1))| ≤
        Kₛ*Real.sqrt (thinShellWidth n j / max (thinShellWidth n j) (stepSize m))) :
    ∃ (J : ℕ) (C : ℝ), 0 < J ∧ 0 < C ∧ ∀ j ≥ J, ∀ i : Fin (P.n j),
      let A := range f ∩ radialShell (P.inner j i) (P.outer j i)
      A.Finite ∧ (A.ncard : ℝ) ≤ C*j := by
  obtain ⟨M,hM,hfirst⟩ := eventually_initial_shell_sqrt_le hn P c q K hK a ha hsep hinit hstage
  let C := (M + 4*Kₛ*Real.sqrt L)^2+1
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hfirst.and (hstop.and hshell))
  refine ⟨max 1 J,C,by omega,hC,?_⟩
  intro j hj i
  have hjNat : 0 < j := by omega
  have hj0 : 0 < (j : ℝ) := by exact_mod_cast hjNat
  obtain ⟨hfirst', ⟨hN,hsN,hterm⟩, hh⟩ := hJ j ((le_max_right ..).trans hj)
  let W := radialShell (E := E (n+1)) (P.inner j i) (P.outer j i)
  change (range f ∩ W).Finite ∧ ((range f ∩ W).ncard : ℝ) ≤ C*j
  have hW : W ⊆ closedBall (0 : E (n+1)) (P.outer j i) := by
    intro x hx
    simpa only [mem_closedBall, dist_zero_right] using hx.2.le
  have hFw : (f ⁻¹' W).Finite :=
    (finite_preimage_compact_of_separated hρ hlimSep (isCompact_closedBall _ _)).subset
      (preimage_mono hW)
  have hF : (range f ∩ W).Finite := by
    rw [inter_comm, ← image_preimage_eq_inter_range]
    exact hFw.image _
  refine ⟨hF, ?_⟩
  have hthin : 0 ≤ thinShellWidth n j := by unfold thinShellWidth; positivity
  have hmean : shellMean P c j i (N j) ≤ (M + 4*Kₛ*Real.sqrt L)^2 :=
    shell_average_le hL hthin hKₛ hM hN hsN (hfirst' i) (hh i)
  have hrw : P.outer j i = P.inner j i + P.b j := by linarith [P.width i]
  have hcnt : ((range f ∩ W).ncard : ℝ) ≤
      ∫ x in shellTestRegion P j i, euclideanField (c (N j)) (stepSize (N j)) x := by
    rw [show W = radialShell (E := E (n+1)) (P.inner j i) (P.inner j i + P.b j) by
      unfold W; rw [← hrw]]
    exact radialShell_count_le_integral (stepSize_pos _) hρ (hsep (N j))
      hlimSep (hclose j) hterm
  calc
    _ ≤ _ := hcnt
    _ = shellMean P c j i (N j) * j := by
      unfold shellMean
      field_simp
    _ ≤ (M + 4*Kₛ*Real.sqrt L)^2*j := mul_le_mul_of_nonneg_right hmean hj0.le
    _ ≤ _ := by unfold C; nlinarith

end DenseForests
