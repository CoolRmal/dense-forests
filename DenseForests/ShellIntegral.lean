module

public import DenseForests.CountSandwich
public import DenseForests.ShellCover

/-! Integral estimates for using spherical shells as refinement tests. -/

@[expose] public section

noncomputable section
open MeasureTheory Finset Set
open scoped ENNReal BigOperators

namespace DenseForests

theorem shell_bounded {d : ℕ} (R h : ℝ) : Bornology.IsBounded (shell (d := d) R h) :=
  (Metric.isBounded_closedBall (x := (0 : E d)) (r := R+h)).subset
    fun _ hx ↦ by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2

private def shellMassConstant (n : ℕ) : ℝ := 8 * ((n+1 : ℕ) : ℝ)^2 * 2^n

private theorem tent_shell_mass_aux {n : ℕ} {s R h : ℝ} (hs : 0 < s) (hR : 0 < R) (hh : 0 ≤ h)
    (hl : h ≤ R) (c : E (n+1)) :
    (∫ x in shell R h, tentAt s c x) ≤ shellMassConstant n * (h/s) := by
  let U := shell R h ∩ shellCube c s
  have hU : MeasurableSet U :=
    (isClosed_shell R h).measurableSet.inter (isClosed_shellCube c s).measurableSet
  have hshell : MeasurableSet (shell (d := n+1) R h) := (isClosed_shell R h).measurableSet
  have hsum : (∫ x in shell R h, tentAt s c x) = ∫ x in U, tentAt s c x := by
    rw [← integral_indicator hshell, ← integral_indicator hU]
    congr 1
    ext x
    by_cases hx : x ∈ shell R h
    · by_cases hc : x ∈ shellCube c s
      · simp [U, hx, hc]
      · have hz : tentAt s c x = 0 := by
          change ¬ ∀ i, |x i - c i| ≤ s at hc
          push Not at hc
          obtain ⟨i, hi⟩ := hc
          exact productTent_eq_zero hs ⟨i, hi.le⟩
        simp [U, hx, hc, hz]
    · simp [U, hx]
  have hm : volume U ≤ ENNReal.ofReal (8 * ((n+1 : ℕ) : ℝ)^2 * h) * ENNReal.ofReal (2*s)^n :=
    volume_shell_inter_shellCube hR hh hl c
  have htmp : ENNReal.ofReal (8 * ((n+1 : ℕ) : ℝ)^2 * h) * ENNReal.ofReal (2*s)^n ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hUFin : volume U ≠ ∞ := ne_top_of_le_ne_top htmp hm
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hUFin⟩
  have hm' := ENNReal.toReal_mono htmp hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity [hh]),
    ENNReal.toReal_ofReal (by positivity [hs])] at hm'
  calc
    _ = ∫ x in U, tentAt s c x := hsum
    _ ≤ ∫ _x in U, s⁻¹^(n+1) :=
      integral_mono (integrable_tentAt hs c).integrableOn (integrable_const _)
        (fun x ↦ tentAt_le hs.le c x)
    _ = s⁻¹^(n+1) * volume.real U := by simp [mul_comm]
    _ ≤ s⁻¹^(n+1) * ((8 * ((n+1 : ℕ) : ℝ)^2 * h) * (2*s)^n) :=
      mul_le_mul_of_nonneg_left hm' (by positivity)
    _ = _ := by
      unfold shellMassConstant
      rw [mul_pow, pow_succ, inv_pow]
      field_simp

/-- A tent's mass in a thin shell is at most one, and gains a factor h/s
when the shell is thinner than the scale of the tent. -/
theorem tent_shell_mass_bound (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {s R h : ℝ}, 0 < s → 0 < R → 0 ≤ h → h ≤ R →
      ∀ c : E (n+1), (∫ x in shell R h, tentAt s c x) ≤ min 1 (K * (h/s)) := by
  refine ⟨shellMassConstant n, by unfold shellMassConstant; positivity, ?_⟩
  intro s R h hs hR hh hl c
  refine le_min ?_ (tent_shell_mass_aux hs hR hh hl c)
  rw [← integral_tentAt hs c]
  exact setIntegral_le_integral (integrable_tentAt hs c) (.of_forall (tentAt_nonneg hs.le c))

/-- A bound suitable for the single-shell tests with reference volume
\(R^n h\). Widening the shell by a fixed factor changes only the constant. -/
theorem tent_shell_average_bound (n : ℕ) {Q : ℝ} (_hQ : 1 ≤ Q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {s r w R h : ℝ}, 0 < s → 0 < r → 0 ≤ w → w ≤ r →
      0 < R → 0 < h → w ≤ Q * h →
      ∀ c : E (n+1),
        (∫ x in shell r w, tentAt s c x) / (R^n*h) ≤ K / (R^n * max h s) := by
  obtain ⟨C,hC,hCbound⟩ := tent_shell_mass_bound n
  let K := max 1 (C*Q)
  refine ⟨K, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro s r w R h hs hr hw hwr hR hh hwQ c
  have ht := hCbound hs hr hw hwr c
  have hR0 : 0 < R^n := pow_pos hR _
  by_cases hsh : s ≤ h
  · rw [max_eq_left hsh]
    exact div_le_div_of_nonneg_right ((ht.trans (min_le_left _ _)).trans (le_max_left _ _))
      (mul_nonneg hR0.le hh.le)
  · rw [max_eq_right (le_of_not_ge hsh)]
    have hb := (ht.trans (min_le_right _ _))
    have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hwQ hs.le) hC.le
    have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 (C*Q)) (by positivity : 0 ≤ h/s)
    have h3 : C * ((Q*h)/s) = (C*Q) * (h/s) := by ring
    rw [h3] at h1
    calc
      _ ≤ (K * (h/s)) / (R^n*h) :=
        div_le_div_of_nonneg_right (hb.trans (h1.trans h2)) (by positivity)
      _ = _ := by field_simp

private theorem tent_shell_compare {n : ℕ} {s R h : ℝ} (hs : 0 < s)
    (hR : 0 < R) (hh : 0 ≤ h) (hl : h ≤ R) (z : E (n+1)) :
    (∫ x in shell R h, tentAt s z x) ≤ shellMassConstant n * (h/s) *
      ∫ x in shell (R - 2 * ((n+1 : ℕ) : ℝ)*s) (h + 4 * ((n+1 : ℕ) : ℝ)*s), tentAt s z x := by
  by_cases hx : ∃ x ∈ shell R h, tentAt s z x ≠ 0
  · obtain ⟨x, hx, hxt⟩ := hx
    have hdx : dist x z ≤ ((n+1 : ℕ) : ℝ)*s :=
      le_of_not_gt (fun h ↦ hxt (tentAt_eq_zero hs h))
    have hall (y : E (n+1))
        (hy : y ∉ shell (R - 2 * ((n+1 : ℕ) : ℝ)*s) (h + 4 * ((n+1 : ℕ) : ℝ)*s)) :
        tentAt s z y = 0 := by
      by_contra ht
      apply hy
      have hdy : dist y z ≤ ((n+1 : ℕ) : ℝ)*s :=
        le_of_not_gt (fun h ↦ ht (tentAt_eq_zero hs h))
      have hD := (abs_norm_sub_norm_le y x).trans (dist_triangle_right y x z)
      have hD' := abs_le.mp (hD.trans (add_le_add hdy hdx))
      exact ⟨by linarith [hx.1, hD'.1], by linarith [hx.2, hD'.2]⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hall, integral_tentAt hs z, mul_one]
    exact tent_shell_mass_aux hs hR hh hl z
  · have hz : (∫ x in shell R h, tentAt s z x) = 0 := by
      calc
        _ = ∫ _x : E (n+1) in shell R h, (0:ℝ) :=
          setIntegral_congr_fun (isClosed_shell R h).measurableSet
            fun x hx' ↦ not_not.mp (fun hh ↦ hx ⟨x, hx', hh⟩)
        _ = 0 := by simp
    rw [hz]
    refine mul_nonneg (by unfold shellMassConstant; positivity [hh]) ?_
    exact integral_nonneg fun x ↦ tentAt_nonneg hs.le z x

/-- Estimate the initial mean on a thin shell by inflating it by twice
the diameter of a single support cube. -/
theorem euclideanField_shell_compare (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type*} {c : ι → E (n+1)} {s R h : ℝ}, 0 < s → 0 < R →
      0 ≤ h → h ≤ R → (∀ i j, i ≠ j → 2*s ≤ dist (c i).ofLp (c j).ofLp) →
      (∫ x in shell R h, euclideanField c s x) ≤ K * (h/s) *
        ∫ x in shell (R - 2 * ((n+1 : ℕ) : ℝ)*s) (h + 4 * ((n+1 : ℕ) : ℝ)*s),
          euclideanField c s x := by
  refine ⟨shellMassConstant n, by unfold shellMassConstant; positivity, ?_⟩
  intro ι c s R h hs hR hh hl hsep
  let W : Set (E (n+1)) := shell (R - 2 * ((n+1 : ℕ) : ℝ)*s) (h + 4 * ((n+1 : ℕ) : ℝ)*s)
  have hW : MeasurableSet W := (isClosed_shell _ _).measurableSet
  obtain ⟨S,hS⟩ := exists_finite_euclideanField_indices hs hsep (U := W) (shell_bounded _ _)
  have hSub : shell R h ⊆ W := by
    intro x hx
    have hc : 0 ≤ ((n+1 : ℕ) : ℝ)*s := by positivity
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  change (∫ x in shell R h, euclideanField c s x) ≤ _ * ∫ x in W, euclideanField c s x
  rw [integral_euclideanField_finset hs (isClosed_shell R h).measurableSet S
    (fun x hx ↦ hS x (hSub hx)), integral_euclideanField_finset hs hW S hS, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ tent_shell_compare hs hR hh hl (c i)

/-- A uniform bound on the average over the tangent boxes bounds the
mass of the shell by a constant times the product of the bound and the
coarse shell volume \(R^n h\). -/
theorem integral_shell_le_of_tangent_boxes (n : ℕ) :
    ∃ K V : ℝ, 0 < K ∧ 0 < V ∧ ∀ {R h t A : ℝ} {f : E (n+1) → ℝ},
      0 < R → 0 < h → h ≤ t → t ≤ R → t^2 ≤ R*h → 0 ≤ A → Continuous f →
      (∀ x, 0 ≤ f x) →
      (∀ B : Box (n+1), B.vol = V*h*t^n → h ≤ B.width →
        (∫ x in B.carrier, f x) ≤ A * B.vol) →
      (∫ x in shell R h, f x) ≤ K * A * R^n * h := by
  classical
  obtain ⟨K,V,hK,hV,hbox⟩ := exists_shell_box_cover n
  refine ⟨K*V,V,mul_pos hK hV,hV,?_⟩
  intro R h t A f hR hh ht1 ht2 hts hA hf hfn htest
  have ht := hh.trans_le ht1
  obtain ⟨S,hcov,hcnt,hvol⟩ := hbox hR hh ht1 ht2 hts
  have hm : MeasurableSet (shell (d := n+1) R h) := (isClosed_shell R h).measurableSet
  have hcompact : IsCompact (shell (d := n+1) R h) :=
    (isCompact_closedBall (0 : E (n+1)) (R+h)).of_isClosed_subset (isClosed_shell R h)
      (fun _ hx ↦ by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2)
  have hsmallInt : Integrable ((shell R h).indicator f) :=
    (integrable_indicator_iff hm).mpr (hf.continuousOn.integrableOn_compact hcompact)
  have hboxInt (B : Box (n+1)) : Integrable (B.carrier.indicator f) :=
    (integrable_indicator_iff B.isClosed_carrier.measurableSet).mpr
      (hf.continuousOn.integrableOn_compact B.isCompact_carrier)
  have hsum (x : E (n+1)) : (shell R h).indicator f x ≤ ∑ B ∈ S, B.carrier.indicator f x := by
    have hpos (B : Box (n+1)) : 0 ≤ B.carrier.indicator f x :=
      Set.indicator_nonneg (fun y _ ↦ hfn y) x
    by_cases hx : x ∈ shell R h
    · obtain ⟨B,hB⟩ := Set.mem_iUnion.mp (hcov hx)
      obtain ⟨hm,hxb⟩ := Set.mem_iUnion.mp hB
      rw [Set.indicator_of_mem hx, ← Set.indicator_of_mem (f := f) hxb]
      exact Finset.single_le_sum (f := fun B ↦ B.carrier.indicator f x) (fun B _ ↦ hpos B) hm
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg fun B _ ↦ hpos B
  calc
    _ = ∫ x, (shell R h).indicator f x := (integral_indicator hm).symm
    _ ≤ ∫ x, ∑ B ∈ S, B.carrier.indicator f x :=
      integral_mono hsmallInt (integrable_finsetSum S (fun B _ ↦ hboxInt B)) hsum
    _ = ∑ B ∈ S, ∫ x in B.carrier, f x := by
      rw [integral_finsetSum S (fun B _ ↦ hboxInt B)]
      simp_rw [integral_indicator (Box.isClosed_carrier _).measurableSet]
    _ ≤ ∑ _B ∈ S, A * (V*h*t^n) := Finset.sum_le_sum fun B hB ↦
      (htest B (hvol B hB).1 (hvol B hB).2).trans_eq (congrArg (A * ·) (hvol B hB).1)
    _ = (S.card : ℝ) * (A * (V*h*t^n)) := by simp [nsmul_eq_mul]
    _ ≤ K * (R/t)^n * (A * (V*h*t^n)) := mul_le_mul_of_nonneg_right hcnt (by positivity)
    _ = _ := by rw [div_pow]; field_simp

end DenseForests
