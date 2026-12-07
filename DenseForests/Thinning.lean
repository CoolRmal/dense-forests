module

public import DenseForests.Sampling
public import DenseForests.Aggregation
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # A separated random periodic pattern at the initial scale -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ProbabilityTheory ENNReal Classical

namespace DenseForests.Thinning

abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Residue (d P : ℕ) := Fin d → ZMod P
abbrev Offset (d : ℕ) := Fin d → Fin 9

def residue {d : ℕ} (P : ℕ) (z : Site d) : Residue d P := fun i ↦ (z i : ZMod P)

def offset {d : ℕ} (a : Offset d) : Site d := fun i ↦ (a i).val - (4 : ℤ)

def middle (d : ℕ) : Offset d := fun _ ↦ 4

def color {d : ℕ} (z : Site d) : Residue d 10 := residue 10 z

theorem offset_bounds {d : ℕ} (a : Offset d) (i : Fin d) :
    -4 ≤ offset a i ∧ offset a i ≤ 4 := by
  unfold offset
  have := (a i).isLt
  omega

theorem offset_middle (d : ℕ) : offset (middle d) = 0 := by
  ext i
  norm_num [middle, offset]

theorem offset_injective (d : ℕ) : Function.Injective (@offset d) := by
  intro a b h
  ext i
  have hi := congrFun h i
  simp only [offset] at hi
  omega

theorem offset_surjective_radius {d : ℕ} (x : Site d)
    (hx : ∀ i, |x i| ≤ 4) : ∃ a : Offset d, offset a = x := by
  let a (i : Fin d) : Fin 9 :=
    ⟨(x i + 4).toNat, by have := abs_le.mp (hx i); omega⟩
  refine ⟨a, ?_⟩
  ext i
  simp only [offset, a]
  have := abs_le.mp (hx i)
  omega

private theorem small_dvd_eq_zero {a b : ℤ} (hb : 0 ≤ b) (h : b ∣ a)
    (hs : |a| < b) : a = 0 := by
  obtain ⟨n,rfl⟩ := h
  by_contra! h
  have hn : 1 ≤ |n| := by
    have : n ≠ 0 := fun hn ↦ h (by simp [hn])
    have := abs_pos.mpr this
    omega
  rw [abs_mul, abs_of_nonneg hb] at hs
  nlinarith

@[simp] theorem residue_add_period {d P : ℕ} (z u : Site d) :
    residue P (z + (P : ℤ) • u) = residue P z := by
  ext i
  change ((z i + (P : ℤ) * u i : ℤ) : ZMod P) = (z i : ZMod P)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]

/-- Within a region of diameter less than one period, equality of residues
implies equality of sites. -/
theorem residue_inj_of_dist_lt {d P : ℕ} {z w : Site d}
    (hd : dist (fun i ↦ (z i : ℝ)) (fun i ↦ (w i : ℝ)) < P)
    (hr : residue P z = residue P w) : z = w := by
  ext i
  have hi := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ P).mp (congrFun hr i)
  have hd' : |(w i : ℝ) - (z i : ℝ)| < P := by
    rw [abs_sub_comm, ← Real.dist_eq]
    exact (dist_le_pi_dist _ _ i).trans_lt hd
  have hs : |w i - z i| < (P : ℤ) := by exact_mod_cast hd'
  exact (sub_eq_zero.mp (small_dvd_eq_zero (by positivity) hi hs)).symm

/-- The neighborhood of a site in the replicated periodic cell. -/
def neighbor {d : ℕ} (P : ℕ) (z : Site d) (a : Offset d) : Residue d P :=
  residue P (z + offset a)

theorem neighbor_injective {d P : ℕ} (hP : 9 ≤ P) (z : Site d) :
    Function.Injective (neighbor P z) := by
  intro a b h
  apply offset_injective d
  ext i
  have hi := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ P).mp (congrFun h i)
  change (P : ℤ) ∣ (z i + offset b i) - (z i + offset a i) at hi
  rw [show (z i + offset b i) - (z i + offset a i) = offset b i - offset a i by ring] at hi
  have he := small_dvd_eq_zero (by positivity) hi (by
    rw [abs_lt]
    have ha := offset_bounds a i
    have hb := offset_bounds b i
    omega)
  exact (sub_eq_zero.mp he).symm

theorem neighbor_disjoint {d P : ℕ} (hP : 10 ∣ P) {z w : Site d}
    (hcolor : color z = color w) (hres : residue P z ≠ residue P w) (a b : Offset d) :
    neighbor P z a ≠ neighbor P w b := by
  intro he
  apply hres
  have hoff : offset a = offset b := by
    ext i
    have hP' : (10 : ℤ) ∣ (P : ℤ) := by exact_mod_cast hP
    have hi := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ P).mp (congrFun he i)
    change (P : ℤ) ∣ (w i + offset b i) - (z i + offset a i) at hi
    have hc := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 10).mp (congrFun hcolor i)
    change (10 : ℤ) ∣ w i - z i at hc
    have h := Int.dvd_sub (hP'.trans hi) hc
    rw [show (w i + offset b i) - (z i + offset a i) - (w i - z i) =
      offset b i - offset a i by ring] at h
    have hz := small_dvd_eq_zero (by norm_num) h (by
      rw [abs_lt]
      have ha := offset_bounds a i
      have hb := offset_bounds b i
      omega)
    exact (sub_eq_zero.mp hz).symm
  ext i
  have hi := congrFun he i
  change ((z i + offset a i : ℤ) : ZMod P) = ((w i + offset b i : ℤ) : ZMod P) at hi
  rw [hoff, Int.cast_add, Int.cast_add, add_right_cancel_iff] at hi
  exact hi

noncomputable def fairCoin : Measure Bool :=
  ENNReal.ofReal (1/2) • Measure.dirac true + ENNReal.ofReal (1/2) • Measure.dirac false

instance : IsProbabilityMeasure fairCoin := by
  constructor
  simp only [fairCoin, add_apply, smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one, ← ENNReal.ofReal_add (by norm_num : 0 ≤ (1/2 : ℝ))
      (by norm_num : 0 ≤ (1/2 : ℝ))]
  norm_num

theorem fairCoin_singleton (a : Bool) : fairCoin {a} = ENNReal.ofReal (1/2) := by
  cases a <;> simp [fairCoin]

/-- The required pattern of marks on the neighborhood of a retained site. -/
def wanted {d : ℕ} (a : Offset d) : Bool := decide (a = middle d)

def retained {d P : ℕ} (ω : Residue d P → Bool) (z : Site d) : Prop :=
  (fun a : Offset d ↦ ω (neighbor P z a)) = wanted

@[simp] theorem retained_add_period {d P : ℕ} (ω : Residue d P → Bool) (z u : Site d) :
    retained ω (z + (P:ℤ) • u) ↔ retained ω z := by
  simp only [retained, neighbor, add_right_comm z ((P:ℤ) • u), residue_add_period]

/-- Initial marked lattice sites that survive the neighborhood test are separated. -/
theorem retained_separated {d P : ℕ} {ω : Residue d P → Bool} {z w : Site d}
    (hz : retained ω z) (hw : retained ω w) (hzw : z ≠ w) :
    ∃ i, 5 ≤ |z i - w i| := by
  by_contra! h
  obtain ⟨a, ha⟩ := offset_surjective_radius (w-z) (by
    intro i
    have h' := h i
    change |w i - z i| ≤ 4
    rw [abs_sub_comm]
    omega)
  have harm : a ≠ middle d := by
    intro he
    apply hzw
    rw [he, offset_middle] at ha
    exact (sub_eq_zero.mp ha.symm).symm
  have hz' := congrFun hz a
  have hw' := congrFun hw (middle d)
  change ω (residue P (z + offset a)) = wanted a at hz'
  change ω (residue P (w + offset (middle d))) = wanted (middle d) at hw'
  rw [ha, show z + (w-z) = w by abel] at hz'
  rw [offset_middle, add_zero] at hw'
  simp [wanted, harm, hz'] at hw'

/-- The real embeddings of retained lattice sites have separation five in
the supremum metric. -/
theorem retained_cast_separated {d P : ℕ} {ω : Residue d P → Bool} {z w : Site d}
    (hz : retained ω z) (hw : retained ω w) (hzw : z ≠ w) :
    5 ≤ dist (fun i ↦ (z i : ℝ)) (fun i ↦ (w i : ℝ)) := by
  obtain ⟨i,hi⟩ := retained_separated hz hw hzw
  have hie : (5:ℝ) ≤ |(z i : ℝ) - (w i : ℝ)| := by exact_mod_cast hi
  rw [← Real.dist_eq] at hie
  exact hie.trans (dist_le_pi_dist (fun j : Fin d ↦ (z j : ℝ)) (fun j ↦ (w j : ℝ)) i)

noncomputable def initialMeasure (d P : ℕ) [NeZero P] : Measure (Residue d P → Bool) :=
  Measure.pi (fun _ ↦ fairCoin)

instance (d P : ℕ) [NeZero P] : IsProbabilityMeasure (initialMeasure d P) :=
  by unfold initialMeasure; infer_instance

/-- Each site survives with the same probability, the probability of one
prescribed assignment on all its neighbors. -/
theorem measureReal_retained {d P : ℕ} [NeZero P] (hP : 9 ≤ P) (z : Site d) :
    (initialMeasure d P).real {ω | retained ω z} = (1/2 : ℝ) ^ (9 ^ d) := by
  let r : Offset d ↪ Residue d P := ⟨neighbor P z, neighbor_injective hP z⟩
  have law := hasLaw_periodic_coordinates fairCoin r
  have he : (initialMeasure d P) {ω | retained ω z} =
      (Measure.pi (fun _ : Offset d ↦ fairCoin)) {wanted (d := d)} := by
    have hm : Measurable (fun (w : Residue d P → Bool) i ↦ w (r i)) :=
      measurable_pi_iff.2 (fun _ ↦ measurable_pi_apply _)
    rw [← law.map_eq, Measure.map_apply hm (measurableSet_singleton _)]
    rfl
  rw [Measure.real, he, Measure.pi_singleton]
  simp [fairCoin_singleton, Finset.prod_const, ENNReal.toReal_pow]

/-- The contribution from a site with a fixed nonnegative weight. -/
noncomputable def atSite {d P : ℕ} (v : ℝ) (z : Site d) (ω : Residue d P → Bool) : ℝ :=
  if retained ω z then v else 0

theorem integral_atSite {d P : ℕ} [NeZero P] (hP : 9 ≤ P) (v : ℝ) (z : Site d) :
    (∫ ω, atSite v z ω ∂(initialMeasure d P)) = (1/2 : ℝ) ^ (9 ^ d) * v := by
  let S := {ω : Residue d P → Bool | retained ω z}
  have hS : MeasurableSet S :=
    (measurable_of_finite (fun (w : Residue d P → Bool) a ↦ w (neighbor P z a)))
      (measurableSet_singleton _)
  change (∫ ω, S.indicator (fun _ ↦ v) ω ∂(initialMeasure d P)) = _
  rw [integral_indicator hS, setIntegral_const, measureReal_retained hP z]
  rfl

/-- Initial contributions are independent within one color when the centers
have distinct residues. Divisibility of the period preserves the coloring
when a neighborhood crosses a period boundary. -/
theorem same_color_indep {d P : ℕ} [NeZero P] (hP : 10 ∣ P) {I : Type*} [Fintype I]
    (z : I → Site d) (hc : ∀ i j, color (z i) = color (z j))
    (hr : Function.Injective (fun i ↦ residue P (z i))) (v : I → ℝ) :
    iIndepFun (fun i ↦ atSite (v i) (z i)) (initialMeasure d P) := by
  have hP' : 9 ≤ P := by
    have := Nat.le_of_dvd (NeZero.pos P) hP
    omega
  let r : (Σ _ : I, Offset d) ↪ Residue d P := ⟨fun a ↦ neighbor P (z a.1) a.2, by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    change neighbor P (z i) a = neighbor P (z j) b at he
    by_cases hij : i = j
    · subst j
      exact congrArg (Sigma.mk i) (neighbor_injective hP' _ he)
    · exact False.elim
        (neighbor_disjoint hP (hc i j) (fun hh ↦ hij (hr hh)) a b he)⟩
  let f (i : I) (block : Offset d → Bool) : ℝ := if block = wanted then v i else 0
  unfold initialMeasure
  refine (periodic_block_indep fairCoin (fun _ ↦ Offset d) r f
    (fun i ↦ measurable_of_finite (f i))).congr ?_
  exact fun i ↦ ae_of_all _ fun ω ↦ by
    change (if (fun a : Offset d ↦ ω (neighbor P (z i) a)) = wanted then v i else 0) =
      atSite (v i) (z i) ω
    by_cases h : retained ω (z i)
    · have h' := h
      unfold retained at h'
      simp [atSite, h, h']
    · have h' := h
      unfold retained at h'
      simp [atSite, h, h']

/-- Square-root concentration for the contribution of one color to a test. -/
theorem same_color_concentration {d P : ℕ} [NeZero P] (hP : 10 ∣ P)
    {I : Type*} [Fintype I] (z : I → Site d)
    (hc : ∀ i j, color (z i) = color (z j))
    (hr : Function.Injective (fun i ↦ residue P (z i))) (v : I → ℝ)
    {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ b) :
    (initialMeasure d P).real {ω |
      u < |Real.sqrt (∑ i, atSite (v i) (z i) ω) -
           Real.sqrt (∑ i, (1/2 : ℝ) ^ (9 ^ d) * v i)|} ≤ 2 * Real.exp (-(u^2 / b)) := by
  have hP' : 9 ≤ P := by
    have := Nat.le_of_dvd (NeZero.pos P) hP
    omega
  have hval (i : I) (ω : Residue d P → Bool) :
      0 ≤ atSite (v i) (z i) ω ∧ atSite (v i) (z i) ω ≤ b := by
    unfold atSite
    split_ifs
    · exact hv i
    · exact ⟨le_rfl, hb.le⟩
  have h := sqrt_sum_concentration (P := initialMeasure d P) Finset.univ
    (fun i ↦ atSite (v i) (z i)) (fun _ ↦ measurable_of_finite _)
    (same_color_indep hP z hc hr v) hb hu (fun i _ ↦ ae_of_all _ (hval i))
  simpa only [integral_atSite hP'] using h

private theorem sum_by_color {d : ℕ} {I : Type*} [Fintype I]
    (z : I → Site d) (v : I → ℝ) :
    (∑ c : Residue d 10, ∑ (i : {i : I // color (z i) = c}), v i) = ∑ i, v i := by
  let C := Residue d 10
  let e := Equiv.sigmaFiberEquiv (fun i ↦ color (z i))
  calc
    (∑ c : C, ∑ (i : {i : I // color (z i) = c}), v i) = ∑ x, v (e x) := by
      symm
      exact Fintype.sum_sigma (fun x ↦ v (e x))
    _ = _ := Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

/-- Choose a single periodic initial pattern passing every test.
The threshold for the entire test is the threshold within one color times
the square root of the number of colors. -/
theorem exists_initial_sample {d P : ℕ} [NeZero P] (hP : 10 ∣ P)
    {T : Type*} (s : Finset T) (I : T → Type*) [∀ t, Fintype (I t)]
    (z : ∀ t, I t → Site d) (hr : ∀ t ∈ s, Function.Injective (fun i ↦ residue P (z t i)))
    (v : ∀ t, I t → ℝ) (b u : T → ℝ) (hb : ∀ t ∈ s, 0 < b t) (hu : ∀ t ∈ s, 0 ≤ u t)
    (hv : ∀ t ∈ s, ∀ i, 0 ≤ v t i ∧ v t i ≤ b t)
    (hbudget : ∑ t ∈ s, (10:ℝ)^d * (2 * Real.exp (-(u t ^ 2 / b t))) < 1) :
    ∃ ω : Residue d P → Bool, ∀ t ∈ s,
      |Real.sqrt (∑ i, atSite (v t i) (z t i) ω) -
          Real.sqrt (∑ i, (1/2 : ℝ) ^ (9 ^ d) * v t i)| ≤ Real.sqrt ((10:ℝ)^d) * u t := by
  let C := Residue d 10
  let J (t : T) (c : C) := {i : I t // color (z t i) = c}
  let f (t : T) (w : Residue d P → Bool) (c : C) :=
    ∑ i : J t c, atSite (v t i) (z t i) w
  let g (t : T) (c : C) := ∑ i : J t c, (1/2 : ℝ) ^ (9 ^ d) * v t i
  let P₀ := initialMeasure d P
  let S : Finset (T × C) := s ×ˢ Finset.univ
  let bad (tc : T × C) := {w : Residue d P → Bool |
    u tc.1 < |Real.sqrt (f tc.1 w tc.2) - Real.sqrt (g tc.1 tc.2)|}
  let budget (tc : T × C) := 2 * Real.exp (-(u tc.1 ^ 2 / b tc.1))
  have hbound (tc : T × C) (htc : tc ∈ S) : P₀.real (bad tc) ≤ budget tc := by
    have ht := (Finset.mem_product.mp htc).1
    exact same_color_concentration hP (fun (i : J tc.1 tc.2) ↦ z tc.1 i)
      (fun i j ↦ i.property.trans j.property.symm)
      (fun _ _ hij ↦ Subtype.ext (hr tc.1 ht hij))
      (fun i ↦ v tc.1 i) (hb tc.1 ht) (hu tc.1 ht) (fun i ↦ hv tc.1 ht i)
  have cardC : (Fintype.card C : ℝ) = (10:ℝ)^d := by
    simp [C, Residue, ZMod.card]
  have hbudget' : ∑ tc ∈ S, budget tc < 1 := by
    simp only [S, Finset.sum_product, budget, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, cardC]
    exact hbudget
  obtain ⟨w, hw⟩ := exists_avoiding_finite_family S bad budget hbound hbudget'
  refine ⟨w, fun t ht ↦ ?_⟩
  have hbound' (c : C) : |Real.sqrt (f t w c) - Real.sqrt (g t c)| ≤ u t :=
    not_lt.mp (hw (t,c) (Finset.mem_product.mpr ⟨ht, Finset.mem_univ c⟩))
  have hf (c : C) : 0 ≤ f t w c := by
    apply Finset.sum_nonneg
    intro i _
    unfold atSite
    split_ifs
    · exact (hv t ht i).1
    · exact le_rfl
  have hg (c : C) : 0 ≤ g t c :=
    sum_nonneg (fun i _ ↦ mul_nonneg (by positivity) (hv t ht i).1)
  have h := sqrt_weighted_difference (fun _ : C ↦ (1 : ℝ)) (f t w) (g t)
    (fun _ ↦ zero_le_one) hf hg
  simp only [one_mul] at h
  rw [show (∑ c, f t w c) = ∑ i, atSite (v t i) (z t i) w from sum_by_color (z t) (fun i ↦ atSite (v t i) (z t i) w),
      show (∑ c, g t c) = ∑ i, (1/2 : ℝ) ^ (9 ^ d) * v t i from sum_by_color (z t) (fun i ↦ (1/2 : ℝ) ^ (9 ^ d) * v t i)] at h
  refine h.trans ?_
  calc
    _ ≤ Real.sqrt (∑ _ : C, (u t)^2) := by
      apply Real.sqrt_le_sqrt
      exact sum_le_sum fun i _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbound' i) 2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardC,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (hu t ht)]

end DenseForests.Thinning
