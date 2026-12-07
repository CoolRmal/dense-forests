module

public import DenseForests.Profiles
public import DenseForests.IntegralBoxes
public import DenseForests.VolumeScaling

/-!
# Comparing the stage density with point counts

The support of each tent and the motion still available to its centre give a lower and
an upper comparison set. One comparison counts whole tents lying inside the test set.
The other includes every tent meeting the test set.
-/

@[expose] public section

open Filter MeasureTheory Set Finset
noncomputable section

namespace DenseForests

variable {d : ℕ}

/-- The field viewed in Euclidean space. Its tents remain products of coordinate tents. -/
def euclideanField {ι : Type*} (c : ι → E d) (s : ℝ) (x : E d) : ℝ :=
  ∑' i, tentAt s (c i) x

theorem dist_ofLp_le_euclidean_dist (x y : E d) :
    dist x.ofLp y.ofLp ≤ dist x y :=
  (dist_pi_le_iff dist_nonneg).mpr fun i ↦ PiLp.dist_apply_le x y i

theorem euclideanField_tentField {ι : Type*} (c : ι → E d) (s : ℝ) (x : E d) :
    euclideanField c s x = tentField (fun i ↦ (c i).ofLp) s x.ofLp := rfl

theorem euclideanField_le {ι : Type*} {c : ι → E d} {s : ℝ}
    (hs : 0 < s) (hsep : ∀ i j, i ≠ j → 2*s ≤ dist (c i).ofLp (c j).ofLp) (x : E d) :
    euclideanField c s x ≤ s⁻¹ ^ d :=
  tentField_le hs hsep _

theorem euclideanField_nonneg {ι : Type*} (c : ι → E d) {s : ℝ} (hs : 0 ≤ s) (x : E d) :
    0 ≤ euclideanField c s x :=
  tentField_nonneg _ hs _

theorem abs_euclideanField_sub_le {ι : Type*} {c : ι → E d} {s : ℝ}
    (hs : 0 < s) (hsep : ∀ i j, i ≠ j → 2*s ≤ dist (c i).ofLp (c j).ofLp) (x y : E d) :
    |euclideanField c s x - euclideanField c s y| ≤
      (d : ℝ) * (s⁻¹)^(d+1) * dist x y :=
  (abs_tentField_sub_le hs hsep _ _).trans
    (mul_le_mul_of_nonneg_left (dist_ofLp_le_euclidean_dist x y) (by positivity))

theorem continuous_euclideanField {ι : Type*} {c : ι → E d} {s : ℝ} (hs : 0 < s)
    (hsep : ∀ i j, i ≠ j → 2*s ≤ dist (c i).ofLp (c j).ofLp) :
    Continuous (euclideanField c s) := by
  let K : NNReal := ⟨(d : ℝ) * s⁻¹^(d+1), by positivity⟩
  apply (show LipschitzWith K (euclideanField c s) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  exact abs_euclideanField_sub_le hs hsep x y

theorem integral_euclideanField_finset {ι : Type*} {c : ι → E d} {s : ℝ} (hs : 0 < s)
    {U : Set (E d)} (hU : MeasurableSet U) (S : Finset ι)
    (hS : ∀ x ∈ U, ∀ i ∉ S, tentAt s (c i) x = 0) :
    (∫ x in U, euclideanField c s x) = ∑ i ∈ S, ∫ x in U, tentAt s (c i) x := by
  rw [← integral_finsetSum S (fun i _ ↦ (integrable_tentAt hs (c i)).integrableOn)]
  exact setIntegral_congr_fun hU fun x hx ↦ tsum_eq_sum (hS x hx)

theorem exists_finite_euclideanField_indices {ι : Type*} {c : ι → E d} {s : ℝ} (hs : 0 < s)
    (hsep : ∀ i j, i ≠ j → 2*s ≤ dist (c i).ofLp (c j).ofLp)
    {U : Set (E d)} (hU : Bornology.IsBounded U) :
    ∃ S : Finset ι, ∀ x ∈ U, ∀ i ∉ S, tentAt s (c i) x = 0 := by
  obtain ⟨R, hR⟩ := hU.subset_closedBall 0
  let K := Metric.closedBall (0 : E d) (R + d*s)
  have hcompact : (c ⁻¹' K).Finite := finite_preimage_compact_of_separated (by positivity)
    (fun _ _ hij ↦ (hsep _ _ hij).trans (dist_ofLp_le_euclidean_dist _ _)) (isCompact_closedBall _ _)
  refine ⟨hcompact.toFinset, fun x hx i hi ↦ tentAt_eq_zero hs ?_⟩
  have hc : (R + (d : ℝ)*s) < dist (c i) 0 := by
    rw [Set.Finite.mem_toFinset] at hi
    change ¬ dist (c i) 0 ≤ R + (d : ℝ)*s at hi
    exact lt_of_not_ge hi
  have hxt := Metric.mem_closedBall.mp (hR hx)
  have htri := dist_triangle (c i) x 0
  rw [dist_comm (c i) x] at htri
  linarith

theorem integrableOn_euclideanField {ι : Type*} {c : ι → E d} {s : ℝ} (hs : 0 < s)
    (hsep : ∀ i j, i ≠ j → 2*s ≤ dist (c i).ofLp (c j).ofLp)
    {U : Set (E d)} (hm : MeasurableSet U) (hU : Bornology.IsBounded U) :
    IntegrableOn (euclideanField c s) U := by
  obtain ⟨S, hS⟩ := exists_finite_euclideanField_indices hs hsep hU
  have heq : (fun x ↦ ∑ i ∈ S, tentAt s (c i) x) =ᵐ[volume.restrict U] euclideanField c s := by
    refine (ae_restrict_iff' hm).mpr (Eventually.of_forall fun x hx ↦ ?_)
    exact (tsum_eq_sum (hS x hx)).symm
  exact (integrable_finsetSum S (fun i _ ↦ (integrable_tentAt hs (c i)).integrableOn)).congr heq

theorem finset_sum_tentAt_le_euclideanField {ι : Type*} {c : ι → E d} {s : ℝ}
    (hs : 0 < s) (hsep : ∀ i j, i ≠ j → 2*s ≤ dist (c i).ofLp (c j).ofLp)
    (S : Finset ι) (x : E d) : (∑ i ∈ S, tentAt s (c i) x) ≤ euclideanField c s x := by
  classical
  by_cases he : ∃ i ∈ S, tentAt s (c i) x ≠ 0
  · obtain ⟨i, hi, hv⟩ := he
    have hneq (j : ι) (hji : j ≠ i) : tentAt s (c j) x = 0 := by
      by_contra hn
      have ht := dist_triangle_left (c j).ofLp (c i).ofLp x.ofLp
      linarith [hsep j i hji, productTent_translate_ne_zero_imp hs hv,
        productTent_translate_ne_zero_imp hs hn]
    rw [sum_eq_single_of_mem i hi (fun j _ hj ↦ hneq j hj)]
    exact productTent_le_field hs hsep _ _
  · simp only [not_exists, not_and] at he
    rw [sum_eq_zero (fun i hi ↦ not_not.mp (he i hi))]
    exact euclideanField_nonneg c hs.le x

theorem integral_euclideanField_le_card {ι : Type*} {c : ι → E d} {s : ℝ} (hs : 0 < s)
    {U : Set (E d)} (hU : MeasurableSet U) (S : Finset ι)
    (hS : ∀ x ∈ U, ∀ i ∉ S, tentAt s (c i) x = 0) :
    (∫ x in U, euclideanField c s x) ≤ S.card := by
  rw [integral_euclideanField_finset hs hU S hS]
  calc
    _ ≤ ∑ _ ∈ S, (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      rw [← integral_tentAt hs (c i)]
      exact setIntegral_le_integral (integrable_tentAt hs _) (.of_forall (tentAt_nonneg hs.le _))
    _ = _ := by simp

theorem card_le_integral_euclideanField {ι : Type*} {c : ι → E d} {s : ℝ} (hs : 0 < s)
    (hsep : ∀ i j, i ≠ j → 2*s ≤ dist (c i).ofLp (c j).ofLp)
    {U : Set (E d)} (hm : MeasurableSet U) (hU : Bornology.IsBounded U) (S : Finset ι)
    (hS : ∀ i ∈ S, ∀ x ∉ U, tentAt s (c i) x = 0) :
    (S.card : ℝ) ≤ ∫ x in U, euclideanField c s x := by
  have hin (i : ι) : IntegrableOn (tentAt s (c i)) U := (integrable_tentAt hs (c i)).integrableOn
  calc
    _ = ∑ i ∈ S, ∫ x in U, tentAt s (c i) x := by
      rw [show (S.card : ℝ) = ∑ _ ∈ S, (1:ℝ) by simp]
      apply sum_congr rfl
      intro i hi
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hS i hi), integral_tentAt hs]
    _ = ∫ x in U, ∑ i ∈ S, tentAt s (c i) x := (integral_finsetSum S (fun i _ ↦ hin i)).symm
    _ ≤ _ := setIntegral_mono_on (integrable_finsetSum S (fun i _ ↦ hin i))
      (integrableOn_euclideanField hs hsep hm hU) hm
      (fun x _ ↦ finset_sum_tentAt_le_euclideanField hs hsep S x)

/-- A finite set of centres is counted by its indices because their locations are distinct. -/
theorem ncard_range_inter_eq_preimage {ι : Type*} {a : ι → E d}
    (ha : Function.Injective a) (U : Set (E d)) :
    (range a ∩ U).ncard = (a ⁻¹' U).ncard := by
  calc
    _ = (a '' (a ⁻¹' U)).ncard := by rw [image_preimage_eq_inter_range, inter_comm]
    _ = _ := ncard_image_of_injective _ ha

theorem integral_count_integral {ι : Type*} {c a : ι → E d} {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r)
    (hc : ∀ i j, i ≠ j → 2*s ≤ dist (c i).ofLp (c j).ofLp)
    (ha : ∀ i j, i ≠ j → r ≤ dist (a i) (a j))
    {U S V : Set (E d)} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hBS : Bornology.IsBounded S) (hBV : Bornology.IsBounded V)
    (hi : ∀ i x, x ∈ U → dist x (c i) ≤ (d : ℝ) * s → a i ∈ S)
    (ho : ∀ i x, a i ∈ S → dist x (c i) ≤ (d : ℝ) * s → x ∈ V) :
    (∫ x in U, euclideanField c s x) ≤ (range a ∩ S).ncard ∧
      (range a ∩ S).ncard ≤ ∫ x in V, euclideanField c s x := by
  obtain ⟨R, hR⟩ := hBS.subset_closedBall 0
  have hZ := (finite_preimage_compact_of_separated hr ha (isCompact_closedBall (0 : E d) R)).subset
    (Set.preimage_mono hR)
  rw [ncard_range_inter_eq_preimage (injective_of_separated hr ha), ncard_eq_toFinset_card _ hZ]
  refine ⟨integral_euclideanField_le_card hs hU hZ.toFinset ?_,
    card_le_integral_euclideanField hs hc hV hBV hZ.toFinset ?_⟩
  · intro x hx i hz
    apply tentAt_eq_zero hs
    exact lt_of_not_ge (fun h ↦ hz (hZ.mem_toFinset.mpr (hi i x hx h)))
  · intro i hz x hx
    apply tentAt_eq_zero hs
    exact lt_of_not_ge (fun h ↦ hx (ho i x (hZ.mem_toFinset.mp hz) h))

/-- A pair of concentric boxes sandwich the count. The target may contain all, some,
or none of the boundary of the middle box. -/
theorem box_count_sandwich {ι : Type*} [NeZero d] {c a : ι → E d} {s r e : ℝ}
    (hs : 0 < s) (hr : 0 < r)
    (hc : ∀ i j, i ≠ j → 2*s ≤ dist (c i).ofLp (c j).ofLp)
    (ha : ∀ i j, i ≠ j → r ≤ dist (a i) (a j)) (he : ∀ i, dist (a i) (c i) ≤ e)
    (B : Box d) {u v : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hv : 1 ≤ v)
    (hlow : (d : ℝ)*s + e < (1-u) * B.width / 2)
    (hhigh : (d : ℝ)*s + e ≤ (v-1) * B.width / 2)
    {S : Set (E d)} (hS₁ : B.openCarrier ⊆ S) (hS₂ : S ⊆ B.carrier) :
    (∫ x in (B.resize u hu).carrier, euclideanField c s x) ≤ (range a ∩ S).ncard ∧
      (range a ∩ S).ncard ≤ ∫ x in (B.resize v (zero_lt_one.trans_le hv)).carrier, euclideanField c s x := by
  refine integral_count_integral hs hr hc ha
    (B.resize u hu).isClosed_carrier.measurableSet
    (B.resize v (zero_lt_one.trans_le hv)).isClosed_carrier.measurableSet
    (B.isCompact_carrier.isBounded.subset hS₂)
    (B.resize v (zero_lt_one.trans_le hv)).isCompact_carrier.isBounded ?_ ?_
  · intro i x hx hd
    apply hS₁
    have ht := dist_triangle (a i) (c i) x
    rw [dist_comm (c i) x] at ht
    have hdist : dist (a i) x < (1-u) * B.width / 2 := by
      linarith only [ht, hd, he i, hlow]
    simpa only [Box.resize_one] using B.mem_resize_open_of_dist_lt hu hu' hx hdist
  · intro i x hi hx
    have ht := dist_triangle x (c i) (a i)
    rw [dist_comm (c i) (a i)] at ht
    have hdist : dist x (a i) ≤ (v-1) * B.width / 2 := by
      linarith only [ht, hx, he i, hhigh]
    exact B.mem_resize_of_dist_le zero_lt_one hv
      (by simpa only [Box.resize_one] using hS₂ hi) hdist

end DenseForests
