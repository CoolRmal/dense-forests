module

public import DenseForests.RegionDefs
public import DenseForests.Sampling

/-! One finite sample controls any finite family of measurable regions. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Finset
open scoped BigOperators

namespace DenseForests

open Thinning
variable {d : ℕ}


theorem tent_zero_off_candidates {s : ℝ} (hs : 0 < s) {U : Set (E d)}
    {f : Site d → Fin d → ℝ} {z : Site d} (hf : dist (f z) (lattice z) ≤ 1-s)
    {x : E d} (hx : x ∈ U) (hz : z ∉ candidates U) :
    tentAt s (coords f z) x = 0 := by
  by_contra hn
  have hd : dist x.ofLp (f z) < s := productTent_translate_ne_zero_imp hs hn
  apply hz
  refine ⟨x, hx, fun i ↦ ?_⟩
  have h := (dist_le_pi_dist x.ofLp (lattice z) i).trans
    (dist_triangle x.ofLp (f z) (lattice z))
  change dist (x i) (z i : ℝ) ≤ (dist x.ofLp (f z) + dist (f z) (lattice z)) at h
  rw [Real.dist_eq] at h
  linarith

theorem siteField_sum_candidates (S : Set (Site d)) {s : ℝ} (hs : 0 < s)
    {c : Site d → Fin d → ℝ} (hc : ∀ z, dist (c z) (lattice z) ≤ 1-s)
    {U : Set (E d)} (hU : MeasurableSet U) [Fintype (↑(S ∩ candidates U) : Type)] (V : ℝ) :
    regionAverage U V (siteField S c s) =
      ∑ i : ↑(S ∩ candidates U), regionAverage U V (tentAt s (coords c i.val)) := by
  classical
  let emb : (S ∩ candidates U : Set (Site d)) ↪ S :=
    ⟨fun i ↦ ⟨i.val, i.property.1⟩, fun a b h ↦ Subtype.ext (congrArg (fun (z : S) ↦ z.val) h)⟩
  have hz : ∀ x ∈ U, ∀ i ∉ Finset.univ.map emb, tentAt s (coords c i.val) x = 0 := by
    intro x hx i hi
    apply tent_zero_off_candidates hs (hc _) hx
    intro hh
    apply hi
    exact Finset.mem_map.mpr ⟨⟨i.val,i.property,hh⟩, Finset.mem_univ _, rfl⟩
  unfold regionAverage siteField
  rw [integral_euclideanField_finset hs hU _ hz, Finset.sum_map, Finset.sum_div]
  rfl

theorem integral_displaced_tent {s : ℝ} (hs : 0 < s) (c x : E d) :
    (∫ a, tentAt s
      (WithLp.toLp 2 (fun i ↦ c i + s * digit (a i))) x ∂digitMeasure d) =
        tentAt (2*s) c x := by
  refine (integral_congr_ae (.of_forall ?_)).trans
    (integral_productTent_shift hs (x.ofLp - c.ofLp))
  intro a
  unfold tentAt
  congr 1
  ext i
  change x i - (c i + s*digit (a i)) = (x i-c i) - s*digit (a i)
  ring

theorem mean_regionAverage_displaced {s : ℝ} (hs : 0 < s) (c : E d)
    (U : Set (E d)) (V : ℝ) :
    (∫ a, regionAverage U V
      (tentAt s (WithLp.toLp 2 fun i ↦ c i + s * digit (a i))) ∂digitMeasure d) =
        regionAverage U V (tentAt (2*s) c) := by
  rw [integral_digitMeasure]
  unfold regionAverage
  simp_rw [← mul_div_assoc, ← integral_const_mul, ← sum_div]
  rw [← integral_finsetSum _ (fun a _ ↦ ((integrable_tentAt hs _).integrableOn).const_mul _)]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun x ↦ (integral_digitMeasure _).symm.trans (integral_displaced_tent hs c x)

set_option maxHeartbeats 850000 in
/-- Fix one periodic displacement that gives a small square-root error in
every test. The finite budget may include boxes and spherical shells. -/
theorem exists_region_refinement {P : ℕ} [NeZero P] {T : Type*} [Fintype T]
    (S : Set (Site d)) (c : Site d → Fin d → ℝ) {s : ℝ} (hs : 0 < s)
    (hc : ∀ z, dist (c z) (lattice z) ≤ 1-2*s)
    (U : T → Set (E d)) (V b u : T → ℝ)
    (hm : ∀ t, MeasurableSet (U t)) (hbounded : ∀ t, Bornology.IsBounded (U t))
    (hdiam : ∀ t, ∀ x ∈ U t, ∀ y ∈ U t, dist x y + 2 < P)
    (hb : ∀ t, 0 < b t) (hu : ∀ t, 0 ≤ u t)
    (hV : ∀ t, 0 < V t)
    (hcap : ∀ t z, regionAverage (U t) (V t) (tentAt s z) ≤ b t)
    (hbudget : ∑ t, 2 * Real.exp (-(u t ^ 2 / b t)) < 1) :
    ∃ w : Residue d P → Fin d → Fin 3, ∀ t,
      |Real.sqrt (regionAverage (U t) (V t) (siteField S (displace c s w) s)) -
        Real.sqrt (regionAverage (U t) (V t) (siteField S c (2*s)))| ≤ u t := by
  classical
  let I (t : T) := (S ∩ candidates (U t) : Set (Site d))
  let inst : ∀ t : T, Fintype (I t) := fun t ↦
    ((finite_candidates (hbounded t)).subset inter_subset_right).fintype
  let r (t : T) : I t ↪ Residue d P :=
    ⟨fun i ↦ residue P i.val, fun a b h ↦ Subtype.ext
      ((residues_inj_on_candidates (hdiam t)) a.property.2 b.property.2 h)⟩
  let f (t : T) (i : I t) (a : Fin d → Fin 3) : ℝ :=
    regionAverage (U t) (V t) (tentAt s (WithLp.toLp 2 fun j ↦ c i.val j + s * digit (a j)))
  have hbf (t : T) (i : I t) (a : Fin d → Fin 3) : 0 ≤ f t i a ∧ f t i a ≤ b t := by
    unfold f
    constructor
    · exact div_nonneg (setIntegral_nonneg (hm t) (fun x _ ↦ tentAt_nonneg hs.le _ x)) (hV t).le
    · exact hcap t _
  have hex := @exists_periodic_sample (Residue d P) T (Fin d → Fin 3) _ _
    (digitMeasure d) _ Finset.univ (fun t ↦ ↥(I t)) inst r f
    (fun _ _ ↦ measurable_of_countable _) b u (fun t _ ↦ hb t) (fun t _ ↦ hu t)
    (fun t _ ↦ hbf t) hbudget
  obtain ⟨w, hw⟩ := hex
  have hw' (z : Site d) : dist (displace c s w z) (lattice z) ≤ 1-s := by
    have hh := dist_triangle (displace c s w z) (c z) (lattice z)
    rw [dist_comm (displace c s w z) (c z)] at hh
    linarith [displace_dist (c := c) hs w z, hc z]
  refine ⟨w, fun t ↦ ?_⟩
  have h1 := @siteField_sum_candidates d S s hs (displace c s w) hw' (U t) (hm t) (inst t) (V t)
  have h2 := @siteField_sum_candidates d S (2*s) (by positivity) c hc (U t) (hm t) (inst t) (V t)
  have hm' (i : I t) : (∫ a, f t i a ∂digitMeasure d) =
      regionAverage (U t) (V t) (tentAt (2*s) (coords c i.val)) :=
    mean_regionAverage_displaced hs (coords c i.val) (U t) (V t)
  have heq : (∑ i : I t, ∫ a, f t i a ∂digitMeasure d) =
      ∑ i : I t, regionAverage (U t) (V t) (tentAt (2*s) (coords c i.val)) :=
    Finset.sum_congr rfl fun i _ ↦ hm' i
  have hfEq (i : I t) : f t i (w (r t i)) =
      regionAverage (U t) (V t) (tentAt s (coords (displace c s w) i.val)) := rfl
  have heq' : (∑ i : I t, f t i (w (r t i))) =
      ∑ i : I t, regionAverage (U t) (V t) (tentAt s (coords (displace c s w) i.val)) :=
    Finset.sum_congr rfl fun i _ ↦ hfEq i
  have hw'' := hw t (Finset.mem_univ t)
  rw [heq, heq'] at hw''
  have hgoal : |Real.sqrt (regionAverage (U t) (V t) (siteField S (displace c s w) s)) -
      Real.sqrt (regionAverage (U t) (V t) (siteField S c (2*s)))| =
      |Real.sqrt (∑ i : I t, regionAverage (U t) (V t) (tentAt s (coords (displace c s w) i.val))) -
        Real.sqrt (∑ i : I t, regionAverage (U t) (V t) (tentAt (2*s) (coords c i.val)))| :=
    congrArg abs (congrArg₂ (· - ·) (congrArg Real.sqrt h1) (congrArg Real.sqrt h2))
  exact hgoal ▸ hw'' 

end DenseForests
