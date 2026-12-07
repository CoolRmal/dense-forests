module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Matching points in radial shells to prescribed radii

The admissible indices in a shell form an interval of integers. Counting that
interval and matching each shell independently permits radial relocation while
controlling the displacement by the width of the shell.
-/

@[expose] public section

namespace DenseForests

open Set
open scoped NNReal

/-- The target radius at index `n`, with indices starting at zero. -/
noncomputable def spiralRadius (d n : ℕ) : ℝ := (n + 1 : ℝ) ^ (1 / (d : ℝ))

theorem spiralRadius_pos (d n : ℕ) : 0 < spiralRadius d n :=
  Real.rpow_pos_of_pos (by positivity) _

theorem spiralRadius_strictMono {d : ℕ} (hd : 0 < d) :
    StrictMono (spiralRadius d) := by
  intro m n h
  unfold spiralRadius
  exact Real.rpow_lt_rpow (by positivity) (by exact_mod_cast Nat.add_lt_add_right h 1)
    (by positivity)

theorem one_le_spiralRadius (d : ℕ) (n : ℕ) :
    1 ≤ spiralRadius d n := by
  have h : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold spiralRadius
  simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num) h
    (by positivity : 0 ≤ 1 / (d : ℝ))

/-- A half-open shell, including its inner boundary. -/
def radialShell {E : Type*} [Norm E] (a b : ℝ) : Set E :=
  {x | a ≤ ‖x‖ ∧ ‖x‖ < b}

/-- Indices whose prescribed radius belongs to the half-open interval. -/
def radialIndices (d : ℕ) (a b : ℝ) : Set ℕ :=
  {n | a ≤ spiralRadius d n ∧ spiralRadius d n < b}

theorem radialIndices_eq {d : ℕ} (hd : 0 < d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    radialIndices d a b = Ico ⌈a ^ d - 1⌉₊ ⌈b ^ d - 1⌉₊ := by
  have hexp : 0 < 1 / (d : ℝ) := by positivity
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ d) ^ (1 / (d : ℝ)) = x := by
    rw [one_div, Real.pow_rpow_inv_natCast hx hd.ne']
  ext n
  change (_ ≤ spiralRadius d n ∧ spiralRadius d n < _) ↔ (_ ≤ n ∧ n < _)
  rw [Nat.ceil_le, Nat.lt_ceil]
  unfold spiralRadius
  have hleft : a ≤ ((n + 1 : ℝ) ^ (1 / (d : ℝ))) ↔ a ^ d ≤ n + 1 := by
    rw [← Real.rpow_le_rpow_iff (pow_nonneg ha _) (by positivity) hexp, hpow a ha]
  have hright : ((n + 1 : ℝ) ^ (1 / (d : ℝ))) < b ↔ (n + 1 : ℝ) < b ^ d := by
    rw [← Real.rpow_lt_rpow_iff (by positivity) (pow_nonneg hb _) hexp, hpow b hb]
  rw [hleft, hright, sub_le_iff_le_add, lt_sub_iff_add_lt]

theorem radialIndices_finite {d : ℕ} (hd : 0 < d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (radialIndices d a b).Finite := by
  rw [radialIndices_eq hd ha hb]
  exact finite_Ico _ _

/-- Before rounding the endpoints, the number of available radii is the
difference of the $d$th powers. Rounding costs at most one. -/
theorem radialIndices_ncard_ge {d : ℕ} (hd : 0 < d) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b ^ d - a ^ d - 1 ≤ ((radialIndices d a b).ncard : ℝ) := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := ha0.trans hab
  rw [radialIndices_eq hd ha0 hb0, ncard_Ico_nat]
  have hpow : a ^ d ≤ b ^ d := pow_le_pow_left₀ ha0 hab _
  have hceil := Nat.ceil_mono (sub_le_sub_right hpow 1)
  have ha' : 0 ≤ a ^ d - 1 := by
    rw [sub_nonneg]
    exact one_le_pow₀ ha
  rw [Nat.cast_sub hceil]
  linarith [Nat.ceil_lt_add_one ha', Nat.le_ceil (b ^ d - 1)]

/-- A lower bound on the increment of a natural power. -/
theorem pow_sub_pow_lower {d : ℕ} (hd : 0 < d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (d : ℝ) * a ^ (d - 1) * (b - a) ≤ b ^ d - a ^ d := by
  rw [← geom_sum₂_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hab)
  calc
    _ = ∑ _i ∈ Finset.range d, a ^ (d - 1) := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range d, b ^ i * a ^ (d - 1 - i) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have he : i + (d - 1 - i) = d - 1 := by
        have := Finset.mem_range.mp hi
        omega
      calc
        _ = a ^ i * a ^ (d - 1 - i) := by rw [← pow_add, he]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab _) (by positivity)

/-- Finite independent matchings in disjoint shells combine into a single
matching. No global cardinality bound on the forest is required. -/
theorem match_radial_indices {E : Type*} [Norm E] {ι : Type*} {d : ℕ}
    (hd : 0 < d) {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (disj : Pairwise fun i j ↦ Disjoint (Ico (a i) (b i)) (Ico (a j) (b j)))
    {S : Set E} (cover : ∀ x ∈ S, ∃ i, x ∈ radialShell (a i) (b i))
    (finite : ∀ i, (S ∩ radialShell (a i) (b i)).Finite)
    (counts : ∀ i, (S ∩ radialShell (a i) (b i)).ncard ≤
      (radialIndices d (a i) (b i)).ncard) :
    ∃ e : S ↪ ℕ, ∀ x : S, ∃ i, x.val ∈ radialShell (a i) (b i) ∧
      e x ∈ radialIndices d (a i) (b i) := by
  classical
  have hmatch (i : ι) : Nonempty (↥(S ∩ radialShell (a i) (b i)) ↪
      ↥(radialIndices d (a i) (b i))) := by
    let := (finite i).fintype
    let := (radialIndices_finite hd (ha i) (hb i)).fintype
    apply Function.Embedding.nonempty_of_card_le
    simpa only [fintypeCard_eq_ncard] using counts i
  let f (i : ι) := Classical.choice (hmatch i)
  choose k hk using fun x : S ↦ cover x.val x.property
  let p (x : S) : ↥(S ∩ radialShell (a (k x)) (b (k x))) := ⟨x.val, x.property, hk x⟩
  let g (x : S) := (f (k x) (p x)).val
  have hg (x : S) : g x ∈ radialIndices d (a (k x)) (b (k x)) :=
    (f (k x) (p x)).property
  have hinj : Function.Injective g := by
    intro x y hxy
    classical
    have hidx : k x = k y := by
      by_contra hne
      exact (Set.disjoint_left.mp (disj hne)) (hg x) (hxy.symm ▸ hg y)
    have hleft (i : ι) (z : S) (h : k z = i) :
        g z = (f i ⟨z.val, z.property, h ▸ hk z⟩).val := by
      subst i
      rfl
    have hz := hleft (k y) x hidx
    rw [hz] at hxy
    exact Subtype.ext (congrArg (fun z : ↥(S ∩ radialShell (a (k y)) (b (k y))) ↦ z.val)
      ((f (k y)).injective (Subtype.ext hxy)))
  exact ⟨⟨g, hinj⟩, fun x ↦ ⟨k x, hk x, hg x⟩⟩

section Relocation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Moving in the radial direction preserves direction and moves a point
by exactly the change in radius. -/
theorem radialReposition {x : E} {r : ℝ} (hx : 0 < ‖x‖) (hr : 0 ≤ r) :
    ∃ y : E, ‖y‖ = r ∧ dist y x = |r - ‖x‖| := by
  let t : ℝ := r / ‖x‖
  have ht : 0 ≤ t := div_nonneg hr hx.le
  refine ⟨t • x, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact div_mul_cancel₀ _ hx.ne'
  · rw [dist_eq_norm, show t • x - x = (t - 1) • x by rw [sub_smul, one_smul]]
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ = |(t - 1) * ‖x‖| := by rw [abs_mul, abs_of_nonneg hx.le]
      _ = _ := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hx.ne']

end Relocation

end DenseForests
