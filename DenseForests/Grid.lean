module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! Finite nets for a bounded family given by finitely many real coordinates. -/

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace DenseForests

private def gridIndex (P : ℕ) (x : ℝ) (hx : |x| ≤ P) : Fin (2 * P^9 + 1) := by
  have hmax : (x + P) * (P:ℝ)^8 ≤ ((2*P^9 : ℕ):ℝ) := by
    push_cast
    have h := mul_le_mul_of_nonneg_right (show x + (P:ℝ) ≤ 2*P by
      have := (abs_le.mp hx).2
      linarith) (pow_nonneg (Nat.cast_nonneg P) 8)
    exact h.trans_eq (by ring)
  exact ⟨⌊(x + P) * (P:ℝ)^8⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hmax)⟩

private theorem gridIndex_close {P : ℕ} (hP : 0 < P) {x y : ℝ}
    (hx : |x| ≤ P) (hy : |y| ≤ P) (h : gridIndex P x hx = gridIndex P y hy) :
    |x-y| ≤ ((P:ℝ)^8)⁻¹ := by
  have hn (z : ℝ) (hz : |z| ≤ P) : 0 ≤ (z + P) * (P:ℝ)^8 := by
    apply mul_nonneg _ (by positivity)
    have := (abs_le.mp hz).1
    linarith
  have he := congrArg Fin.val h
  change ⌊(x + P) * (P:ℝ)^8⌋₊ = ⌊(y + P) * (P:ℝ)^8⌋₊ at he
  have hh (z : ℝ) (hz : |z| ≤ P) :
      (⌊(z+P)*(P:ℝ)^8⌋₊:ℝ) ≤ (z+P)*(P:ℝ)^8 ∧
      (z+P)*(P:ℝ)^8 < (⌊(z+P)*(P:ℝ)^8⌋₊:ℝ)+1 :=
    ⟨Nat.floor_le (hn z hz), Nat.lt_floor_add_one _⟩
  have hx' := hh x hx
  rw [he] at hx'
  have hy' := hh y hy
  have hp : 0 < (P:ℝ)^8 := pow_pos (Nat.cast_pos.mpr hP) _
  rw [← one_div, le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, abs_le]
  constructor <;> linarith

/-- Round coordinates to a grid of mesh one over the eighth power of the parameter.
Choose one point of the original family in each occupied grid cell. -/
theorem exists_parameter_net {X ι : Type*} [Fintype ι] (S : Set X)
    (coord : X → ι → ℝ) {P : ℕ} (hP : 0 < P)
    (hcoord : ∀ x ∈ S, ∀ i, |coord x i| ≤ P) :
    ∃ A : Finset X, A.card ≤ (2 * P^9 + 1) ^ Fintype.card ι ∧
      (∀ x ∈ A, x ∈ S) ∧
      ∀ x ∈ S, ∃ y ∈ A, ∀ i, |coord x i - coord y i| ≤ ((P:ℝ)^8)⁻¹ := by
  let f (x : S) (i : ι) := gridIndex P (coord x i) (hcoord x x.property i)
  let choose (k : Set.range f) : S := k.property.choose
  have hf (k : Set.range f) : f (choose k) = k := k.property.choose_spec
  let A := (univ : Finset (Set.range f)).image (fun k ↦ (choose k : X))
  refine ⟨A, ?_, ?_, ?_⟩
  · apply card_image_le.trans
    rw [card_univ]
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      (Fintype.card_subtype_le (· ∈ Set.range f))
  · intro x hx
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    exact (choose k).property
  · intro x hx
    let k : Set.range f := ⟨f ⟨x,hx⟩, ⟨⟨x,hx⟩,rfl⟩⟩
    refine ⟨choose k, mem_image.mpr ⟨k, mem_univ _, rfl⟩, fun i ↦ ?_⟩
    apply gridIndex_close hP (hcoord x hx i) (hcoord _ (choose k).property i)
    have he := congrFun (hf k) i
    exact he.symm

end DenseForests
