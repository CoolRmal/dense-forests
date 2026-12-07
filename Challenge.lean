module

public import Mathlib

/-!
# Uniformly discrete dense forests

The first target gives two-sided counts in rotated boxes. The second prescribes
exactly one point at each radius \((n+1)^{1/d}\) and bounds visibility at all
scales up to one.
-/

@[expose] public section

noncomputable section
open scoped BigOperators
open Set MeasureTheory

namespace DenseForests

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure Box (d : ℕ) where
  center : E d
  axes : E d ≃ₗᵢ[ℝ] E d
  side : Fin d → ℝ
  pos : ∀ i, 0 < side i

variable {d : ℕ}

def Separated (F : Set (E d)) (r : ℝ) : Prop :=
  F.Pairwise fun x y ↦ r ≤ dist x y

def Visible (F : Set (E d)) (ε L : ℝ) : Prop :=
  ∀ x y : E d, L ≤ dist x y → ∃ z ∈ F, ∃ w ∈ segment ℝ x y, dist z w ≤ ε

def LogVisibility (F : Set (E d)) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    Visible F ε (A * ε ^ (1 - (d : ℤ)) * Real.log (2 / ε))

namespace Box

variable (B : Box d)

def carrier : Set (E d) :=
  {x | ∀ i, |(B.axes.symm (x - B.center)) i| ≤ B.side i / 2}

def openCarrier : Set (E d) :=
  {x | ∀ i, |(B.axes.symm (x - B.center)) i| < B.side i / 2}

def vol : ℝ := ∏ i, B.side i

def width [NeZero d] : ℝ := Finset.univ.inf' Finset.univ_nonempty B.side

end Box

/-- Density-one counts up to a fixed relative error in all rotated boxes above
the logarithmic volume threshold. -/
theorem exists_box_forest (d : ℕ) (hd : 2 ≤ d) (τ : ℝ) (hτ : 0 < τ) (hτ₁ : τ < 1) :
    letI : NeZero d := ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∃ (F : Set (E d)) (r C : ℝ), 0 < r ∧ 0 < C ∧ Separated F r ∧ LogVisibility F ∧
      ∀ B : Box d, C * Real.log (2 + 1 / B.width) ≤ B.vol →
        |((F ∩ B.carrier).ncard : ℝ) - B.vol| ≤ τ * B.vol ∧
        |((F ∩ B.openCarrier).ncard : ℝ) - B.vol| ≤ τ * B.vol := by
  sorry

/-- A uniformly discrete spiral with logarithmic visibility. -/
theorem exists_spiral_forest (d : ℕ) (hd : 2 ≤ d) :
    ∃ (u : ℕ → E d) (r : ℝ), (∀ n, ‖u n‖ = 1) ∧ 0 < r ∧
      let F := Set.range fun n : ℕ ↦ ((n + 1 : ℝ) ^ (1 / (d : ℝ))) • u n
      Separated F r ∧ LogVisibility F := by
  sorry

end DenseForests
