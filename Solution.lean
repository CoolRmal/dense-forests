module

public import DenseForests

/-! Entry points compared against the independent statements in Challenge. -/

public section

open Set MeasureTheory

namespace DenseForests

theorem exists_box_forest (d : ℕ) (hd : 2 ≤ d) (τ : ℝ) (hτ : 0 < τ) (hτ₁ : τ < 1) :
    letI : NeZero d := ⟨by omega⟩
    ∃ (F : Set (E d)) (r C : ℝ), 0 < r ∧ 0 < C ∧ Separated F r ∧ LogVisibility F ∧
      ∀ B : Box d, C * Real.log (2 + 1 / B.width) ≤ B.vol →
        |((F ∩ B.carrier).ncard : ℝ) - B.vol| ≤ τ * B.vol ∧
        |((F ∩ B.openCarrier).ncard : ℝ) - B.vol| ≤ τ * B.vol :=
  exists_box_forest_proof d hd τ hτ hτ₁

theorem exists_spiral_forest (d : ℕ) (hd : 2 ≤ d) :
    ∃ (u : ℕ → E d) (r : ℝ), (∀ n, ‖u n‖ = 1) ∧ 0 < r ∧
      let F := Set.range fun n : ℕ ↦ ((n + 1 : ℝ) ^ (1 / (d : ℝ))) • u n
      Separated F r ∧ LogVisibility F :=
  exists_spiral_forest_proof d hd

end DenseForests
