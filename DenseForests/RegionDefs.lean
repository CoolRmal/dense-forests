module

public import DenseForests.Periodic
public import DenseForests.CountSandwich

/-! Fields and normalized integrals of tents. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Finset
open scoped BigOperators

namespace DenseForests

open Thinning
variable {d : ℕ}

def regionAverage (U : Set (E d)) (V : ℝ) (f : E d → ℝ) : ℝ :=
  (∫ x in U, f x) / V

def coords (c : Site d → Fin d → ℝ) (z : Site d) : E d := WithLp.toLp 2 (c z)

def siteField (S : Set (Site d)) (c : Site d → Fin d → ℝ) (s : ℝ) : E d → ℝ :=
  euclideanField (fun i : S ↦ coords c i.val) s

end DenseForests
