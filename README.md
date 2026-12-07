# Uniformly discrete forests with logarithmic visibility

In every dimension \(d\ge 2\), the two theorems give:

1. A uniformly discrete set with relative counting error at most \(\tau\) in every rotated open or closed box of volume at least \(C_{d,\tau}\log(2+1/w)\), where \(w\) is the shortest side. It has visibility \(O_d(\varepsilon^{-(d-1)}\log(2/\varepsilon))\).
2. A uniformly discrete spiral with a point at each radius \(n^{1/d}\), \(n\ge 1\), and the same visibility bound.

Kashkan asks for uniform separation with logarithmic visibility in the conclusion of *Dense Forests with Low Visibility*. Adicéam and Tsokanos conjectured that a spiral with these radii cannot be a dense forest. Ailon Tevet conjectured existence with freely chosen directions. The citations and provenance are in [formalization.yaml](formalization.yaml). Priority and the existence of closely related prior formalizations have not been established.

The proof uses a finite probability space at each dyadic refinement. Copying a period and independently displacing its points preserves the previous tent density in expectation. Square-root concentration controls the box and thin-shell averages. The shell estimate then bounds how many points need to be assigned the prescribed radii, and a separated grid supplies points at the unused radii. The Lean proof follows this construction with explicit choices of scale cutoffs and constants. It allows arbitrary orientations and takes volume to be the product of positive side lengths, which equals Lebesgue volume in those coordinates.

The [manuscript source](paper/dense-forests.tex) gives both proofs. The Lean targets are `DenseForests.exists_box_forest` and `DenseForests.exists_spiral_forest` in [Solution.lean](Solution.lean). The standalone [Challenge.lean](Challenge.lean) states the comparison targets using Mathlib. [comparator.json](comparator.json) lists the two declarations and the allowed axioms.

Run `lake exe cache get` to fetch the Mathlib build cache, then `lake build` to check the development. The Palomar mechanical preflight workflow runs the submission pipeline on the selected commit.
