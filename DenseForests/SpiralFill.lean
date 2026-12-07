module

public import DenseForests.SpiralVisibility
public import Mathlib.Data.Fin.Basic

/-!
# Filling unused radii

The recursion keeps every prescribed point fixed. At a missing radius it
only asks for a point avoiding the original set and the previously
inserted points. Quantitative bounds on the number of forbidden locations
can be supplied independently of this recursion.
-/

@[expose] public section

namespace DenseForests

open Set

/-- Extend a partial spiral to all radii once a local avoidance criterion
is available for each missing radius. -/
theorem extend_radial_placement {d : ℕ} (hd : 0 < d) {S : Set (E d)}
    {r : ℝ} (hsep : Separated S r) (index : S ↪ ℕ)
    (hindex : ∀ x : S, ‖x.val‖ = spiralRadius d (index x))
    (hfresh : ∀ n : ℕ, n ∉ range index →
      ∀ old : (i : Fin n) → {x : E d // ‖x‖ = spiralRadius d i.val},
        ∃ x : E d, ‖x‖ = spiralRadius d n ∧
          (∀ y ∈ S, r ≤ dist x y) ∧ (∀ i : Fin n, r ≤ dist x (old i).val)) :
    ∃ p : ℕ → E d, (∀ n, ‖p n‖ = spiralRadius d n) ∧
      S ⊆ range p ∧ Separated (range p) r := by
  classical
  have hgiven (n : ℕ) (hn : n ∈ range index) :
      ∃ x : E d, x ∈ S ∧ ‖x‖ = spiralRadius d n := by
    obtain ⟨x, rfl⟩ := hn
    exact ⟨x.val, x.property, hindex x⟩
  let get (n : ℕ) (hn : n ∈ range index) : {x : E d // ‖x‖ = spiralRadius d n} :=
    ⟨(hgiven n hn).choose, (hgiven n hn).choose_spec.2⟩
  let add
      (n : ℕ) (hn : n ∉ range index)
      (old : (i : Fin n) → {x : E d // ‖x‖ = spiralRadius d i.val}) :
      {x : E d // ‖x‖ = spiralRadius d n} :=
    ⟨(hfresh n hn old).choose, (hfresh n hn old).choose_spec.1⟩
  let p (n : ℕ) : {x : E d // ‖x‖ = spiralRadius d n} :=
    Nat.strongRecOn n fun n h ↦ if hn : n ∈ range index then get n hn
      else add n hn fun i ↦ h i.val i.isLt
  have pgiven (n : ℕ) (hn : n ∈ range index) : p n = get n hn := by
    conv_lhs =>
      simp only [p]
      rw [Nat.strongRecOn_eq]
    exact dite_eq_left hn
  have pnew (n : ℕ) (hn : n ∉ range index) :
      p n = add n hn (fun i ↦ p i.val) := by
    conv_lhs =>
      simp only [p]
      rw [Nat.strongRecOn_eq]
    exact dite_eq_right hn
  have pmem (n : ℕ) (hn : n ∈ range index) : (p n).val ∈ S := by
    rw [pgiven n hn]
    exact (hgiven n hn).choose_spec.1
  have psep (n m : ℕ) (hnm : n < m) : r ≤ dist (p n).val (p m).val := by
    have hne : (p n).val ≠ (p m).val := by
      intro h
      have hnorm := congrArg norm h
      rw [(p n).property, (p m).property] at hnorm
      exact (spiralRadius_strictMono hd hnm).ne hnorm
    by_cases hm : m ∈ range index
    · by_cases hn : n ∈ range index
      · exact hsep (pmem n hn) (pmem m hm) hne
      · rw [pnew n hn]
        exact (hfresh n hn (fun i ↦ p i.val)).choose_spec.2.1 _ (pmem m hm)
    · rw [dist_comm, pnew m hm]
      exact (hfresh m hm (fun i ↦ p i.val)).choose_spec.2.2 ⟨n, hnm⟩
  refine ⟨fun n ↦ (p n).val, fun n ↦ (p n).property, ?_, ?_⟩
  · intro x hx
    let n := index ⟨x, hx⟩
    have hn : n ∈ range index := ⟨⟨x, hx⟩, rfl⟩
    refine ⟨n, ?_⟩
    classical
    have heq (x y : E d) (hx : x ∈ S) (hy : y ∈ S) (hN : ‖x‖ = ‖y‖) : x = y := by
      have he : spiralRadius d (index ⟨x, hx⟩) = spiralRadius d (index ⟨y, hy⟩) := by
        rw [← hindex, ← hindex]
        exact hN
      exact congrArg (fun t : S ↦ t.val)
        (index.injective ((spiralRadius_strictMono hd).injective he))
    apply heq _ _ (pmem n hn) hx
    exact (p n).property.trans (hindex ⟨x, hx⟩).symm
  · intro x hx y hy hxy
    rcases hx with ⟨n, rfl⟩
    rcases hy with ⟨m, rfl⟩
    have hm : n ≠ m := by rintro rfl; exact hxy rfl
    rcases lt_or_gt_of_ne hm with h | h
    · exact psep n m h
    · rw [dist_comm]
      exact psep m n h

/-- A point of positive radius can be written as that radius times a unit
vector. -/
theorem radial_unit_factorization {d : ℕ} (p : ℕ → E d)
    (hp : ∀ n, ‖p n‖ = spiralRadius d n) :
    ∃ u : ℕ → E d, (∀ n, ‖u n‖ = 1) ∧ (∀ n, spiralRadius d n • u n = p n) := by
  let u (n : ℕ) : E d := (spiralRadius d n)⁻¹ • p n
  refine ⟨u, ?_, ?_⟩
  · intro n
    simp [u, norm_smul, Real.norm_eq_abs, abs_of_pos (spiralRadius_pos d n), hp,
      (spiralRadius_pos d n).ne']
  · intro n
    simp [u, smul_smul, (spiralRadius_pos d n).ne']

end DenseForests
