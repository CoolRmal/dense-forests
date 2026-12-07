module

public import DenseForests.SpiralPacking
public import Mathlib.Tactic.FieldSimp

/-!
# Completing a separated partial spiral

Only points at nearby radii can obstruct a placement. Annular packing
bounds the number of such prescribed points, and counting indices
bounds the number of earlier new points.
-/

@[expose] public section

namespace DenseForests

open Set

/-- Extending a separated partial spiral preserves separation with a
possibly smaller constant. Every occupied point is retained, and every
remaining prescribed radius receives exactly one point. -/
theorem complete_spiral {d : ℕ} (hd : 2 ≤ d) {S : Set (E d)} {ρ : ℝ}
    (hρ : 0 < ρ) (hsep : Separated S ρ) (index : S ↪ ℕ)
    (hindex : ∀ x : S, ‖x.val‖ = spiralRadius d (index x)) :
    ∃ u : ℕ → E d, (∀ n, ‖u n‖ = 1) ∧
      S ⊆ range (fun n ↦ spiralRadius d n • u n) ∧
      ∃ γ : ℝ, 0 < γ ∧ Separated (range (fun n ↦ spiralRadius d n • u n)) γ := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := d) (by omega)
  change 2 ≤ k + 1 at hd
  let d : ℕ := k + 1
  have hd0 : 0 < d := by omega
  have hk : 0 < k := by omega
  let s : ℝ := min (ρ / 2) 1
  have hs : 0 < s := lt_min (by positivity) zero_lt_one
  have hs₁ : s ≤ 1 := min_le_right ..
  have hsρ : 2 * s ≤ ρ := by
    have : s ≤ ρ / 2 := min_le_left ..
    linarith
  let A : ℝ := 4 * (d : ℝ) * 3 ^ (d - 1) / s ^ d
  let B : ℝ := 4 * (d : ℝ) * 3 ^ (d - 1) + 1
  let K := A + B
  have hK : 0 ≤ K := by dsimp [K, A, B]; positivity
  have hdR : 0 < (d : ℝ) := by positivity
  let γ := min s (1 / (4 * (d : ℝ) * (K + 1)))
  have hγ : 0 < γ := lt_min hs (by positivity)
  have hγs : γ ≤ s := min_le_left ..
  have hγ₁ : γ ≤ 1 := hγs.trans hs₁
  have hγρ : γ ≤ ρ := by linarith
  have hγK : γ ≤ 1 / (4 * (d : ℝ) * (K + 1)) := min_le_right ..
  have hgden : 0 < 2 * γ * (d : ℝ) := by positivity
  have hdiv : K + 1 ≤ 1 / (2 * γ * (d : ℝ)) := by
    apply (le_div_iff₀ hgden).mpr
    have hp := (le_div_iff₀ (by positivity : 0 < 4 * (d : ℝ) * (K + 1))).mp hγK
    nlinarith only [hp]
  have hpow : K + 1 ≤ (1 / (2 * γ * (d : ℝ))) ^ k := by
    have hbase : 1 ≤ 1 / (2 * γ * (d : ℝ)) := by linarith
    have h := pow_le_pow_right₀ hbase (by omega : 1 ≤ k)
    exact hdiv.trans (by simpa only [pow_one] using h)
  have hsep' : Separated S (2*s) := fun _ hx _ hy hne ↦ hsρ.trans (hsep hx hy hne)
  have hsep'' : Separated S γ := fun _ hx _ hy hne ↦ hγρ.trans (hsep hx hy hne)
  have fresh (n : ℕ)
      (old : (i : Fin n) → {x : E d // ‖x‖ = spiralRadius d i.val}) :
      ∃ x : E d, ‖x‖ = spiralRadius d n ∧
        (∀ y ∈ S, γ ≤ dist x y) ∧ (∀ i : Fin n, γ ≤ dist x (old i).val) := by
    let r := spiralRadius d n
    have hr : 1 ≤ r := one_le_spiralRadius d n
    have hr0 : 0 ≤ r := by linarith
    let F := S ∩ {x | |‖x‖ - r| ≤ 1}
    obtain ⟨hFfin, hFcard⟩ := annulus_packing hd0 hr hs hs₁ S hsep'
    obtain ⟨hAfin, hAcard⟩ := nearSpiralIndices_estimate hd0 hr
    let f (m : ℕ) : E d := if hm : m < n then (old ⟨m, hm⟩).val else 0
    let W := hFfin.toFinset ∪ hAfin.toFinset.image f
    have hWcard : (W.card : ℝ) ≤ K * r ^ (d - 1) := by
      have h₀ : W.card ≤ hFfin.toFinset.card + hAfin.toFinset.card :=
        (Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_image_le _)
      have h₁ : (W.card : ℝ) ≤ (hFfin.toFinset.card : ℝ) + (hAfin.toFinset.card : ℝ) := by
        exact_mod_cast h₀
      rw [← ncard_eq_toFinset_card _ hFfin, ← ncard_eq_toFinset_card _ hAfin] at h₁
      exact h₁.trans ((add_le_add hFcard hAcard).trans_eq (by dsimp [K, A, B]; ring))
    have hdsub : d - 1 = k := by omega
    have hRpow : 0 < r ^ k := pow_pos (by linarith) _
    have hless : (W.card : ℝ) < (r / (2 * γ * (d : ℝ))) ^ k := by
      rw [hdsub] at hWcard
      have h₁ : K * r ^ k < (K + 1) * r ^ k := by nlinarith
      have h₂ := mul_le_mul_of_nonneg_right hpow hRpow.le
      refine hWcard.trans_lt (h₁.trans_le (h₂.trans_eq ?_))
      simp only [div_eq_mul_inv, mul_pow, one_mul]
      ring
    have hN : (W.card : ℝ) < ((⌊r / ((2 * γ) * (k + 1 : ℝ))⌋₊ : ℝ) + 1) ^ k := by
      have hceil := Nat.lt_floor_add_one (r / (2 * γ * (d : ℝ)))
      have hk' : ((d : ℕ) : ℝ) = k + 1 := by simp [d]
      rw [hk'] at hless hceil
      exact hless.trans_le (pow_le_pow_left₀ (by positivity) hceil.le _)
    have hN' : W.card < (⌊r / ((2 * γ) * (k + 1 : ℝ))⌋₊ + 1) ^ k := by exact_mod_cast hN
    obtain ⟨x, hx, hxW⟩ := sphere_avoids_finset hr0 hγ W hN'
    have far (y : E d) (hy : ¬ |‖y‖ - r| ≤ 1) : γ ≤ dist x y := by
      have hh := abs_norm_sub_norm_le y x
      rw [hx, ← dist_eq_norm, dist_comm y x] at hh
      exact hγ₁.trans ((lt_of_not_ge hy).le.trans hh)
    refine ⟨x, hx, ?_, ?_⟩
    · intro y hy
      by_cases hy' : |‖y‖ - r| ≤ 1
      · exact hxW y (Finset.mem_union_left _ ((hFfin.mem_toFinset).2 ⟨hy, hy'⟩))
      · exact far y hy'
    · intro i
      by_cases hi : i.val ∈ nearSpiralIndices d r
      · apply hxW
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨i.val, (hAfin.mem_toFinset).2 hi, by simp [f, i.isLt]⟩
      · apply far
        simpa only [(old i).property, nearSpiralIndices, mem_ofPred_eq] using hi
  obtain ⟨p, hp, hSp, hpsep⟩ := extend_radial_placement hd0 hsep'' index hindex
    (fun n _ old ↦ fresh n old)
  obtain ⟨u, hu, hpu⟩ := radial_unit_factorization p hp
  have hfun : (fun n ↦ spiralRadius d n • u n) = p := funext hpu
  exact ⟨u, hu, hfun ▸ hSp, γ, hγ, hfun ▸ hpsep⟩

end DenseForests
