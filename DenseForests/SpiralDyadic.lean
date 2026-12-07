module

public import DenseForests.SpiralGrowth
public import DenseForests.Annulus
public import DenseForests.DyadicGrowth

/-!
# From counts in dyadic shells to a spiral

A fixed dilation multiplies the number of available radii in each shell
without changing its point count. This makes room for the matching.
-/

@[expose] public section

namespace DenseForests

open Set

/-- A fixed choice of dyadic partitions, independent of the forest. -/
structure DyadicShellPartition (d : ℕ) where
  n : ℕ → ℕ
  b : ℕ → ℝ
  npos : ∀ j : ℕ, 0 < j → 0 < n j
  lo : ∀ j : ℕ, 0 < j → (j : ℝ) / ((2 : ℝ)^j)^(d-1) ≤ b j
  hi : ∀ j : ℕ, 0 < j → b j ≤ 2 * ((j : ℝ) / ((2 : ℝ)^j)^(d-1))
  card_le : ∀ j : ℕ, 0 < j → n j ≤ 2^(j*d)
  length : ∀ j : ℕ, 0 < j → (n j : ℝ) * b j = (2 : ℝ)^j
  cover : ∀ j : ℕ, 0 < j → ∀ r ∈ Ico ((2 : ℝ)^j) (2 * (2 : ℝ)^j),
    ∃ i : Fin (n j), r ∈ Ico ((2 : ℝ)^j + i.val * b j) ((2 : ℝ)^j + (i.val + 1) * b j)
  disjoint : ∀ j : ℕ, 0 < j → Pairwise (fun i l : Fin (n j) ↦
    Disjoint (Ico ((2 : ℝ)^j + i.val * b j) ((2 : ℝ)^j + (i.val + 1) * b j))
      (Ico ((2 : ℝ)^j + l.val * b j) ((2 : ℝ)^j + (l.val + 1) * b j)))

theorem dyadicShellPartition_nonempty {d : ℕ} (hd : 0 < d) :
    Nonempty (DyadicShellPartition d) := by
  classical
  have h (j : ℕ) : ∃ (n : ℕ) (b : ℝ), (0 < j → 0 < n) ∧
      (0 < j → (j : ℝ) / ((2 : ℝ)^j)^(d-1) ≤ b) ∧
      (0 < j → b ≤ 2 * ((j : ℝ) / ((2 : ℝ)^j)^(d-1))) ∧
      (0 < j → n ≤ 2^(j*d)) ∧
      (0 < j → (n : ℝ) * b = (2 : ℝ)^j) ∧
      (0 < j → ∀ r ∈ Ico ((2 : ℝ)^j) (2 * (2 : ℝ)^j),
        ∃ i : Fin n, r ∈ Ico ((2 : ℝ)^j + i.val * b) ((2 : ℝ)^j + (i.val + 1) * b)) ∧
      (0 < j → Pairwise (fun i l : Fin n ↦
        Disjoint (Ico ((2 : ℝ)^j + i.val * b) ((2 : ℝ)^j + (i.val + 1) * b))
          (Ico ((2 : ℝ)^j + l.val * b) ((2 : ℝ)^j + (l.val + 1) * b)))) := by
    by_cases hj : 0 < j
    · obtain ⟨n, b, hn, hlo, hhi, hcard, hlen, hcov, hdj⟩ := exists_dyadic_annular_partition hd hj
      exact ⟨n, b, fun _ ↦ hn, fun _ ↦ hlo, fun _ ↦ hhi, fun _ ↦ hcard, fun _ ↦ hlen, fun _ ↦ hcov, fun _ ↦ hdj⟩
    · exact ⟨0, 0, fun h ↦ (hj h).elim, fun h ↦ (hj h).elim, fun h ↦ (hj h).elim,
        fun h ↦ (hj h).elim, fun h ↦ (hj h).elim, fun h ↦ (hj h).elim, fun h ↦ (hj h).elim⟩
  choose n b hn hlo hhi hcard hlen hc hdj using h
  exact ⟨⟨n, b, hn, hlo, hhi, hcard, hlen, hc, hdj⟩⟩

namespace DyadicShellPartition

variable {d : ℕ} (P : DyadicShellPartition d)

def inner (j : ℕ) (i : Fin (P.n j)) : ℝ := (2 : ℝ)^j + i.val * P.b j

def outer (j : ℕ) (i : Fin (P.n j)) : ℝ := (2 : ℝ)^j + (i.val + 1) * P.b j

theorem b_pos {j : ℕ} (hj : 0 < j) : 0 < P.b j :=
  (show (0 : ℝ) < (j : ℝ) / ((2 : ℝ)^j)^(d-1) by positivity).trans_le (P.lo j hj)

theorem bounds {j : ℕ} (hj : 0 < j) (i : Fin (P.n j)) :
    (2:ℝ)^j ≤ P.inner j i ∧ P.inner j i ≤ P.outer j i ∧
    P.outer j i ≤ 2 * (2:ℝ)^j := by
  have h₁ := P.b_pos hj
  have h₂ : (i.val : ℝ) + 1 ≤ (P.n j : ℝ) := by exact_mod_cast i.isLt
  have h := mul_le_mul_of_nonneg_right h₂ h₁.le
  rw [P.length j hj] at h
  dsimp [inner, outer]
  exact ⟨le_add_of_nonneg_right (by positivity), by linarith, by linarith⟩

theorem width {j : ℕ} (i : Fin (P.n j)) : P.outer j i - P.inner j i = P.b j := by
  dsimp [inner, outer]
  ring

theorem pairwise_disjoint_indices {J : ℕ} (hJ : 0 < J) :
    Pairwise (fun (i j : Σ j : {n : ℕ // J ≤ n}, Fin (P.n j.val)) ↦
      Disjoint (Ico (P.inner i.1.val i.2) (P.outer i.1.val i.2))
        (Ico (P.inner j.1.val j.2) (P.outer j.1.val j.2))) := by
  intro i j hij
  apply disjoint_left.mpr
  intro r hi hj
  have h₂ (i : Σ j : {n : ℕ // J ≤ n}, Fin (P.n j.val)) :=
    P.bounds (hJ.trans_le i.1.property) i.2
  have hneq : i.1.val = j.1.val := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · have h := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (Nat.succ_le_of_lt hl)
      rw [pow_succ, mul_comm] at h
      linarith [((h₂ i).2.2.trans h).trans (h₂ j).1, hi.2, hj.1]
    · have h := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (Nat.succ_le_of_lt hl)
      rw [pow_succ, mul_comm] at h
      linarith [((h₂ j).2.2.trans h).trans (h₂ i).1, hi.1, hj.2]
  have hsub : i.1 = j.1 := Subtype.ext hneq
  rcases i with ⟨j₀, i₀⟩
  rcases j with ⟨j₁, i₁⟩
  change j₀ = j₁ at hsub
  subst j₁
  have hn : i₀ ≠ i₁ := fun h ↦ hij (by subst i₁; rfl)
  exact (disjoint_left.mp (P.disjoint j₀.val (hJ.trans_le j₀.property) hn)) hi hj

end DyadicShellPartition

private theorem image_inter_radialShell {d : ℕ} {F : Set (E d)} {D : ℝ}
    (hD : 0 < D) (a b : ℝ) :
    ((D • ·) '' F) ∩ radialShell (D * a) (D * b) =
      ((D • ·) '' (F ∩ radialShell a b)) := by
  have h (x : E d) : D • x ∈ radialShell (D * a) (D * b) ↔ x ∈ radialShell a b := by
    change (D * a ≤ ‖D • x‖ ∧ ‖D • x‖ < D * b) ↔ (a ≤ ‖x‖ ∧ ‖x‖ < b)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hD,
      mul_le_mul_iff_right₀ hD, mul_lt_mul_iff_right₀ hD]
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    exact ⟨y, ⟨hy, (h y).mp hx⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy.1, rfl⟩, (h y).mpr hy.2⟩

/-- A uniform upper bound proportional to the dyadic scale index supplies
enough available radii after a fixed dilation. -/
theorem spiral_of_dyadic_shell_counts {d : ℕ} (hd : 2 ≤ d) {F : Set (E d)}
    {ρ : ℝ} (hρ : 0 < ρ) (hsep : Separated F ρ) (hvis : LogVisibility F)
    (P : DyadicShellPartition d) {J : ℕ} (hJ : 0 < J) {C : ℝ} (hC : 0 ≤ C)
    (hcount : ∀ j ≥ J, ∀ i : Fin (P.n j),
      let A := F ∩ radialShell (P.inner j i) (P.outer j i)
      A.Finite ∧ (A.ncard : ℝ) ≤ C * j) :
    ∃ u : ℕ → E d, (∀ n, ‖u n‖ = 1) ∧
      (∃ γ : ℝ, 0 < γ ∧ Separated (range (fun n ↦ spiralRadius d n • u n)) γ) ∧
      LogVisibility (range (fun n ↦ spiralRadius d n • u n)) := by
  classical
  let D : ℝ := C + 1
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  let G := ((D • ·) : E d → E d) '' F
  have hGsep : Separated G (D*ρ) := Box.separated_scale hD0 hsep
  have hGvis : LogVisibility G := logVisibility_smul hvis hD
  let C' : ℝ := 4 * D ^ 2 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  obtain ⟨K₁, hK₁, hcut⟩ := log_over_radius_cutoff hC'
  let ε₀ := min (D*ρ/2) 1
  have hε₀ : 0 < ε₀ := lt_min (by positivity) zero_lt_one
  have hε₀₁ : ε₀ ≤ 1 := min_le_right ..
  let r₀ := K₁ * ε₀⁻¹ * Real.log (2 / ε₀)
  obtain ⟨m, hm⟩ := exists_nat_gt (r₀ / D)
  let J' := max J m
  have hJJ' : J ≤ J' := le_max_left ..
  have hJ' : 0 < J' := hJ.trans_le hJJ'
  let R₀ := D * (2:ℝ)^J'
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  have hR₀' : r₀ ≤ R₀ := by
    have hp (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ)^n := by
      induction n with
      | zero => norm_num
      | succ n hn =>
        rw [pow_succ, Nat.cast_succ]
        linarith [Nat.cast_nonneg (α := ℝ) n]
    have hmle : (m : ℝ) ≤ (2 : ℝ)^m := by linarith [hp m]
    have hpow : (2:ℝ)^m ≤ (2:ℝ)^J' :=
      pow_le_pow_right₀ (by norm_num) (le_max_right ..)
    have hh : r₀ / D ≤ (2:ℝ)^J' := hm.le.trans (hmle.trans hpow)
    simpa only [R₀, mul_comm] using (div_le_iff₀ hD0).mp hh
  let I := Σ j : {j : ℕ // J' ≤ j}, Fin (P.n j.val)
  let a (i : I) := D * P.inner i.1.val i.2
  let b (i : I) := D * P.outer i.1.val i.2
  have bounds (i : I) : (2:ℝ)^i.1.val ≤ P.inner i.1.val i.2 ∧
      P.inner i.1.val i.2 ≤ P.outer i.1.val i.2 ∧
      P.outer i.1.val i.2 ≤ 2 * (2:ℝ)^i.1.val :=
    P.bounds (hJ'.trans_le i.1.property) _
  have ha (i : I) : 0 < a i :=
    mul_pos hD0 (lt_of_lt_of_le (by positivity) (bounds i).1)
  have hab (i : I) : a i ≤ b i := mul_le_mul_of_nonneg_left (bounds i).2.1 hD0.le
  have hR₀b (i : I) : R₀ ≤ a i := by
    apply mul_le_mul_of_nonneg_left _ hD0.le
    exact (pow_le_pow_right₀ (by norm_num) i.1.property).trans (bounds i).1
  have hbh (i : I) : b i - a i = D * P.b i.1.val := by
    dsimp [a, b]
    rw [← mul_sub, P.width]
  have bsize (i : I) : b i - a i ≤ C' * Real.log (2 + b i) / b i := by
    have hb := P.hi i.1.val (hJ'.trans_le i.1.property)
    rw [hbh]
    exact dyadic_shell_width_upper hd hD (hJ'.trans_le i.1.property)
      (by simpa only [mul_div_assoc] using hb)
      ((bounds i).1.trans (bounds i).2.1) (bounds i).2.2
  have hdisj : Pairwise fun i j ↦ Disjoint (Ico (a i) (b i)) (Ico (a j) (b j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro r hi hj
    have unscale (i : I) (h : r ∈ Ico (a i) (b i)) :
        r / D ∈ Ico (P.inner i.1.val i.2) (P.outer i.1.val i.2) := by
      exact ⟨(le_div_iff₀ hD0).mpr (by simpa only [a, mul_comm] using h.1),
        (div_lt_iff₀ hD0).mpr (by simpa only [b, mul_comm] using h.2)⟩
    exact (disjoint_left.mp (P.pairwise_disjoint_indices hJ' hij)) (unscale i hi) (unscale j hj)
  have hcover : ∀ x ∈ G, R₀ ≤ ‖x‖ → ∃ i, x ∈ radialShell (a i) (b i) := by
    rintro x ⟨y, _, rfl⟩ hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hD0] at hx
    have hy₀ : (2:ℝ)^J' ≤ ‖y‖ := le_of_mul_le_mul_left hx hD0
    obtain ⟨j, hj, h₁, h₂⟩ := exists_dyadic_annulus hy₀
    obtain ⟨i, hi⟩ := P.cover j (hJ'.trans_le hj) ‖y‖
      ⟨h₁, by simpa [pow_succ, mul_comm] using h₂⟩
    refine ⟨⟨⟨j, hj⟩, i⟩, ?_⟩
    change D * P.inner j i ≤ ‖D • y‖ ∧ ‖D • y‖ < D * P.outer j i
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hD0, mul_le_mul_iff_right₀ hD0,
      mul_lt_mul_iff_right₀ hD0]
  have hfin (i : I) : (G ∩ radialShell (a i) (b i)).Finite := by
    change (((D • ·) : E d → E d) '' F ∩ radialShell (D * P.inner i.1.val i.2)
      (D * P.outer i.1.val i.2)).Finite
    rw [image_inter_radialShell hD0]
    exact (hcount _ (hJJ'.trans i.1.property) i.2).1.image _
  have havail (i : I) : (G ∩ radialShell (a i) (b i)).ncard ≤
      (radialIndices d (a i) (b i)).ncard := by
    let j := i.1.val
    have hj : J ≤ j := hJJ'.trans i.1.property
    have hj0 : 0 < j := hJ.trans_le hj
    have hj1 : 1 ≤ (j : ℝ) := by exact_mod_cast hj0
    have heq := image_inter_radialShell (F := F) hD0 (P.inner j i.2) (P.outer j i.2)
    change G ∩ radialShell (a i) (b i) = _ at heq
    rw [heq, Set.ncard_image_of_injective _ (fun x y h ↦ by
      simpa [smul_smul, hD0.ne'] using congrArg (D⁻¹ • ·) h)]
    have ha₁ : 1 ≤ a i :=
      hD.trans ((le_mul_of_one_le_right hD0.le (one_le_pow₀ (by norm_num))).trans
        (mul_le_mul_of_nonneg_left (bounds i).1 hD0.le))
    have hcap := radialIndices_ncard_ge (by omega : 0 < d) ha₁ (hab i)
    have hlower := pow_sub_pow_lower (by omega : 0 < d) (ha i).le (hab i)
    have hDb : D * ((j : ℝ) / ((2:ℝ)^j)^(d-1)) ≤ b i - a i :=
      (mul_le_mul_of_nonneg_left (P.lo j hj0) hD0.le).trans_eq (hbh i).symm
    have hap : (D * (2:ℝ)^j)^(d-1) ≤ (a i)^(d-1) :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (bounds i).1 hD0.le) _
    have hmul := mul_le_mul hap hDb (by positivity) (pow_nonneg (ha i).le _)
    have hfactor : (d : ℝ) * ((D * (2:ℝ)^j)^(d-1) *
        (D * ((j : ℝ) / ((2:ℝ)^j)^(d-1)))) = (d : ℝ) * D^d * j := by
      have hde : D ^ (d-1) * D = D ^ d := by rw [← pow_succ]; congr; omega
      rw [mul_pow, ← hde]
      field_simp
    have hc : (d : ℝ) * D^d ≥ C + 1 := by
      have hdR : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      exact (le_self_pow₀ hD (by omega : d ≠ 0)).trans
        (le_mul_of_one_le_left (by positivity) hdR)
    have hcd := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) j)
    have hhm : (d : ℝ) * D^d * j ≤ (d : ℝ) * ((a i)^(d-1) * (b i - a i)) :=
      hfactor ▸ mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) d)
    have hres : C * j ≤ ((radialIndices d (a i) (b i)).ncard : ℝ) := by
      linarith only [hcap, hlower, hhm, hcd, hj1]
    exact_mod_cast (hcount j hj i.2).2.trans hres
  have hwidth (i : I) : b i - a i ≤ D * ρ / 4 := by
    have hge := hR₀'.trans ((hR₀b i).trans (hab i))
    have hsmall := (hcut ε₀ hε₀ hε₀₁).2 _ hge
    have he := min_le_left (D*ρ/2) (1:ℝ)
    linarith [bsize i]
  let K := R₀ / Real.log 2 + K₁
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine spiral_of_radial_shells hd (mul_pos hD0 hρ) hGsep hGvis ha hab hdisj hR₀ hcover
    hfin havail hwidth hK ?_
  intro ε hε he
  let R := K₁ * ε⁻¹ * Real.log (2 / ε)
  refine ⟨max R₀ R, le_max_left .., ?_, fun i hi ↦ ?_⟩
  · have hR := mul_le_mul_of_nonneg_left (planar_scale_le_visibilityScale hd hε he) hK₁.le
    rw [← mul_assoc] at hR
    have hR₀scale := mul_le_mul_of_nonneg_left
      (visibilityScale_ge_log_two (by omega : 1 ≤ d) hε he)
      (div_nonneg hR₀ hlog2.le)
    rw [div_mul_cancel₀ _ hlog2.ne'] at hR₀scale
    dsimp [K]
    apply max_le <;> linarith [mul_nonneg hK₁.le
      (hlog2.le.trans (visibilityScale_ge_log_two (by omega : 1 ≤ d) hε he))]
  · exact (bsize i).trans ((hcut ε hε he).2 _ ((le_max_right ..).trans hi))

end DenseForests
