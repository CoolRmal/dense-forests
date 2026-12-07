module

public import DenseForests.Box
public import DenseForests.Shell

/-! Tangent boxes cover a thick spherical shell. The cover comes from mesh
cells in the tangential coordinates of a finite family of signed charts. -/

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace BigOperators

namespace DenseForests

private def spread (n : ℕ) : ℝ := 2 * ((n+1 : ℕ) : ℝ)^3

private theorem spread_pos (n : ℕ) : 0 < spread n := by
  unfold spread
  positivity

private theorem chart_dist_le {R h t : ℝ} (hR : 0 < R) (hh : 0 ≤ h) (hl : h ≤ R)
    (ht : h ≤ t) {n : ℕ} (i : Fin (n+1)) (b : Bool) {x y : E (n+1)}
    (hx : x ∈ shell R h) (hy : y ∈ shell R h)
    (hxi : R / ((n+1 : ℕ) : ℝ) ≤ shellSign b * x i)
    (hyi : R / ((n+1 : ℕ) : ℝ) ≤ shellSign b * y i)
    (hdiff : ∀ k : Fin n, |x (i.succAbove k) - y (i.succAbove k)| ≤ t) :
    ‖x-y‖ ≤ spread n * t := by
  let D : ℝ := (n+1 : ℕ)
  have hD : 1 ≤ D := by dsimp [D]; exact_mod_cast Nat.succ_pos n
  have hD0 : 0 < D := by linarith
  have hD2 : 1 ≤ D^2 := by nlinarith
  have ht0 : 0 ≤ t := hh.trans ht
  have hcoord (z : E (n+1)) (hz : z ∈ shell R h) (k : Fin (n+1)) :
      |z k| ≤ 2*R := by
    have h0 := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z k
    exact h0.trans (by linarith [hz.2])
  have hother (k : Fin n) :
      |x (i.succAbove k)^2 - y (i.succAbove k)^2| ≤ t * (4*R) := by
    rw [show x (i.succAbove k)^2 - y (i.succAbove k)^2 =
      (x (i.succAbove k) - y (i.succAbove k)) * (x (i.succAbove k) + y (i.succAbove k)) by ring,
      abs_mul]
    apply mul_le_mul (hdiff k) ?_ (abs_nonneg _) ht0
    exact (abs_add_le _ _).trans (by linarith [hcoord x hx (i.succAbove k), hcoord y hy (i.succAbove k)])
  have hmain : |x i^2 - y i^2| ≤ 4*D*R*t := by
    have hsplit : x i ^ 2 - y i ^ 2 = ‖x‖ ^ 2 - ‖y‖ ^ 2 -
        ∑ k : Fin n, (x (i.succAbove k)^2 - y (i.succAbove k)^2) := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ i, Finset.sum_sub_distrib]
      ring
    rw [hsplit, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    have hsum : |∑ k : Fin n, (x (i.succAbove k)^2 - y (i.succAbove k)^2)|
        ≤ (n : ℝ) * (t * (4*R)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa using (Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hother k)
    have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ 3 * R by positivity)
    dsimp [D]
    push_cast
    nlinarith [shell_norm_sq_diff_le hR hh hl hx hy, mul_nonneg hR.le ht0]
  have hfactor : |x i - y i| * (shellSign b * x i + shellSign b * y i)
      = |x i ^ 2 - y i ^ 2| := by
    have hpos : 0 < R / D := div_pos hR hD0
    rw [← abs_of_nonneg (show 0 ≤ shellSign b * x i + shellSign b * y i by linarith),
      ← abs_mul]
    rw [show (x i - y i) * (shellSign b * x i + shellSign b * y i)
      = shellSign b * (x i ^ 2 - y i ^ 2) by ring, abs_mul, abs_shellSign, one_mul]
  have hcentral : |x i - y i| ≤ 2*D^2*t := by
    have hmul := mul_le_mul_of_nonneg_left
      (show 2*(R/D) ≤ shellSign b * x i + shellSign b * y i by linarith)
      (abs_nonneg (x i - y i))
    rw [hfactor] at hmul
    have hscaled := mul_le_mul_of_nonneg_right (hmul.trans hmain) hD0.le
    have hcalc : |x i - y i| * (2 * (R / D)) * D = |x i - y i| * (2*R) := by
      field_simp
    rw [hcalc] at hscaled
    exact le_of_mul_le_mul_right (by nlinarith [hscaled]) (by positivity : 0 < 2*R)
  have hall (k : Fin (n+1)) : |(x-y) k| ≤ 2*D^2*t := by
    change |x k-y k| ≤ _
    by_cases hb : k = i
    · simpa [hb] using hcentral
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hb
      refine (hdiff j).trans ?_
      have hk : (1:ℝ) ≤ 2*D^2 := by linarith
      simpa using mul_le_mul_of_nonneg_right hk ht0
  have hB : 0 ≤ 2*D^2*t := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (spread_pos n).le ht0)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _k : Fin (n+1), (2*D^2*t)^2 := Finset.sum_le_sum fun k _ ↦ by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg hB]
      exact hall k
    _ = D * (2*D^2*t)^2 := by simp [D, nsmul_eq_mul]
    _ ≤ D^2 * (2*D^2*t)^2 := by
      gcongr
      nlinarith
    _ = (spread n * t)^2 := by unfold spread D; ring

private def radialDirection {n : ℕ} (y : E (n+1)) : E (n+1) :=
  ‖y‖⁻¹ • y

private def radialAxes {n : ℕ} (y : E (n+1)) : E (n+1) ≃ₗᵢ[ℝ] E (n+1) :=
  (ℝ ∙ (EuclideanSpace.single 0 1 - radialDirection y))ᗮ.reflection

private theorem radialAxes_first {n : ℕ} {y : E (n+1)} (hy : 0 < ‖y‖) :
    radialAxes y (EuclideanSpace.single 0 1) = radialDirection y := by
  apply Submodule.reflection_sub
  simp [radialDirection, PiLp.norm_single, norm_smul, hy.ne']

private def radialBound (n : ℕ) : ℝ := 3 + spread n ^ 2

private theorem radialBound_pos (n : ℕ) : 0 < radialBound n := by
  unfold radialBound
  positivity

private def tangentBox {n : ℕ} (y : E (n+1)) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    Box (n+1) where
  center := y
  axes := radialAxes y
  side k := if k = 0 then 2 * radialBound n * h else 2 * spread n * t
  pos k := by
    split_ifs
    · exact mul_pos (by positivity [radialBound_pos n]) hh
    · exact mul_pos (by positivity [spread_pos n]) ht

private theorem mem_tangentBox {n : ℕ} {R h t : ℝ} (hR : 0 < R) (hh : 0 < h)
    (hl : h ≤ R) (ht : 0 < t) (hts : t^2 ≤ R*h) {x y : E (n+1)} (hx : x ∈ shell R h)
    (hy : y ∈ shell R h) (hxy : ‖x-y‖ ≤ spread n * t) : x ∈ (tangentBox y hh ht).carrier := by
  intro k
  by_cases hk : k=0
  · subst k
    change |((radialAxes y).symm (x-y)) 0| ≤ 2 * radialBound n * h / 2
    have hy0 : 0 < ‖y‖ := hR.trans_le hy.1
    have hrel : ((radialAxes y).symm (x-y)) 0 =
        ‖y‖⁻¹ * ⟪x-y, y⟫_ℝ := by
      have h := (radialAxes y).inner_map_map ((radialAxes y).symm (x-y)) (EuclideanSpace.single 0 1)
      change ⟪radialAxes y ((radialAxes y).symm (x-y)), radialAxes y (EuclideanSpace.single 0 1)⟫_ℝ =
        ⟪(radialAxes y).symm (x-y), EuclideanSpace.single 0 1⟫_ℝ at h
      rw [LinearIsometryEquiv.apply_symm_apply, radialAxes_first hy0, radialDirection,
        real_inner_smul_right, EuclideanSpace.inner_single_right] at h
      simpa using h.symm
    rw [hrel, abs_mul, abs_of_nonneg (inv_nonneg.mpr hy0.le)]
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ hy0).mpr
    have hpolar : 2 * ⟪x-y, y⟫_ℝ = ‖x‖^2 - ‖y‖^2 - ‖x-y‖^2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real]
      ring
    have hbound : |2 * ⟪x-y, y⟫_ℝ| ≤ 3*R*h + spread n ^ 2 * (R*h) := by
      rw [hpolar, sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (sq_nonneg ‖x-y‖)]
      have hn := (sq_le_sq₀ (norm_nonneg _) (by positivity [spread_pos n])).2 hxy
      rw [mul_pow] at hn
      exact add_le_add (shell_norm_sq_diff_le hR hh.le hl hx hy)
        (hn.trans (mul_le_mul_of_nonneg_left hts (sq_nonneg (spread n))))
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at hbound
    have hh0 : 0 ≤ radialBound n * h := by positivity [radialBound_pos n]
    have hp := mul_le_mul_of_nonneg_left (show R ≤ ‖y‖ from hy.1) hh0
    unfold radialBound at hp ⊢
    nlinarith
  · change |((radialAxes y).symm (x-y)) k| ≤ (if k = 0 then _ else _) / 2
    rw [ite_eq_right hk]
    have h := Box.abs_coord_le_norm ((radialAxes y).symm (x-y)) k
    rw [LinearIsometryEquiv.norm_map] at h
    exact h.trans (by linarith)

private theorem tangentBox_vol {n : ℕ} (y : E (n+1)) {h t : ℝ}
    (hh : 0 < h) (ht : 0 < t) :
    (tangentBox y hh ht).vol = (2*radialBound n*h) * (2*spread n*t)^n := by
  unfold Box.vol tangentBox
  rw [Fin.prod_univ_succ]
  simp

private theorem tangentBox_width_ge {n : ℕ} (y : E (n+1)) {h t : ℝ}
    (hh : 0 < h) (ht : 0 < t) (hl : h ≤ t) : h ≤ (tangentBox y hh ht).width := by
  apply Box.le_width
  intro k
  change h ≤ if k=0 then 2*radialBound n*h else 2*spread n*t
  split_ifs
  · have hp : 1 ≤ 2*radialBound n := by unfold radialBound; nlinarith [sq_nonneg (spread n)]
    simpa using mul_le_mul_of_nonneg_right hp hh.le
  · have hp : 1 ≤ 2*spread n := by
      have hD : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
      have hpow : 1 ≤ ((n+1 : ℕ) : ℝ)^3 := by
        simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hD 3
      unfold spread
      linarith
    exact hl.trans (by simpa using mul_le_mul_of_nonneg_right hp ht.le)

private theorem natFloor_coord_bound {R h t : ℝ} (_hR : 0 < R) (hl : h ≤ R)
    (ht : 0 < t) {n : ℕ} {x : E (n+1)} (hx : x ∈ shell R h) (k : Fin (n+1)) :
    0 ≤ (x k + 2*R) / t ∧ ⌊(x k + 2*R) / t⌋₊ < ⌈4*R/t⌉₊ + 1 := by
  have ha := (Box.abs_coord_le_norm x k).trans (show ‖x‖ ≤ 2*R by linarith [hx.2])
  have hx0 : 0 ≤ x k + 2*R := by linarith [(abs_le.mp ha).1]
  have hf := div_nonneg hx0 ht.le
  refine ⟨hf, (Nat.floor_lt hf).mpr ?_⟩
  have htop : (x k + 2*R) / t ≤ 4*R/t :=
    div_le_div_of_nonneg_right (by linarith [(abs_le.mp ha).2]) ht.le
  push_cast
  linarith [htop.trans (Nat.le_ceil (4*R/t))]

private theorem coord_sub_le_of_same_floor {x y t R : ℝ} (ht : 0 < t)
    (hx : 0 ≤ (x + 2*R)/t) (hy : 0 ≤ (y + 2*R)/t)
    (hf : ⌊(x + 2*R)/t⌋₊ = ⌊(y + 2*R)/t⌋₊) : |x-y| ≤ t := by
  have h1 := Nat.floor_le hx
  have h2 := Nat.floor_le hy
  have h3 := Nat.lt_floor_add_one ((x + 2*R)/t)
  have h4 := Nat.lt_floor_add_one ((y + 2*R)/t)
  rw [hf] at h1 h3
  have ha : (x + 2*R)/t ≤ (y + 2*R)/t + 1 := by linarith
  have hb : (y + 2*R)/t ≤ (x + 2*R)/t + 1 := by linarith
  have ha' := mul_le_mul_of_nonneg_right ha ht.le
  have hb' := mul_le_mul_of_nonneg_right hb ht.le
  rw [add_mul, div_mul_cancel₀ _ ht.ne', div_mul_cancel₀ _ ht.ne', one_mul] at ha' hb'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Cover the shell with at most \(K(R/t)^n\) tangent boxes of equal volume
\(Vh t^n\) when \(t^2 \le Rh\) and \(h \le t \le R\). -/
theorem exists_shell_box_cover (n : ℕ) :
    ∃ K V : ℝ, 0 < K ∧ 0 < V ∧ ∀ {R h t : ℝ}, 0 < R → 0 < h → h ≤ t → t ≤ R →
      t^2 ≤ R*h → ∃ S : Finset (Box (n+1)),
      shell R h ⊆ ⋃ B ∈ S, B.carrier ∧
      (S.card : ℝ) ≤ K * (R/t)^n ∧ ∀ B ∈ S, B.vol = V*h*t^n ∧ h ≤ B.width := by
  classical
  let D : ℝ := (n+1 : ℕ)
  refine ⟨2*D*6^n, 2*radialBound n*(2*spread n)^n, by positivity,
    by positivity [radialBound_pos n, spread_pos n], ?_⟩
  intro R h t hR hh ht1 ht2 hs
  have hl := ht1.trans ht2
  have ht := hh.trans_le ht1
  let N := ⌈4*R/t⌉₊ + 1
  let J := (Fin (n+1) × Bool) × (Fin n → Fin N)
  let label (i : Fin (n+1)) (x : E (n+1)) (hx : x ∈ shell R h) (k : Fin n) : Fin N :=
    ⟨⌊(x (i.succAbove k) + 2*R)/t⌋₊, (natFloor_coord_bound hR hl ht hx (i.succAbove k)).2⟩
  let Has (j : J) (x : E (n+1)) := ∃ hx : x ∈ shell R h,
    R/D ≤ shellSign j.1.2 * x j.1.1 ∧ label j.1.1 x hx = j.2
  let occupied := Finset.univ.filter (fun j : J ↦ ∃ x, Has j x)
  have heach (j : ↥occupied) : ∃ x, Has j.val x :=
    (Finset.mem_filter.mp j.property).2
  let y (j : ↥occupied) : E (n+1) := (heach j).choose
  have hy (j : ↥occupied) : Has j.val (y j) := (heach j).choose_spec
  let B (j : ↥occupied) := tangentBox (y j) hh ht
  let S := occupied.attach.image B
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := exists_large_shell_coord (Nat.succ_pos n) hR hx.1
    obtain ⟨b,hb⟩ : ∃ b : Bool, R/D ≤ shellSign b * x i := by
      by_cases hsign : 0 ≤ x i
      · rw [abs_of_nonneg hsign] at hi
        exact ⟨true, by simpa only [shellSign, Bool.true_eq, ite_true, one_mul] using hi⟩
      · exact ⟨false, by simpa [D, shellSign, abs_of_neg (lt_of_not_ge hsign)] using hi⟩
    let k : J := ((i,b), label i x hx)
    have hk : k ∈ occupied := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hb, rfl⟩
    let j : ↥occupied := ⟨k,hk⟩
    have hm : B j ∈ S := Finset.mem_image.mpr ⟨j, Finset.mem_attach _ _, rfl⟩
    refine mem_iUnion.mpr ⟨B j, mem_iUnion.mpr ⟨hm, ?_⟩⟩
    obtain ⟨hy', hsign, hcode⟩ := hy j
    apply mem_tangentBox hR hh hl ht hs hx hy'
    refine chart_dist_le hR hh.le hl ht1 i b hx hy' hb hsign fun l ↦ ?_
    have he : (label i (y j) hy' l : ℕ) = (label i x hx l : ℕ) :=
      congrArg (fun f : Fin n → Fin N ↦ (f l : ℕ)) hcode
    exact coord_sub_le_of_same_floor ht (natFloor_coord_bound hR hl ht hx (i.succAbove l)).1
      (natFloor_coord_bound hR hl ht hy' (i.succAbove l)).1 he.symm
  · have hcount : S.card ≤ Fintype.card J := by
      apply (Finset.card_image_le (s := occupied.attach) (f := B)).trans
      rw [Finset.card_attach, ← Finset.card_univ]
      exact Finset.card_filter_le _ _
    have hN : (N : ℝ) ≤ 6*(R/t) := by
      have hrt : 1 ≤ R/t := (le_div_iff₀ ht).mpr (by simpa using ht2)
      have hc := Nat.ceil_lt_add_one (show 0 ≤ 4*R/t by positivity)
      dsimp [N]
      push_cast
      rw [show 4 * R / t = 4 * (R/t) by ring] at hc ⊢
      linarith
    have hcard : (Fintype.card J : ℝ) = 2*D*(N : ℝ)^n := by
      simp [J, D]
      ring
    calc
      _ ≤ (Fintype.card J : ℝ) := by exact_mod_cast hcount
      _ = 2*D*(N:ℝ)^n := hcard
      _ ≤ 2*D*(6*(R/t))^n := by gcongr
      _ = _ := by rw [mul_pow]; ring
  · intro C hC
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hC
    refine ⟨?_, tangentBox_width_ge _ hh ht ht1⟩
    rw [tangentBox_vol, mul_pow]
    ring

end DenseForests
