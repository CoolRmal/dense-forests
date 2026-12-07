module

public import DenseForests.ShellBudget
public import DenseForests.CoarseScale
public import DenseForests.SpiralDyadic
public import DenseForests.ShellIntegral

/-! Shells to be checked at the finite refinement stages. -/

@[expose] public section

open Finset Filter Set Real MeasureTheory
open scoped Classical Topology BigOperators
noncomputable section

namespace DenseForests

def shellWidth (d j : ℕ) : ℝ := (j:ℝ) / ((2:ℝ)^j)^(d-1)

def shellRefVolume (d j : ℕ) : ℝ := ((2:ℝ)^j)^(d-1) * shellWidth d j

theorem shellWidth_pos {d j : ℕ} (hj : 0 < j) : 0 < shellWidth d j := by
  unfold shellWidth
  positivity

@[simp] theorem shellRefVolume_eq (d j : ℕ) : shellRefVolume d j = j := by
  unfold shellRefVolume shellWidth
  field_simp

structure ShellSchedule (d : ℕ) where
  start : ℕ
  stop : ℕ → ℕ
  start_ge : 4 ≤ start
  coarse : ∀ j, start ≤ j → shellWidth d j ≤ stepSize (j/4)
  final : ∀ j, start ≤ j → (8*(d:ℝ))*stepSize (stop j) ≤ shellWidth d j
  fine : ∀ j, start ≤ j → shellWidth d j ≤ (16*(d:ℝ))*stepSize (stop j)
  active : ∀ j, start ≤ j → j/4 < stop j

private theorem stepSize_anti : Antitone stepSize := by
  intro m n h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [stepSize_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (stepSize_le_one k) (stepSize_pos m).le

theorem shellSchedule_nonempty {d : ℕ} (hd : 2 ≤ d) : Nonempty (ShellSchedule d) := by
  have hdR : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hL : (1:ℝ) ≤ 8*(d:ℝ) := by linarith
  obtain ⟨_,_,hN⟩ := exists_cutoff hL (show (1:ℝ) ≤ 1 from le_rfl)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (eventually_thin_width_le_stage hd)
  let I := max 4 J
  have hI (j : ℕ) (hj : I ≤ j) : 0 < j := by
    change max 4 J ≤ j at hj
    omega
  have coarse (j : ℕ) (hj : I ≤ j) : shellWidth d j ≤ stepSize (j/4) :=
    hJ _ ((le_max_right _ _).trans hj)
  have hstop (j : ℕ) : ∃ N : ℕ, ∀ hj : I ≤ j, j/4 < N ∧
      (8*(d:ℝ))*stepSize N ≤ shellWidth d j ∧
      shellWidth d j ≤ (16*(d:ℝ))*stepSize N := by
    by_cases hj : I ≤ j
    · obtain ⟨N,hN1,hN2,_⟩ := hN (shellWidth d j) (shellWidth_pos (hI j hj))
      have hc := coarse j hj
      have hgt : j/4 < N := by
        by_contra! hle
        have h := stepSize_anti hle
        have hh := stepSize_pos N
        exact (lt_of_lt_of_le (lt_mul_of_one_lt_left hh (by linarith)) (hN1.trans (hc.trans h))).false
      refine ⟨N,fun _ ↦ ⟨hgt,hN1,?_⟩⟩
      have h := hN2 (by omega)
      linarith only [h]
    · exact ⟨0,fun h ↦ (hj h).elim⟩
  choose N hN using hstop
  exact ⟨⟨I,N,le_max_left _ _,coarse,fun j hj ↦ (hN j hj).2.1,
    fun j hj ↦ (hN j hj).2.2,fun j hj ↦ (hN j hj).1⟩⟩

namespace ShellSchedule

variable {d : ℕ} (S : ShellSchedule d) (P : DyadicShellPartition d)

def generations (m : ℕ) : Finset ℕ :=
  (range (4*m+1)).filter fun j ↦ S.start ≤ j ∧ j/4 < m ∧ m ≤ S.stop j

abbrev Label (m : ℕ) := Σ j : S.generations m, Fin (P.n j.val)

theorem mem_generations {j m : ℕ} :
    j ∈ S.generations m ↔ j ≤ 4*m ∧ S.start ≤ j ∧ j/4 < m ∧ m ≤ S.stop j := by
  unfold generations
  rw [mem_filter, Finset.mem_range]
  omega

/-- Each admissible test appears at every stage in its active window. -/
def label {j m : ℕ} (hj : S.start ≤ j) (h0 : j/4 < m) (h1 : m ≤ S.stop j)
    (k : Fin (P.n j)) : S.Label P m :=
  ⟨⟨j, S.mem_generations.mpr ⟨by omega,hj,h0,h1⟩⟩, k⟩

/-- Widen each bin by one reference width on both radial sides. -/
def widened {j : ℕ} (k : Fin (P.n j)) : Set (E d) :=
  shell (P.inner j k - shellWidth d j) (P.b j + 2*shellWidth d j)

def region {m : ℕ} (t : S.Label P m) : Set (E d) := widened P t.2

theorem measurable_region {m : ℕ} (t : S.Label P m) : MeasurableSet (S.region P t) :=
  (isClosed_shell _ _).measurableSet

theorem bounded_region {m : ℕ} (t : S.Label P m) : Bornology.IsBounded (S.region P t) :=
  shell_bounded _ _

private theorem bounds {j : ℕ} (hj : S.start ≤ j) (k : Fin (P.n j)) :
    let R := (2:ℝ)^j
    let h := shellWidth d j
    let r := P.inner j k - h
    let w := P.b j + 2*h
    0 < h ∧ 0 < r ∧ 0 ≤ w ∧ w ≤ r ∧ w ≤ 4*h ∧ r+w ≤ 2*R+h ∧ h ≤ R/8 ∧ 2 ≤ R := by
  dsimp only
  have hj0 : 0 < j := by have h := S.start_ge; omega
  have h4 : 4 ≤ j := S.start_ge.trans hj
  let R := (2:ℝ)^j
  let h := shellWidth d j
  have hh : 0 < h := shellWidth_pos hj0
  have hh1 : h ≤ 1 := (S.coarse j hj).trans (stepSize_le_one _)
  have hR : 16 ≤ R := by
    have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h4
    norm_num at ht
    exact ht
  have hb₀ := P.b_pos hj0
  have hb₁ : P.b j ≤ 2*h := P.hi j hj0
  have hi := (P.bounds hj0 k).1
  have ho := (P.bounds hj0 k).2.2
  have hio := P.width k
  change R ≤ P.inner j k at hi
  change P.outer j k ≤ 2*R at ho
  change 0 < h ∧ 0 < P.inner j k-h ∧ 0 ≤ P.b j+2*h ∧
    P.b j+2*h ≤ P.inner j k-h ∧ P.b j+2*h ≤ 4*h ∧
    P.inner j k-h+(P.b j+2*h) ≤ 2*R+h ∧ h ≤ R/8 ∧ 2 ≤ R
  exact ⟨hh,by linarith,by positivity,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem region_diameter (a : ℕ) {m : ℕ} (t : S.Label P m) (hd : 2 ≤ d) :
    ∀ x ∈ S.region P t, ∀ y ∈ S.region P t, dist x y + 2 < (period d a m : ℝ) := by
  intro x hx y hy
  obtain ⟨hjm,hj,_,_⟩ := S.mem_generations.mp t.1.property
  have hb := S.bounds P hj t.2
  dsimp only at hb
  have hR : (6:ℝ)*2^(t.1.val) < (period d a m : ℝ) := by
    exact_mod_cast shell_period_lt (a:=a) hd hjm
  change _ ∧ ‖x‖ ≤ _ at hx
  change _ ∧ ‖y‖ ≤ _ at hy
  have h := dist_triangle x 0 y
  rw [dist_zero_right, dist_zero_left] at h
  have hb' := hb.2.2.2.2.2
  linarith only [h,hx.2,hy.2,hb'.1,hb'.2.1,hb'.2.2,hR]

def volume {m : ℕ} (t : S.Label P m) : ℝ := shellRefVolume d t.1.val

theorem volume_pos {m : ℕ} (t : S.Label P m) : 0 < S.volume P t := by
  unfold volume
  rw [shellRefVolume_eq, Nat.cast_pos]
  have h := (S.mem_generations.mp t.1.property).2.1
  have hg := S.start_ge
  omega

def cap (K : ℝ) (m j : ℕ) : ℝ := K / (((2:ℝ)^j)^(d-1)*max (shellWidth d j) (stepSize m))

def tolerance (K E : ℝ) (m j : ℕ) : ℝ :=
  √(E * (j:ℝ) * cap (d:=d) K m j)

theorem cap_pos {K : ℝ} (hK : 0 < K) (m j : ℕ) : 0 < cap (d:=d) K m j :=
  div_pos hK (mul_pos (by positivity) ((stepSize_pos m).trans_le (le_max_right _ _)))

theorem tolerance_eq {K E : ℝ} (hK : 0 ≤ K) (hE : 0 ≤ E) (m j : ℕ) :
    tolerance (d:=d) K E m j = √(E*K) * √(shellWidth d j / max (shellWidth d j) (stepSize m)) := by
  rw [tolerance, ← Real.sqrt_mul (mul_nonneg hE hK)]
  congr 1
  unfold cap shellWidth
  have h := (stepSize_pos m).trans_le (le_max_right (shellWidth d j) (stepSize m))
  unfold shellWidth at h
  field_simp

theorem exists_cap_constant {d : ℕ} (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (S : ShellSchedule d) (P : DyadicShellPartition d)
      {m : ℕ} (t : S.Label P m) (z : E d),
      (∫ x in S.region P t, tentAt (stepSize m) z x) / (S.volume P t) ≤
        cap (d:=d) K m t.1.val := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨K,hK,hbound⟩ := tent_shell_average_bound n (Q:=4) (by norm_num)
  refine ⟨K,hK,?_⟩
  intro S P m t z
  have hj := (S.mem_generations.mp t.1.property).2.1
  obtain ⟨hh,hr,hw,hwr,hw4,_,_,_⟩ := S.bounds P hj t.2
  unfold region widened volume shellRefVolume cap
  simp only [Nat.succ_sub_one]
  exact hbound (stepSize_pos _) hr hw hwr (by positivity) hh hw4 z

theorem exists_test_rate (d : ℕ) :
    ∃ E : ℝ, 0 < E ∧ ∀ (S : ShellSchedule d) (P : DyadicShellPartition d)
      (m : ℕ) {K : ℝ} (_hK : 0 < K),
      ∑ t : S.Label P m, 2 * Real.exp (-(tolerance (d:=d) K E m t.1.val)^2 /
        cap (d:=d) K m t.1.val) < 1/4 := by
  obtain ⟨E,hE,hbud⟩ := shell_net_budget d (C:=1) (U:=2) (by norm_num) (by norm_num)
  refine ⟨E,hE,?_⟩
  intro S P m K hK
  have hJ (j : ℕ) (hj : j ∈ S.generations m) : 0 < j := by
    have h := (S.mem_generations.mp hj).2.1
    have hg := S.start_ge
    omega
  have hc (j : ℕ) : -(tolerance (d:=d) K E m j)^2 / cap (d:=d) K m j = -E*j := by
    unfold tolerance
    rw [sq_sqrt (by positivity [cap_pos (d:=d) hK m j])]
    field_simp [(cap_pos (d:=d) hK m j).ne']
  simp only [hc, Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_subtype (S.generations m) (p := fun j ↦ j ∈ S.generations m)
    (fun _ ↦ Iff.rfl) (fun j : ℕ ↦ (P.n j:ℝ) * (2*Real.exp (-E*(j:ℝ))))]
  apply hbud (S.generations m) hJ P.n
  intro j hj
  rw [one_mul, mul_comm d j]
  exact_mod_cast P.card_le j (hJ j hj)

end ShellSchedule

end DenseForests
