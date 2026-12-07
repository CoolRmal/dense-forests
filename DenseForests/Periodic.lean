module

public import DenseForests.Thinning
public import DenseForests.BoxPeriodic
public import DenseForests.Profiles
public import DenseForests.Digits
public import DenseForests.Scale

/-! Periodic configurations and displacements indexed by the residue of the
original lattice point. -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators

namespace DenseForests

open Thinning

variable {d : ℕ}

def lattice (z : Site d) : Fin d → ℝ := fun i ↦ (z i : ℝ)

theorem lattice_add (z w : Site d) : lattice (z+w) = lattice z + lattice w := by
  ext i
  simp [lattice]

def residueShift (P : ℕ) (v : Site d) : Site d := fun i ↦ (P : ℤ) * v i

@[simp] theorem residue_add_shift (P : ℕ) (z v : Site d) :
    residue P (z + residueShift P v) = residue P z := by
  ext i
  simp [residue, residueShift]

def CellPeriodic (P : ℕ) (S : Set (Site d)) : Prop :=
  ∀ z v, (z + residueShift P v) ∈ S ↔ z ∈ S

def CenterPeriodic (P : ℕ) (c : Site d → Fin d → ℝ) : Prop :=
  ∀ z v, c (z + residueShift P v) = c z + lattice (residueShift P v)

theorem cellPeriodic_mul {P : ℕ} {S : Set (Site d)} (h : CellPeriodic P S) (k : ℕ) :
    CellPeriodic (P*k) S := by
  intro z v
  suffices he : residueShift (P*k) v = residueShift P (fun i ↦ (k:ℤ)*v i) by
    rw [he]
    exact h z _
  ext i
  simp [residueShift, mul_assoc]

theorem centerPeriodic_mul {P : ℕ} {c : Site d → Fin d → ℝ}
    (h : CenterPeriodic P c) (k : ℕ) :
    CenterPeriodic (P*k) c := by
  intro z v
  convert h z (fun i ↦ (k:ℤ) * v i) using 2 <;>
    ext i <;> simp [residueShift, lattice, mul_assoc]

theorem cellPeriodic_retained {P : ℕ} (w : Residue d P → Bool) :
    CellPeriodic P {z | retained w z} := by
  intro z v
  exact retained_add_period w z v

theorem centerPeriodic_lattice (P : ℕ) : CenterPeriodic P (@lattice d) :=
  fun _ _ ↦ lattice_add _ _

def displace {P : ℕ} (c : Site d → Fin d → ℝ) (s : ℝ) (w : Residue d P → Fin d → Fin 3)
    (z : Site d) : Fin d → ℝ := fun i ↦ c z i + s * digit (w (residue P z) i)

theorem displace_dist {P : ℕ} {c : Site d → Fin d → ℝ} {s : ℝ}
    (hs : 0 < s) (w : Residue d P → Fin d → Fin 3) (z : Site d) :
    dist (c z) (displace c s w z) ≤ s := by
  exact dist_digit_shift_le hs.le (c z) (w (residue P z))

theorem displace_periodic {P : ℕ} {c : Site d → Fin d → ℝ}
    (hc : CenterPeriodic P c) (s : ℝ) (w : Residue d P → Fin d → Fin 3) :
    CenterPeriodic P (displace c s w) := by
  intro z v
  unfold displace
  rw [hc, residue_add_shift]
  ext i
  simp only [Pi.add_apply]
  ring

theorem residue_inj_of_close {P : ℕ} (hP : 0 < P) {z w : Site d}
    (hc : ∀ i, |(z i : ℝ) - (w i : ℝ)| < P)
    (h : residue P z = residue P w) : z = w := by
  refine residue_inj_of_dist_lt ((dist_pi_lt_iff (Nat.cast_pos.mpr hP)).mpr (fun i ↦ ?_)) h
  simpa only [Real.dist_eq] using hc i

def candidates (U : Set (E d)) : Set (Site d) :=
  {z | ∃ x ∈ U, ∀ i, |x i - z i| ≤ 1}

theorem finite_candidates {U : Set (E d)} (hU : Bornology.IsBounded U) :
    (candidates U).Finite := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E d)).mp hU
  refine (Set.Finite.pi' fun _ : Fin d ↦
    (Set.finite_Icc (⌊-(R+1)⌋ : ℤ) (⌈R+1⌉ : ℤ))).subset ?_
  rintro z ⟨x,hx,hz⟩ i
  have hxcoord := (Box.abs_coord_le_norm x i).trans
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx)
  have hz' : |(z i : ℝ)| ≤ R+1 := by
    have hle := abs_sub_abs_le_abs_sub (z i : ℝ) (x i)
    rw [abs_sub_comm (z i : ℝ)] at hle
    linarith [hz i]
  constructor
  · have h := (Int.floor_le (-(R+1))).trans (abs_le.mp hz').1
    exact_mod_cast h
  · have h := (abs_le.mp hz').2.trans (Int.le_ceil _)
    exact_mod_cast h

theorem residues_inj_on_candidates {U : Set (E d)} {P : ℕ}
    (hU : ∀ x ∈ U, ∀ y ∈ U, dist x y + 2 < P) :
    Set.InjOn (residue P) (candidates U) := by
  rintro z ⟨x,hx,hz⟩ w ⟨y,hy,hw⟩ h
  have hP : 0 < P := by
    have hh := hU x hx x hx
    simp only [dist_self, zero_add] at hh
    exact_mod_cast (show (0:ℝ) < P from by linarith)
  refine residue_inj_of_close hP (fun i ↦ ?_) h
  have hxy : |x i - y i| ≤ dist x y := by
    simpa only [dist_eq_norm, PiLp.sub_apply] using Box.abs_coord_le_norm (x - y) i
  have he : (z i : ℝ) - w i = ((z i : ℝ) - x i) + (x i - y i) + (y i - w i) := by ring
  rw [he]
  have hbound := (abs_add_le (((z i : ℝ) - x i) + (x i - y i)) (y i - w i)).trans
    (add_le_add (abs_add_le ((z i : ℝ) - x i) (x i - y i)) le_rfl)
  have hxi := hz i
  rw [abs_sub_comm] at hxi
  linarith [hU x hx y hy, hw i]

end DenseForests
