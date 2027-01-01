/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-! Spatial objects for the no-slip problem. The zero normal condition is encoded
by the distributional divergence of the zero extension. Ambient compact tests
are allowed to touch the boundary. -/
namespace NoSlip.NS
noncomputable section
open Set MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
abbrev Field (D : Set (Space d)) := Lp (Space d) 2 (volume.restrict D)
abbrev Grad (D : Set (Space d)) := Fin d → Field D

def axis (i : Fin d) : Space d := EuclideanSpace.single i 1

def grad (φ : Space d → ℝ) (x : Space d) : Space d :=
  WithLp.toLp 2 (fun i : Fin d => fderiv ℝ φ x (axis i))

def divergence (v : Space d → Space d) (x : Space d) : ℝ :=
  ∑ i : Fin d, (fderiv ℝ v x (axis i)) i

def ScalarTest (φ : Space d → ℝ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

structure Test (D : Set (Space d)) where
  field : Space d → Space d
  smooth : ContDiff ℝ ∞ field
  compact : HasCompactSupport field
  inside : tsupport field ⊆ D
  solenoidal : ∀ x ∈ D, divergence field x = 0

/-- A bounded connected domain whose boundary has local smooth defining functions. -/
structure Regular (D : Set (Space d)) : Prop where
  isOpen : IsOpen D
  bounded : Bornology.IsBounded D
  connected : IsConnected D
  boundary : ∀ x ∈ frontier D, ∃ (r : ℝ) (ρ : Space d → ℝ), 0 < r ∧
    ContDiffOn ℝ ∞ ρ (Metric.ball x r) ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
    ∀ y ∈ Metric.ball x r, (y ∈ D ↔ ρ y < 0)

def gradTests (D : Set (Space d)) : Set (Field D) :=
  {g | ∃ φ : Space d → ℝ, ScalarTest φ ∧
    (fun x => g x) =ᵐ[volume.restrict D] grad φ}

def potential (D : Set (Space d)) : Submodule ℝ (Field D) := Submodule.span ℝ (gradTests D)

/-- Weak divergence free and zero normal trace simultaneously. -/
def sol (D : Set (Space d)) : Submodule ℝ (Field D) := (potential D)ᗮ

abbrev State (D : Set (Space d)) := ↥(sol D)

variable {D : Set (Space d)}

theorem sol_closed (D : Set (Space d)) : IsClosed (sol D : Set (Field D)) :=
  (potential D).isClosed_orthogonal

instance stateComplete (D : Set (Space d)) : CompleteSpace (State D) :=
  (sol_closed D).completeSpace_coe

def leray (D : Set (Space d)) : Field D →L[ℝ] State D := (sol D).orthogonalProjectionOnto

@[simp] theorem leray_val (u : State D) : leray D u.val = u :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u

theorem leray_onto (D : Set (Space d)) : Function.Surjective (leray D) :=
  fun u => ⟨u.val, leray_val u⟩

theorem leray_inner (g : Field D) (u : State D) : ⟪leray D g,u⟫ = ⟪g,u.val⟫ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right u g

theorem leray_grad {g : Field D} (hg : g ∈ gradTests D) : leray D g = 0 := by
  apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
  exact (potential D).le_orthogonal_orthogonal (Submodule.subset_span hg)

theorem leray_quotient (g h : Field D) : leray D g = leray D h ↔
    g - h ∈ (potential D).topologicalClosure := by
  rw [← sub_eq_zero, ← map_sub, ← Submodule.orthogonal_orthogonal_eq_closure]
  exact Submodule.orthogonalProjectionOnto_eq_zero_iff

theorem zero_extended_divergence (u : State D) {φ : Space d → ℝ}
    (hφ : ScalarTest φ) (hint : MemLp (grad φ) 2 (volume.restrict D)) :
    ∫ x in D, ⟪grad φ x, u.val x⟫ = 0 := by
  let g : Field D := hint.toLp _
  have hg : g ∈ gradTests D := ⟨φ,hφ,hint.coeFn_toLp⟩
  have he : ⟪g,u.val⟫ = 0 := by rw [← leray_inner, leray_grad hg, inner_zero_left]
  rw [L2.inner_def] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [hint.coeFn_toLp] with x hx
  change ⟪grad φ x, u.val x⟫ = ⟪(hint.toLp _) x, u.val x⟫
  rw [hx]

end
end NoSlip.NS
