/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.NS.Dirichlet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-! TeX 57–80, 95–99. A graph formulation of the strong space and of the
zero Dirichlet subspace. All spatial derivatives are constrained by testing.
The H¹-continuous representative is included explicitly. The trace embedding
from the unreduced graph norm is a separate analytic obligation. -/
namespace NoSlip.NS
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
variable {d : ℕ}

abbrev CylinderField (d : ℕ) := ℝ × Space d → Space d
abbrev Hessian (D : Set (Space d)) := Fin d → Grad D
abbrev Scalar (D : Set (Space d)) := Lp ℝ 2 (volume.restrict D)

structure Path (D : Set (Space d)) where
  v : ℝ → Field D
  dt : ℝ → Field D
  dx : ℝ → Grad D
  dxx : ℝ → Hessian D

variable {D : Set (Space d)} {a b : ℝ}

def FreeSol (v : Field D) : Prop :=
  ∀ φ, ScalarTest φ → tsupport φ ⊆ D →
    (∫ x in D, inner ℝ (grad φ x) (v x)) = 0

structure StrongOn (u : Path D) (a b : ℝ) : Prop where
  velocity : ContinuousOn u.v (Icc a b)
  gradient : ContinuousOn u.dx (Icc a b)
  derivative : MemLp u.dt 2 (volume.restrict (Icc a b))
  second : MemLp u.dxx 2 (volume.restrict (Icc a b))
  primitive : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
    u.v t - u.v s = ∫ τ in s..t, u.dt τ
  firstGraph : ∀ t ∈ Icc a b, Sobolev (u.v t) (u.dx t)
  secondGraph : ∀ᵐ t ∂volume.restrict (Icc a b),
    ∀ i, Sobolev (u.dx t i) (u.dxx t i)

structure NoSlipOn (u : Path D) (a b : ℝ) : Prop extends StrongOn u a b where
  solenoidal : ∀ t ∈ Icc a b, u.v t ∈ sol D
  wall : ∀ t ∈ Icc a b, Dirichlet (u.v t) (u.dx t)

def SmoothOnPath (u : Path D) (a b : ℝ) : Prop :=
  ∃ f : CylinderField d, ContDiffOn ℝ ∞ f (Ioc a b ×ˢ closure D) ∧
    ∀ t ∈ Ioc a b, (fun x => u.v t x) =ᵐ[volume.restrict D] fun x => f (t,x)

theorem NoSlipOn.traceV {u : Path D} (h : NoSlipOn u a b) {t : ℝ}
    (ht : t ∈ Icc a b) :
    V D ⟨u.v t, h.solenoidal t ht⟩ (diss (u.dx t)) :=
  ⟨u.dx t, h.wall t ht, rfl⟩

theorem StrongOn.h2_ae {u : Path D} (h : StrongOn u a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), Sobolev (u.v t) (u.dx t) ∧
      ∀ i, Sobolev (u.dx t i) (u.dxx t i) := by
  filter_upwards [ae_restrict_mem (measurableSet_Icc (a := a) (b := b)), h.secondGraph] with t ht hh
  exact ⟨h.firstGraph t ht, hh⟩

def rest (D : Set (Space d)) : Path D := ⟨0, 0, 0, 0⟩

theorem rest_noSlip (D : Set (Space d)) (a b : ℝ) : NoSlipOn (rest D) a b where
  velocity := continuousOn_const
  gradient := continuousOn_const
  derivative := MemLp.zero
  second := MemLp.zero
  primitive := by intro s _ t _; simp [rest]
  firstGraph := fun _ _ => (dirichlet_zero D).sobolev
  secondGraph := Eventually.of_forall (fun _ _ => (dirichlet_zero D).sobolev)
  solenoidal := fun _ _ => (sol D).zero_mem
  wall := fun _ _ => dirichlet_zero D

theorem rest_smooth (D : Set (Space d)) (a b : ℝ) : SmoothOnPath (rest D) a b :=
  ⟨0, contDiffOn_const, fun _ _ => Lp.coeFn_zero (Space d) 2 (volume.restrict D)⟩

end
end NoSlip.NS
