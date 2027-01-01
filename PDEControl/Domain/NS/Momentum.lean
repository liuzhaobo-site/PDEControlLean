/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.NS.Trajectory

@[expose] public section

/-! The perturbation equation in Theorem 1. Neither a normal condition nor a
momentum equation is imposed on the background. The pressure gradient is
tested against interior scalar test functions and its potential is normalized. -/
namespace NoSlip.NS
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
variable {d : ℕ} {D : Set (Space d)}

def Background (D : Set (Space d)) (T : ℝ) (Y : CylinderField d) : Prop :=
  ContDiffOn ℝ ∞ Y (Icc 0 T ×ˢ closure D) ∧
    ∀ t ∈ Icc 0 T, ∀ x ∈ D, divergence (fun y => Y (t,y)) x = 0

def SmoothForce (a b : ℝ) (B : Set (Space d)) (g : CylinderField d) : Prop :=
  ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo a b ×ˢ B

def PressureGraph (p : Scalar D) (r : Field D) : Prop :=
  (∫ x in D, p x) = 0 ∧ ∀ φ, ScalarTest φ → tsupport φ ⊆ D → ∀ i : Fin d,
    (∫ x in D, fderiv ℝ φ x (axis i) * p x) =
      - ∫ x in D, φ x * (r x) i

def advect (X : Space d) (q : Grad D) (x : Space d) : Space d :=
  ∑ i : Fin d, X i • q i x

def laplace (q : Hessian D) (x : Space d) : Space d :=
  ∑ i : Fin d, q i i x

def momentum (ν : ℝ) (Y : CylinderField d) (u : Path D)
    (r : ℝ → Field D) (t : ℝ) (x : Space d) : Space d :=
  u.dt t x - ν • laplace (u.dxx t) x + advect (u.v t x) (u.dx t) x +
    advect (Y (t,x)) (u.dx t) x +
    fderiv ℝ (fun y => Y (t,y)) x (u.v t x) + r t x

def Equation (ν a b : ℝ) (Y g : CylinderField d) (u : Path D) : Prop :=
  ∃ (p : ℝ → Scalar D) (r : ℝ → Field D),
    MemLp r 2 (volume.restrict (Icc a b)) ∧
    (∀ᵐ t ∂volume.restrict (Icc a b), PressureGraph (p t) (r t) ∧
      ∀ᵐ x ∂volume.restrict D, momentum ν Y u r t x = g (t,x))

/-- Vanishing includes the entire closed final interval, with positive length. -/
def OffAtEnd (T : ℝ) (g : CylinderField d) (u : Path D) : Prop :=
  ∃ s ∈ Ioo (0 : ℝ) T, ∀ t ∈ Icc s T, u.v t = 0 ∧ ∀ x, g (t,x) = 0

def InteriorConclusion (D B : Set (Space d)) (ν T : ℝ)
    (Y : CylinderField d) (v₀ : Field D) : Prop :=
  ∃ (g : CylinderField d) (u : Path D),
    SmoothForce 0 T B g ∧ NoSlipOn u 0 T ∧ Equation ν 0 T Y g u ∧
    u.v 0 = v₀ ∧ OffAtEnd T g u ∧ SmoothOnPath u 0 T

/-- TeX 71–81. This definition names the verification goal. -/
def InteriorControl : Prop :=
  ∀ d : ℕ, d = 2 ∨ d = 3 → ∀ ν T : ℝ, 0 < ν → 0 < T →
    ∀ D : Set (Space d), Regular D → ∀ controlRegion : Set (Space d), IsOpen controlRegion → controlRegion.Nonempty → controlRegion ⊆ D →
    ∀ Y : CylinderField d, Background D T Y →
    ∀ v₀ : State D, (∃ e, V D v₀ e) →
    ∀ c : Space d, ∀ ρ : ℝ, 0 < ρ → closure (Metric.ball c ρ) ⊆ controlRegion →
      InteriorConclusion D (Metric.ball c ρ) ν T Y v₀.val

theorem zero_pressure (D : Set (Space d)) : PressureGraph (0 : Scalar D) 0 := by
  constructor
  · apply integral_eq_zero_of_ae
    exact Lp.coeFn_zero ℝ 2 (volume.restrict D)
  · intro φ _ _ i
    have hl : (∫ x in D, fderiv ℝ φ x (axis i) * (0 : Scalar D) x) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict D)] with x hx
      rw [hx, Pi.zero_apply, mul_zero]
    have hr : (∫ x in D, φ x * ((0 : Field D) x) i) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero (Space d) 2 (volume.restrict D)] with x hx
      rw [hx, Pi.zero_apply]; simp
    rw [hl,hr,neg_zero]

theorem equation_rest (D : Set (Space d)) (ν a b : ℝ) (Y : CylinderField d) :
    Equation ν a b Y 0 (rest D) := by
  refine ⟨0,0,MemLp.zero,Eventually.of_forall (fun t => ⟨zero_pressure D, ?_⟩)⟩
  filter_upwards [Lp.coeFn_zero (Space d) 2 (volume.restrict D)] with x hx
  simp only [momentum, laplace, advect, rest, Pi.zero_apply, hx]
  simp

theorem zero_force (a b : ℝ) (B : Set (Space d)) : SmoothForce a b B 0 := by
  refine ⟨contDiff_const, ?_, ?_⟩
  · simp [HasCompactSupport]
  · simp

theorem interior_zero_data (D B : Set (Space d)) (ν T : ℝ)
    (hT : 0 < T) (Y : CylinderField d) : InteriorConclusion D B ν T Y 0 := by
  refine ⟨0, rest D, zero_force _ _ _, rest_noSlip _ _ _, equation_rest _ _ _ _ _, rfl,
    ⟨T/2, ⟨half_pos hT, half_lt_self hT⟩, ?_⟩, rest_smooth _ _ _⟩
  exact fun _ _ => ⟨rfl, fun _ => rfl⟩

end
end NoSlip.NS
