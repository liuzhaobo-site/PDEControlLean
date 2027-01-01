module
public import PDEControl.Duality.TimeCutoff
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivative of a space-time test along the velocity field, with time in the last coordinate. -/
def materialDerivative (V : E × ℝ → E) (φ : E × ℝ → ℝ) (z : E × ℝ) : ℝ :=
  fderiv ℝ φ z (V z, 1)

/-- Product rule along the space-time velocity. -/
theorem material_product (V : E × ℝ → E) {q φ : E × ℝ → ℝ}
    (hq : ContDiff ℝ 1 q) (hp : ContDiff ℝ 1 φ) (z : E × ℝ) :
    materialDerivative V (q * φ) z =
      q z * materialDerivative V φ z + φ z * materialDerivative V q z := by
  unfold materialDerivative
  rw [fderiv_mul (hq.differentiable (by simp) z) (hp.differentiable (by simp) z)]
  rfl

/-- Spatial motion does not contribute to the derivative of a time weight. -/
theorem material_time (V : E × ℝ → E) {χ : ℝ → ℝ} (hc : ContDiff ℝ 1 χ) (z : E × ℝ) :
    materialDerivative V (χ ∘ Prod.snd) z = deriv χ z.2 := by
  have d := (hc.differentiable (by simp) z.2).hasDerivAt.comp_hasFDerivAt z
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  rw [materialDerivative, d.fderiv]
  change deriv χ z.2 * 1 = _
  exact mul_one _

variable [MeasurableSpace E] {μ : Measure (E × ℝ)} {D : Set (E × ℝ)}
  {V : E × ℝ → E} {u f : E × ℝ → ℝ}

/-- Conservative transport with source relative to a space-time measure. Each tested residual must be integrable. -/
def WeakTransport (μ : Measure (E × ℝ)) (D : Set (E × ℝ))
    (V : E × ℝ → E) (u f : E × ℝ → ℝ) : Prop :=
  ∀ φ : E × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D →
    Integrable (fun z => u z * materialDerivative V φ z + f z * φ z) μ ∧
      (∫ z, u z * materialDerivative V φ z + f z * φ z ∂μ) = 0

/-- Weak transport is local in the test region. -/
theorem transport_restrict (h : WeakTransport μ D V u f) {S : Set (E × ℝ)} (hs : S ⊆ D) :
    WeakTransport μ S V u f := fun φ a b c => h φ a b (c.trans hs)

/-- Multiplication by a C¹ weight adds the material derivative times the transported density. -/
theorem transport_weight (h : WeakTransport μ D V u f) {q : E × ℝ → ℝ}
    (hq : ContDiff ℝ 1 q) :
    WeakTransport μ D V (q * u) (fun z => q z * f z + u z * materialDerivative V q z) := by
  intro φ hp hk hs
  have test := h (q * φ) (hq.mul hp) hk.mul_left (tsupport_mul_subset_right.trans hs)
  have e : (fun z => (q * u) z * materialDerivative V φ z +
      (q z * f z + u z * materialDerivative V q z) * φ z) =
      (fun z => u z * materialDerivative V (q * φ) z + f z * (q * φ) z) := by
    funext z
    rw [material_product V hq hp]
    simp only [Pi.mul_apply]
    ring
  rw [e]
  exact test

/-- A time cutoff gives an explicit source term on the switching window. -/
theorem transport_cutoff (h : WeakTransport μ D V u f) (a b : ℝ) :
    WeakTransport μ D V ((timeCutoff a b ∘ Prod.snd) * u)
      (fun z => timeCutoff a b z.2 * f z + u z * deriv (timeCutoff a b) z.2) := by
  have hc : ContDiff ℝ 1 (timeCutoff a b) := (timeCutoff_smooth a b).of_le (by simp)
  simpa only [material_time V hc, Function.comp_apply] using
    transport_weight h (hc.comp (contDiff_snd (E := E)))

/-- Superposition of two weak solutions at the same velocity. -/
theorem transport_add {v k : E × ℝ → ℝ} (h : WeakTransport μ D V u f)
    (g : WeakTransport μ D V v k) : WeakTransport μ D V (u+v) (f+k) := by
  intro φ hp hk hs
  obtain ⟨hi,hz⟩ := h φ hp hk hs
  obtain ⟨gi,gz⟩ := g φ hp hk hs
  have e : (fun z => (u+v) z * materialDerivative V φ z + (f+k) z * φ z) =
      (fun z => u z * materialDerivative V φ z + f z * φ z) +
      (fun z => v z * materialDerivative V φ z + k z * φ z) := by
    funext z
    simp only [Pi.add_apply]
    ring
  rw [e]
  exact ⟨hi.add gi, (integral_add hi gi).trans (by rw [hz,gz,add_zero])⟩
end PDEControl.Duality
