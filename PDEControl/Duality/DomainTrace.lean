module
public import PDEControl.Domain.NS.GraphUnique
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open NoSlip.NS MeasureTheory Set
open scoped RealInnerProductSpace ContDiff NNReal
variable {d : ℕ} {D : Set (Space d)} {u : NoSlip.NS.Field D} {q : Grad D}

/-- Green boundary pairing for one coordinate derivative against a smooth scalar test. -/
def greenTrace {φ : Space d → ℝ} (h : ScalarTest φ) (i : Fin d) (w : Space d)
    (u : NoSlip.NS.Field D) (q : Grad D) :=
  ⟪probe (h.partialWeight i) w D,u⟫ +
    ⟪probe (show Weight φ from ⟨h.1.continuous,h.2⟩) w D,q i⟫

/-- The weak boundary pairing is bounded by the two graph norms for fixed test data. -/
theorem green_trace_bound {φ : Space d → ℝ} (h : ScalarTest φ) (i : Fin d) (w : Space d)
    (u : NoSlip.NS.Field D) (q : Grad D) :
    |greenTrace h i w u q| ≤ ‖probe (h.partialWeight i) w D‖ * ‖u‖ +
      ‖probe (show Weight φ from ⟨h.1.continuous,h.2⟩) w D‖ * ‖q i‖ :=
  (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))

/-- Interior tests give no boundary contribution for a free Sobolev field. -/
theorem green_trace_interior (hu : Sobolev u q) {φ : Space d → ℝ} (h : ScalarTest φ)
    (hs : tsupport φ ⊆ D) (i : Fin d) (w : Space d) : greenTrace h i w u q = 0 :=
  eq_neg_iff_add_eq_zero.mp (jacobian_iff_probe.mp hu φ h hs i w)

/-- Vanishing of every ambient boundary pairing characterizes the zero extension graph. -/
theorem green_trace_kernel :
    Dirichlet u q ↔ ∀ φ, ∀ h : ScalarTest φ, ∀ i w, greenTrace h i w u q = 0 := by
  rw [Dirichlet,jacobian_iff_probe]
  exact ⟨fun e φ h i w => eq_neg_iff_add_eq_zero.mp (e φ h trivial i w),
    fun e φ h _ i w => eq_neg_iff_add_eq_zero.mpr (e φ h i w)⟩

/-- Sobolev inequality for smooth fields supported in a bounded region in Euclidean space. -/
theorem domain_sobolev {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : Space d → F} (hf : ContDiff ℝ 1 f)
    (hs : Function.support f ⊆ D) {p r : ℝ≥0} (hp : 1 ≤ p) (hd : p < d)
    (hr : (p : ℝ)⁻¹ - (d : ℝ)⁻¹ ≤ (r : ℝ)⁻¹) (hb : Bornology.IsBounded D) :
    eLpNorm f r volume ≤ eLpNormLESNormFDerivOfLeConst F volume D p r *
      eLpNorm (fderiv ℝ f) p volume := by
  apply eLpNorm_le_eLpNorm_fderiv_of_le volume hf hs hp _ _ hb
  · simpa [Space] using hd
  · simpa [Space] using hr

end PDEControl.Duality
