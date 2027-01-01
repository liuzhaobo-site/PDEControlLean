/- Modified by PDEControlLean. Includes adapted material. See NOTICE.md for attribution and changes. -/
module
public import PDEControl.Duality.Terminal
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open scoped RealInnerProductSpace
variable {X U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (K : U →L[ℝ] X)

/-- Controllability Gramian on the target space. -/
def humGramian : X →L[ℝ] X := K.comp K.adjoint

/-- The Gramian bilinear form pairs two adjoint observations. -/
theorem hum_pair (x y : X) : ⟪humGramian K x,y⟫ = ⟪K.adjoint x,K.adjoint y⟫ :=
  terminal_duality K _ _

/-- Exact observability makes the unregularized Gramian invertible by coercivity. -/
theorem hum_invertible {C : ℝ} (hc : 0 < C)
    (h : ∀ x, ‖x‖ ≤ C * ‖K.adjoint x‖) : (humGramian K).IsInvertible := by
  let B := (innerSL ℝ).comp (humGramian K)
  have hb : IsCoercive B := by
    refine ⟨(C^2)⁻¹,by positivity,?_⟩
    intro x
    change _ ≤ ⟪humGramian K x,x⟫
    rw [hum_pair,real_inner_self_eq_norm_sq,mul_assoc,← sq,inv_mul_le_iff₀ (by positivity)]
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg x) (h x) 2
  refine ⟨hb.continuousLinearEquivOfBilin,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  exact (hb.unique_continuousLinearEquivOfBilin (v := x) (f := humGramian K x) (fun _ => rfl)).symm

/-- HUM control operator. Use the inverse formula under the observability hypothesis. -/
def humControl : X →L[ℝ] U := K.adjoint.comp (humGramian K).inverse

/-- The HUM control reaches each prescribed target. -/
theorem hum_reaches {C : ℝ} (hc : 0 < C) (h : ∀ x, ‖x‖ ≤ C * ‖K.adjoint x‖) (z : X) :
    K (humControl K z) = z :=
  ((hum_invertible K hc h).inverse_apply_eq.mp
    (show (humGramian K).inverse z = (humGramian K).inverse z from rfl)).symm

/-- The difference from any other feasible control accounts for the exact excess cost. -/
theorem hum_excess {C : ℝ} (hc : 0 < C) (h : ∀ x, ‖x‖ ≤ C * ‖K.adjoint x‖)
    {z : X} {u : U} (hu : K u = z) :
    ‖u‖^2 = ‖humControl K z‖^2 + ‖u - humControl K z‖^2 :=
  control_pythagoras K (Submodule.le_topologicalClosure _ ⟨(humGramian K).inverse z,rfl⟩)
    (hu.trans (hum_reaches K hc h z).symm)

/-- The observation constant bounds the operator norm of the HUM selection. -/
theorem hum_cost {C : ℝ} (hc : 0 < C) (h : ∀ x, ‖x‖ ≤ C * ‖K.adjoint x‖) :
    ‖humControl K‖ ≤ C := by
  apply (humControl K).opNorm_le_bound hc.le
  intro z
  obtain ⟨u,hu,he⟩ := (exact_control_iff_observability K hc.le).mpr h z
  exact (control_norm_minimal K
    (Submodule.le_topologicalClosure _ ⟨(humGramian K).inverse z,rfl⟩)
    (he.trans (hum_reaches K hc h z).symm)).trans hu

end PDEControl.Duality
