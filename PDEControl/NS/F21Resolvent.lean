/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp

/-! Teacher p. 24. The full variational equation and its derivative
for a Hilbert graph continuously embedded in the ambient L² space.
No injectivity, density or spectral representation is needed. -/
@[expose] public section
namespace PDEControl.NS.F21Resolvent
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology ContDiff
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def gram (V : E →L[ℝ] H) (t : ℝ) : E →L[ℝ] E :=
  V.adjoint.comp V + t^2 • ContinuousLinearMap.id ℝ E

def minimizer (V : E →L[ℝ] H) (b : H) (t : ℝ) : E :=
  (gram V t).inverse (V.adjoint b)

theorem gram_pair (V : E →L[ℝ] H) (t : ℝ) (v w : E) :
    ⟪gram V t v,w⟫ = ⟪V v,V w⟫ + t^2 * ⟪v,w⟫ := by
  change ⟪V.adjoint (V v) + t^2 • v,w⟫ = _
  rw [inner_add_left,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left]

theorem gram_inverse (V : E →L[ℝ] H) {t : ℝ} (ht : 0 < t) :
    (gram V t).IsInvertible := by
  let B := (innerSL ℝ).comp (gram V t)
  have hc : IsCoercive B := by
    refine ⟨t^2,by positivity,?_⟩
    intro v
    change _ ≤ ⟪gram V t v,v⟫
    rw [gram_pair,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    nlinarith only [sq_nonneg ‖V v‖]
  refine ⟨hc.continuousLinearEquivOfBilin,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  exact (hc.unique_continuousLinearEquivOfBilin (v := v) (f := gram V t v) (fun _ => rfl)).symm

theorem minimizer_smooth (V : E →L[ℝ] H) (b : H) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ ∞ (minimizer V b) t := by
  have h : ContDiffAt ℝ ∞ (gram V) t :=
    contDiffAt_const.add ((contDiffAt_id.pow 2).smul contDiffAt_const)
  exact (((gram_inverse V ht).contDiffAt_map_inverse (n := ∞)).comp t h).clm_apply contDiffAt_const

theorem minimizer_eq (V : E →L[ℝ] H) (b : H) {t : ℝ} (ht : 0 < t) :
    gram V t (minimizer V b t) = V.adjoint b :=
  ((gram_inverse V ht).inverse_apply_eq.mp
    (show (gram V t).inverse (V.adjoint b) = minimizer V b t from rfl)).symm

theorem variation (V : E →L[ℝ] H) (b : H) {t : ℝ} (ht : 0 < t) (w : E) :
    ⟪V (minimizer V b t)-b,V w⟫ + t^2 * ⟪minimizer V b t,w⟫ = 0 := by
  have h := gram_pair V t (minimizer V b t) w
  rw [minimizer_eq V b ht,ContinuousLinearMap.adjoint_inner_left] at h
  rw [inner_sub_left]
  linarith

theorem least_cost (V : E →L[ℝ] H) (b : H) {t : ℝ} (ht : 0 < t) (u : E) :
    ‖V (minimizer V b t)-b‖^2 / t^2 + ‖minimizer V b t‖^2 ≤
      ‖V u-b‖^2 / t^2 + ‖u‖^2 := by
  let z := minimizer V b t
  let w := u - z
  have he : u = z + w := by unfold w; abel
  have hu : V u - b = (V z - b) + V w := by rw [he,map_add]; abel
  have hv : ⟪V z-b,V w⟫ + t^2 * ⟪z,w⟫ = 0 := variation V b ht w
  rw [hu,norm_add_sq_real,he,norm_add_sq_real]
  change ‖V z-b‖^2 / t^2 + ‖z‖^2 ≤ _
  field_simp
  nlinarith only [hv,sq_nonneg ‖V w‖,mul_nonneg (sq_nonneg t) (sq_nonneg ‖w‖)]

theorem slope_identity (V : E →L[ℝ] H) (b : H) {t : ℝ} (ht : 0 < t) :
    let z := minimizer V b
    ‖V (deriv z t)‖^2 + ‖t • deriv z t + z t‖^2 = ‖z t‖^2 := by
  let z := minimizer V b
  have hz : HasDerivAt z (deriv z t) t :=
    ((minimizer_smooth V b ht).differentiableAt (by simp)).hasDerivAt
  have hh : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
    simpa using! (hasDerivAt_id' t).fun_pow 2
  have hg : HasDerivAt (fun s => gram V s (z s))
      (gram V t (deriv z t) + (2*t) • z t) t := by
    change HasDerivAt (fun s => V.adjoint (V (z s)) + s^2 • z s)
      (V.adjoint (V (deriv z t)) + t^2 • deriv z t + (2*t) • z t) t
    rw [add_assoc]
    exact HasDerivAt.add ((V.adjoint.comp V).hasFDerivAt.comp_hasDerivAt t hz) (hh.smul hz)
  have he : (fun _ : ℝ => V.adjoint b) =ᶠ[𝓝 t] (fun s => gram V s (z s)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (minimizer_eq V b hs).symm
  have h₀ := (hg.congr_of_eventuallyEq he).unique (hasDerivAt_const t (V.adjoint b))
  have h := congrArg (fun x => ⟪x,deriv z t⟫) h₀
  change ⟪gram V t (deriv z t) + (2*t) • z t,deriv z t⟫ = ⟪(0:E),deriv z t⟫ at h
  rw [inner_add_left,gram_pair,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_smul_left,inner_zero_left,real_inner_comm (deriv z t)] at h
  change ‖V (deriv z t)‖^2 + ‖t • deriv z t + z t‖^2 = ‖z t‖^2
  rw [norm_add_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_left]
  linarith only [h]

end
end PDEControl.NS.F21Resolvent
