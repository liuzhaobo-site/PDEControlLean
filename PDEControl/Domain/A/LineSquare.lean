/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.SegmentEnergy

@[expose] public section

/-! Unit-interval Jensen in a vector space and the pointwise
bound by the integral of the full Dirichlet density. -/
namespace NoSlip.Form
noncomputable section
open NoSlip.NS Set MeasureTheory
open scoped ContDiff

theorem unit_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Continuous g) :
    ‖∫ t in Icc (0:ℝ) 1, g t‖^2 ≤ ∫ t in Icc (0:ℝ) 1, ‖g t‖^2 := by
  have h1 : (∫ _ in Icc (0:ℝ) 1, (1:ℝ)) = 1 := by simp
  have h2 : Integrable (fun t => (1:ℝ) • g t) (volume.restrict (Icc (0:ℝ) 1)) :=
    (continuous_const.smul hg).integrableOn_Icc
  have h3 : Integrable (fun t => (1:ℝ) * ‖g t‖^2) (volume.restrict (Icc (0:ℝ) 1)) :=
    (continuous_const.mul (hg.norm.pow 2)).integrableOn_Icc
  simpa only [one_mul,one_smul] using
    Push.square_jensen (integrable_const _) (fun _ => zero_le_one) h1 h2 h3

variable {d : ℕ} {f : Space d → Space d}

theorem segment_square (hf : ContDiff ℝ ∞ f) (x h : Space d) :
    ‖f (x+h) - f x‖^2 ≤ ‖h‖^2 * ∫ t in Icc (0:ℝ) 1, density f (line x h t) := by
  have hc : Continuous (line x h) := continuous_const.add (continuous_id.smul continuous_const)
  have hd : Continuous (fun t => fderiv ℝ f (line x h t) h) :=
    ((hf.continuous_fderiv (by simp)).comp hc).clm_apply continuous_const
  rw [← segment_integral hf,← integral_const_mul]
  apply (unit_square hd).trans
  exact integral_mono (hd.norm.pow 2).integrableOn_Icc
    (continuous_const.mul ((density_cont hf).comp hc)).integrableOn_Icc
    (fun _ => linear_bound _ h)

end
end NoSlip.Form
