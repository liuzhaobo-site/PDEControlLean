/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.D42_BochnerEhrling

@[expose] public section

/-! Representatives, squared distance and restriction in L². -/
namespace NoSlip.Push
noncomputable section
open MeasureTheory Set Filter
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {μ : Measure X} {f g : X → E}

theorem l2_square (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [D.d3_L2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

theorem l2_dist_sq (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) ^ 2 = ∫ x, ‖f x - g x‖^2 ∂μ := by
  rw [dist_eq_norm,D.d3_L2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g),hf.coeFn_toLp,hg.coeFn_toLp]
    with x hx hy hz
  rw [hx,Pi.sub_apply,hy,hz]

omit [InnerProductSpace ℝ E] in
theorem l2_sq_int (hf : MemLp f 2 μ) : Integrable (fun x => ‖f x‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

theorem l2_restrict_dist (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (s : Set X) :
    dist ((hf.restrict (s := s)).toLp f) ((hg.restrict s).toLp g) ≤ dist (hf.toLp f) (hg.toLp g) := by
  have he : (∫ x in s, ‖f x - g x‖^2 ∂μ) ≤ ∫ x, ‖f x - g x‖^2 ∂μ :=
    setIntegral_le_integral (l2_sq_int (hf.sub hg)) (Eventually.of_forall fun _ => sq_nonneg _)
  rw [← l2_dist_sq hf hg, ← l2_dist_sq (hf.restrict s) (hg.restrict s)] at he
  have hpos : 0 ≤ dist (hf.toLp f) (hg.toLp g) := dist_nonneg
  nlinarith

end
end NoSlip.Push
