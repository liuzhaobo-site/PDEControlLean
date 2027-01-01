/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.SquareJensen
public import PDEControl.Domain.D.InsideTube
public import PDEControl.Domain.D.MollifierDiv
public import PDEControl.Domain.D.TwoNorm

@[expose] public section

/-! The unbounded-data estimate. The squared norm of a mollification
is bounded by the scalar mollification of the squared norm, whose
integral equals the original energy on the whole space. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS MeasureTheory Set Filter ContinuousLinearMap
open scoped Convolution
variable {d : ℕ} {f : Space d → Space d}

def meanSquare (n : ℕ) (f : Space d → Space d) : Space d → ℝ :=
  bump d n ⋆[lsmul ℝ ℝ,volume] (fun y => ‖f y‖^2)

theorem meanSquare_integrable (n : ℕ) (hf : MemLp f 2 volume) :
    Integrable (meanSquare n f) volume :=
  (kernel d n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) (l2_sq_int hf)

theorem meanSquare_mass (n : ℕ) (hf : MemLp f 2 volume) :
    ∫ x, meanSquare n f x = ∫ x, ‖f x‖^2 := by
  unfold meanSquare bump
  rw [integral_convolution _ (kernel d n).integrable_normed (l2_sq_int hf),
    (kernel d n).integral_normed,lsmul_apply,one_smul]

theorem mollified_energy (n : ℕ) (hf : MemLp f 2 volume)
    (hl : LocallyIntegrable f volume) (x : Space d) :
    ‖smoothBy (bump d n) f x‖^2 ≤ meanSquare n f x := by
  have h := bump_test d n
  exact square_jensen (a := bump d n) (f := fun y => f (x-y))
    (kernel d n).integrable_normed (kernel d n).nonneg_normed (kernel d n).integral_normed
    (h.2.convolutionExists_left (scalarOp d) h.1.continuous hl x)
    (h.2.convolutionExists_left (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) h.1.continuous
      (l2_sq_int hf).locallyIntegrable x)

theorem smoothBy_two (n : ℕ) (hf : MemLp f 2 volume) (hl : LocallyIntegrable f volume) :
    MemLp (smoothBy (bump d n) f) 2 volume := by
  have hc := (smoothBy_smooth (bump_test d n) hl).continuous
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  apply (meanSquare_integrable n hf).mono' (hc.norm.pow 2).aestronglyMeasurable
  filter_upwards with x
  change ‖‖smoothBy (bump d n) f x‖^2‖ ≤ meanSquare n f x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact mollified_energy n hf hl x

theorem smoothBy_contraction (n : ℕ) (hf : MemLp f 2 volume) (hl : LocallyIntegrable f volume) :
    ‖(smoothBy_two n hf hl).toLp _‖ ≤ ‖hf.toLp f‖ := by
  have h : ‖(smoothBy_two n hf hl).toLp _‖^2 ≤ ‖hf.toLp f‖^2 := by
    rw [l2_square,l2_square,← meanSquare_mass n hf]
    exact integral_mono (l2_sq_int (smoothBy_two n hf hl)) (meanSquare_integrable n hf)
      (mollified_energy n hf hl)
  nlinarith [norm_nonneg (hf.toLp f)]

end
end NoSlip.Push
