/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.SmoothDet
public import PDEControl.Domain.D.TransportFamily
public import PDEControl.Domain.D.Piola

@[expose] public section

/-! The exact Piola weight, including its smooth parameter dependence.
The nonzero determinant is required only at the points in use. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS Set Filter
open scoped ContDiff Topology
variable {d : ℕ} {D : Set (Space d)} {G : Space d → Space d}

def weight (G : Space d → Space d) : MatrixField d := fun t x =>
  (differential G t x).det⁻¹ • differential G t x

theorem weight_zero (G : Space d → Space d) :
    weight G 0 = fun _ => ContinuousLinearMap.id ℝ (Space d) := by
  funext x
  rw [weight,differential_zero,det_identity,inv_one,one_smul]

theorem weight_at (hg : ContDiff ℝ ∞ G) {t : ℝ} {x : Space d}
    (h : (differential G t x).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Space d => weight G z.1 z.2) (t,x) := by
  have hA := differential_smooth hg
  exact ((determinant_smooth hA).contDiffAt.inv h).smul hA.contDiffAt

theorem weight_smooth (hg : ContDiff ℝ ∞ G) (m : Motion D G) :
    ContDiff ℝ ∞ (weight G m.t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (weight_at hg (m.det_pos x).ne').comp x
    (contDiffAt_const.prodMk contDiffAt_id)

theorem weight_family (hg : ContDiff ℝ ∞ G) (M : ℕ → Motion D G) :
    Family M (weight G) 1 where
  near x := (weight_at hg (t := 0) (x := x) (by rw [differential_zero,det_identity]; norm_num)).continuousAt
  zero x := by rw [weight_zero,one_smul]
  small := by simp
  along n := (weight_smooth hg (M n)).continuous

theorem transport_weight (m : Motion D G) (f : Space d → Space d) :
    transport m (weight G) f = piola m f := rfl

theorem piola_smooth (hg : ContDiff ℝ ∞ G) (m : Motion D G)
    {f : Space d → Space d} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (piola m f) :=
  ((weight_smooth hg m).clm_apply hf).comp m.inverse

end
end NoSlip.Push
