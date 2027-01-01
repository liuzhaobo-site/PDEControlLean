/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.PiolaWeight
public import PDEControl.Domain.D.InverseDerivative

@[expose] public section

/-! Coefficient fields for the spatial derivative of a Piola transform.
The part multiplying the undifferentiated input vanishes at t = 0.
The parts multiplying its derivatives reduce to a Kronecker delta. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS Set Filter
open scoped ContDiff Topology
variable {d : ℕ} {D : Set (Space d)} {G : Space d → Space d}

def backAxis (G : Space d → Space d) (i : Fin d) (t : ℝ) (x : Space d) : Space d :=
  (differential G t x).inverse (axis i)

def orderZero (G : Space d → Space d) (i : Fin d) : MatrixField d := fun t x =>
  fderiv ℝ (weight G t) x (backAxis G i t x)

def orderOne (G : Space d → Space d) (i j : Fin d) : MatrixField d := fun t x =>
  (backAxis G i t x) j • weight G t x

theorem backAxis_zero (G : Space d → Space d) (i : Fin d) (x : Space d) :
    backAxis G i 0 x = axis i := by simp [backAxis,differential_zero]

theorem orderZero_zero (G : Space d → Space d) (i : Fin d) (x : Space d) :
    orderZero G i 0 x = 0 := by simp [orderZero,weight_zero]

theorem orderOne_zero (G : Space d → Space d) (i j : Fin d) (x : Space d) :
    orderOne G i j 0 x = (if j = i then (1:ℝ) else 0) • ContinuousLinearMap.id ℝ (Space d) := by
  simp [orderOne,weight_zero,backAxis_zero,axis]

theorem weight_derivative_at_zero (hg : ContDiff ℝ ∞ G) (x : Space d) :
    ContinuousAt (fun z : ℝ × Space d => fderiv ℝ (weight G z.1) z.2) (0,x) := by
  have h := weight_at hg (t := 0) (x := x) (by rw [differential_zero,det_identity]; norm_num)
  have he : ContDiffAt ℝ ∞ (fun z : (ℝ × Space d) × Space d => weight G z.1.1 z.2) ((0,x),x) :=
    h.comp (f := fun z : (ℝ × Space d) × Space d => (z.1.1,z.2)) ((0,x),x)
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact (ContDiffAt.fderiv (f := fun z : ℝ × Space d => weight G z.1)
    (g := Prod.snd) (m := 1) (x₀ := (0,x)) he contDiffAt_snd (by simp)).continuousAt

theorem orderZero_family (hg : ContDiff ℝ ∞ G) (M : ℕ → Motion D G) (i : Fin d) :
    Family M (orderZero G i) 0 where
  near x := (weight_derivative_at_zero hg x).clm_apply
    ((inverse_at_zero hg x).clm_apply continuousAt_const)
  zero x := by
    rw [orderZero_zero]
    exact (zero_smul ℝ (ContinuousLinearMap.id ℝ (Space d))).symm
  small := by simp
  along n := ((weight_smooth hg (M n)).continuous_fderiv (by simp)).clm_apply
    ((M n).matrix_inverse_cont.clm_apply continuous_const)

theorem orderOne_family (hg : ContDiff ℝ ∞ G) (M : ℕ → Motion D G) (i j : Fin d) :
    Family M (orderOne G i j) (if j = i then 1 else 0) where
  near x := by
    have h : ContinuousAt (fun z : ℝ × Space d => backAxis G i z.1 z.2) (0,x) :=
      (inverse_at_zero hg x).clm_apply continuousAt_const
    exact (((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).continuousAt.comp h).smul
      ((weight_family hg M).near x))
  zero x := orderOne_zero G i j x
  small := by split <;> simp
  along n := by
    have h : Continuous (backAxis G i (M n).t) :=
      (M n).matrix_inverse_cont.clm_apply continuous_const
    exact ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp h).smul
      (weight_smooth hg (M n)).continuous

end
end NoSlip.Push
