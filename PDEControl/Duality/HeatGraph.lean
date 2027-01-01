module
public import PDEControl.Duality.HeatSpace
public import PDEControl.Duality.HeatScalar

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Set Real Filter Papers.arxiv_2008_02094 PDEControl.NS.Cutoff
open scoped Topology RealInnerProductSpace
variable {T : ℝ} {x : HeatState} {y f g : ℝ → HeatState}

/-- Fourier synthesis of the spatial derivative. -/
def rodSeries (x : HeatState) :=
  ∑' n, (rodFreq n * ⟪sineBasis n,x⟫) • rodCos n

/-- Parseval expansion of the state. -/
theorem rod_state_sum (x : HeatState) :
    HasSum (fun n => ⟪sineBasis n,x⟫ • sineBasis n) x := by
  simpa only [HilbertBasis.repr_apply_apply] using sineBasis.hasSum_repr x

/-- Convergence in the graph of the Dirichlet derivative. -/
theorem rod_series (h : Summable fun n => (rodFreq n * ⟪sineBasis n,x⟫)^2) :
    HasSum (fun n => (rodFreq n * ⟪sineBasis n,x⟫) • rodCos n) (rodSeries x) ∧
    RodGradient x (rodSeries x) ∧ ‖rodSeries x‖^2 = ∑' n, (rodFreq n * ⟪sineBasis n,x⟫)^2 := by
  have hs : HasSum (fun n => (rodFreq n * ⟪sineBasis n,x⟫) • rodCos n) (rodSeries x) := by
    apply Summable.hasSum
    apply (rod_cos_orthonormal.orthogonalFamily.summable_iff_norm_sq_summable
      (fun n => rodFreq n * ⟪sineBasis n,x⟫)).mpr
    simpa only [Real.norm_eq_abs,sq_abs] using h
  have hg : RodGradient x (rodSeries x) := by
    apply rod_closed.mem_of_tendsto ((rod_state_sum x).prodMk hs)
    apply Eventually.of_forall
    intro s
    apply rodSpace.sum_mem
    intro n _
    simpa only [Prod.smul_mk,smul_smul,mul_comm] using
      rodSpace.smul_mem ⟪sineBasis n,x⟫
        (show (sineBasis n,rodFreq n • rodCos n) ∈ rodSpace from rod_wave n)
  refine ⟨hs,hg,?_⟩
  have e := (hs.mapL (innerSL ℝ (rodSeries x))).tsum_eq
  simp only [innerSL_apply_apply,inner_smul_right,real_inner_self_eq_norm_sq] at e
  rw [← e]
  apply tsum_congr
  intro n
  rw [real_inner_comm (rodCos n),rod_coeff hg,sq]

/-- The distributional derivative is unique, using sine tests with free normal derivative. -/
theorem rod_unique {a b : HeatState} (ha : RodGradient x a) (hb : RodGradient x b) : a = b := by
  apply sine_ext
  intro n
  have d : ∀ z, HasDerivAt (fun t => √(2/π)*sin (rodFreq n*t))
      (rodFreq n*(√(2/π)*cos (rodFreq n*z))) z := by
    intro z
    convert (((hasDerivAt_id' z).const_mul (rodFreq n)).sin.const_mul (√(2/π))) using 1
    ring
  rw [rod_sine,real_inner_comm,real_inner_comm b _]
  have d' : ∀ z, HasDerivAt (fun t => √(2/π)*sin (rodFreq n*t))
      ((fun z => rodFreq n*(√(2/π)*cos (rodFreq n*z))) z) z := d
  exact add_right_cancel ((ha _ (fun z => rodFreq n*(√(2/π)*cos (rodFreq n*z))) (by fun_prop) (by fun_prop) d').trans
    (hb _ (fun z => rodFreq n*(√(2/π)*cos (rodFreq n*z))) (by fun_prop) (by fun_prop) d').symm)

/-- Every Sobolev test can be approximated simultaneously with its derivative. -/
theorem rod_test_sum {w : HeatState} (h : RodGradient x w) :
    HasSum (fun n => (rodFreq n * ⟪sineBasis n,x⟫) • rodCos n) w := by
  have hs := rod_cos_orthonormal.inner_products_summable w
  simp only [Real.norm_eq_abs,sq_abs,rod_coeff h] at hs
  exact (rod_unique (rod_series hs).2.1 h) ▸ (rod_series hs).1

end PDEControl.Duality
