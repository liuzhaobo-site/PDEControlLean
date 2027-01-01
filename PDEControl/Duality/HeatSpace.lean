module
public import PDEControl.Duality.HeatEigenfunctions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Set Real Papers.arxiv_2008_02094
open scoped RealInnerProductSpace

/-- Restrict a continuous function to the rod as an L² class. -/
def rodClass (u : ℝ → ℝ) (hu : Continuous u) : HeatState :=
  (show MemLp u 2 (volume.restrict (Ioo 0 π)) from
    (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr
      ((hu.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)).toLp u

/-- Weak spatial derivative with homogeneous Dirichlet traces. Tests need not vanish at the walls. -/
def RodGradient (y g : HeatState) : Prop :=
  ∀ φ ψ : ℝ → ℝ, ∀ hφ : Continuous φ, ∀ hψ : Continuous ψ, (∀ z, HasDerivAt φ (ψ z) z) →
    ⟪g,rodClass φ hφ⟫ + ⟪y,rodClass ψ hψ⟫ = 0

/-- Sobolev space H₀¹ represented by the graph of the distributional derivative of the zero extension. -/
def rodSpace : Submodule ℝ (HeatState × HeatState) where
  carrier := {p | RodGradient p.1 p.2}
  zero_mem' := by intro φ ψ h k d; simp
  add_mem' := by
    intro p q hp hq φ ψ h k d
    simp only [Prod.fst_add,Prod.snd_add,inner_add_left]
    linarith [hp φ ψ h k d,hq φ ψ h k d]
  smul_mem' := by
    intro r p hp φ ψ h k d
    simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,← mul_add,hp φ ψ h k d,mul_zero]

/-- Closedness of the Dirichlet graph in L² × L². -/
theorem rod_closed : IsClosed (rodSpace : Set (HeatState × HeatState)) := by
  change IsClosed {p : HeatState × HeatState | RodGradient p.1 p.2}
  unfold RodGradient
  simp only [ofPred_forall]
  repeat' apply isClosed_iInter; intro
  apply isClosed_eq <;> fun_prop

/-- Physical inner product of two continuous representatives. -/
theorem rod_inner {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    ⟪rodClass u hu,rodClass v hv⟫ = ∫ z in (0:ℝ)..π, u z * v z := by
  rw [L2.inner_def,intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo]
  unfold rodClass
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (f := u) (μ := volume.restrict (Ioo 0 π))
    ((memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr
      ((hu.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)),
    MemLp.coeFn_toLp (f := v) (μ := volume.restrict (Ioo 0 π))
    ((memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr
      ((hv.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self))] with z hz hw
  rw [hz,hw]; simp [RCLike.inner_apply,mul_comm]

/-- Classical integration by parts places smooth zero-trace data in the weak graph. -/
theorem rod_smooth {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hd : ∀ z, HasDerivAt u (v z) z) (h0 : u 0 = 0) (hπ : u π = 0) :
    RodGradient (rodClass u hu) (rodClass v hv) := by
  intro φ ψ h k d
  rw [rod_inner hv h,rod_inner hu k,← intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop : Continuous (fun z => v z * φ z)) 0 π) (Continuous.intervalIntegrable (by fun_prop : Continuous (fun z => u z * ψ z)) 0 π)]
  simpa [h0,hπ] using intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (a := 0) (b := π) hu.continuousOn h.continuousOn (fun z _ => hd z) (fun z _ => d z)
    (hv.intervalIntegrable _ _) (k.intervalIntegrable _ _)

/-- Positive Dirichlet wave number. -/
def rodFreq (n : ℕ) : ℝ := ((n+1 : ℕ) : ℝ)

/-- Normalized cosine companion of the Dirichlet wave. -/
def rodCos (n : ℕ) := rodClass (fun z => √(2/π) * cos (rodFreq n*z)) (by fun_prop)

/-- Normalized sines have their classical spatial representatives. -/
theorem rod_sine (n : ℕ) :
    sineBasis n = rodClass (fun z => √(2/π) * sin (rodFreq n*z)) (by fun_prop) := by
  apply Lp.ext
  unfold rodClass
  exact (sineBasis_ae_eq n).trans (MemLp.coeFn_toLp _).symm

/-- Scalar multiplication commutes with restriction to the rod. -/
theorem rod_scale (r : ℝ) {u : ℝ → ℝ} (h : Continuous u) :
    r • rodClass u h = rodClass (fun z => r*u z) (continuous_const.mul h) := by
  apply Lp.ext
  refine (Lp.coeFn_smul r _).trans ?_
  unfold rodClass
  refine Filter.EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm
  exact Filter.EventuallyEq.fun_comp (MemLp.coeFn_toLp _) (fun a : ℝ => r*a)

/-- Sine eigenfunctions and their derivatives are admissible variational tests. -/
theorem rod_wave (n : ℕ) : RodGradient (sineBasis n) (rodFreq n • rodCos n) := by
  rw [rod_sine,rodCos,rod_scale]
  apply rod_smooth
  · intro z
    convert (((hasDerivAt_id' z).const_mul (rodFreq n)).sin.const_mul (√(2/π))) using 1
    ring
  · simp
  · simp only [rodFreq,sin_nat_mul_pi,mul_zero]

/-- Green identity for an arbitrary weak Dirichlet state against one Fourier mode. -/
theorem rod_coeff {y g : HeatState} (hy : RodGradient y g) (n : ℕ) :
    ⟪rodCos n,g⟫ = rodFreq n * ⟪sineBasis n,y⟫ := by
  have h := hy (fun z => √(2/π)*cos (rodFreq n*z))
    (fun z => -rodFreq n*(√(2/π)*sin (rodFreq n*z))) (by fun_prop) (by fun_prop)
    (fun z => by
      convert (((hasDerivAt_id' z).const_mul (rodFreq n)).cos.const_mul (√(2/π))) using 1
      ring)
  rw [← rod_scale (-rodFreq n) (by fun_prop : Continuous (fun z => √(2/π)*sin (rodFreq n*z))),
    real_inner_smul_right,← rod_sine] at h
  rw [real_inner_comm,real_inner_comm y]
  unfold rodCos
  linarith

/-- Orthogonality of the cosine gradients follows from the weak Green identity. -/
theorem rod_cos_orthonormal : Orthonormal ℝ rodCos := by
  apply orthonormal_iff_ite.mpr
  intro i j
  have h := rod_coeff (rod_wave j) i
  rw [real_inner_smul_right,orthonormal_iff_ite.mp sineBasis.orthonormal] at h
  apply mul_left_cancel₀ (show rodFreq j ≠ 0 by unfold rodFreq; positivity)
  rw [h]
  split <;> simp_all

end PDEControl.Duality
