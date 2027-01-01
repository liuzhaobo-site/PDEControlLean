module
public import PDEControl.Duality.SmoothControls

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open Set MeasureTheory PDEControl.KdV
open scoped RealInnerProductSpace
variable {L : ℝ} {u g f : IntervalL2 L}

/-- H₀¹ as the L² product closure of smooth compactly supported value and derivative pairs. -/
def DirichletGradient (u g : IntervalL2 L) : Prop :=
  (u,g) ∈ closure (range fun φ : SmoothInput L => (smoothControl φ, smoothControl (testDerivative φ)))

/-- Positive weak Dirichlet Laplacian, using every energy test and no boundary condition on g. -/
def WeakDirichletLaplace (u f : IntervalL2 L) : Prop :=
  ∃ g, DirichletGradient u g ∧
    ∀ v h, DirichletGradient v h → ⟪h,g⟫ = ⟪v,f⟫

/-- Compactly supported test functions belong to the Dirichlet graph. -/
theorem dirichlet_test (φ : SmoothInput L) :
    DirichletGradient (smoothControl φ) (smoothControl (testDerivative φ)) :=
  subset_closure ⟨φ,rfl⟩

/-- A continuous linear identity on test pairs extends to the energy graph. -/
theorem dirichlet_test_extension (h : ∀ φ : SmoothInput L,
    ⟪smoothControl (testDerivative φ),g⟫ = ⟪smoothControl φ,f⟫)
    {v w : IntervalL2 L} (hv : DirichletGradient v w) : ⟪w,g⟫ = ⟪v,f⟫ := by
  have closed : IsClosed {p : IntervalL2 L × IntervalL2 L | ⟪p.2,g⟫ = ⟪p.1,f⟫} :=
    isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
  exact closure_minimal (by rintro _ ⟨φ,rfl⟩; exact h φ) closed hv

/-- Distributional differentiation of L² classes expressed through test pairings. -/
theorem weak_derivative_iff_pairings :
    HasIntervalWeakDeriv L u g ↔ ∀ φ : SmoothInput L,
      ⟪smoothControl (testDerivative φ),u⟫ = -⟪smoothControl φ,g⟫ := by
  simp only [smooth_control_pair]
  rfl

/-- Every smooth test pair has the indicated distributional derivative. -/
theorem smooth_control_weak_derivative (hL : 0 < L) (φ : SmoothInput L) :
    HasIntervalWeakDeriv L (smoothControl φ) (smoothControl (testDerivative φ)) := by
  have v := smooth_memLp (testDerivative φ)
  have d : HasIntervalWeakDeriv L φ (testDerivative φ) := by
    apply (weakDeriv_iff_primitive hL (smooth_memLp φ) v).mpr
    refine ⟨φ 0, Filter.Eventually.of_forall fun x => ?_⟩
    have hd : ∀ t, HasDerivAt φ (testDerivative φ t) t :=
      fun t => (φ.contDiff.differentiable (by simp) t).hasDerivAt
    unfold weakPrimitive
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((testDerivative φ).contDiff.continuous.intervalIntegrable _ _)]
    ring
  exact weakDeriv_congr_ae d (smooth_memLp φ).coeFn_toLp.symm v.coeFn_toLp.symm

/-- The closure definition of H₀¹ gives the usual first weak derivative. -/
theorem dirichlet_first_derivative (hL : 0 < L) (hu : DirichletGradient u g) :
    HasIntervalWeakDeriv L u g := by
  apply weak_derivative_iff_pairings.mpr
  intro φ
  have e := dirichlet_test_extension (g := smoothControl φ)
    (f := -smoothControl (testDerivative φ)) (fun ψ => by
      rw [inner_neg_right,real_inner_comm,real_inner_comm (smoothControl (testDerivative φ)) (smoothControl ψ)]
      linarith only [weak_derivative_iff_pairings.mp (smooth_control_weak_derivative hL ψ) φ]) hu
  rw [inner_neg_right] at e
  rw [real_inner_comm,real_inner_comm g]
  linarith only [e]

/-- The positive Dirichlet operator equals minus the second weak derivative on its energy domain. -/
theorem weak_laplacian_iff_second_derivative (hL : 0 < L) :
    WeakDirichletLaplace u f ↔ ∃ g, DirichletGradient u g ∧
      HasIntervalWeakDeriv L u g ∧ HasIntervalWeakDeriv L g (-f : IntervalL2 L) := by
  constructor
  · rintro ⟨w,hw,h⟩
    refine ⟨w,hw,dirichlet_first_derivative hL hw,weak_derivative_iff_pairings.mpr fun φ => ?_⟩
    rw [inner_neg_right,neg_neg]
    exact h _ _ (dirichlet_test φ)
  · rintro ⟨w,hw,_,h⟩
    refine ⟨w,hw,fun _ _ hv => dirichlet_test_extension (fun φ => ?_) hv⟩
    simpa only [inner_neg_right,neg_neg] using weak_derivative_iff_pairings.mp h φ

/-- The Laplacian quadratic form is the squared derivative norm. -/
theorem weak_laplacian_energy (h : WeakDirichletLaplace u f) :
    ∃ g, DirichletGradient u g ∧ ⟪u,f⟫ = ‖g‖ ^ 2 := by
  obtain ⟨w,hw,e⟩ := h
  exact ⟨w,hw,(e _ _ hw).symm.trans (real_inner_self_eq_norm_sq w)⟩

/-- Symmetry of the positive weak Dirichlet Laplacian. -/
theorem weak_laplacian_symmetric {v k : IntervalL2 L}
    (hu : WeakDirichletLaplace u f) (hv : WeakDirichletLaplace v k) : ⟪v,f⟫ = ⟪u,k⟫ := by
  obtain ⟨w,hw,e⟩ := hu
  obtain ⟨z,hz,d⟩ := hv
  rw [← e _ _ hz, ← d _ _ hw, real_inner_comm]
/-- The gradient is uniquely determined by the Dirichlet state. -/
theorem dirichlet_gradient_unique (hL : 0 < L) {w : IntervalL2 L}
    (ha : DirichletGradient u g) (hb : DirichletGradient u w) : g = w := by
  apply sub_eq_zero.mp
  apply smooth_control_separates
  intro φ
  rw [inner_sub_right]
  linarith only [weak_derivative_iff_pairings.mp (dirichlet_first_derivative hL ha) φ,
    weak_derivative_iff_pairings.mp (dirichlet_first_derivative hL hb) φ]

/-- The variational Laplacian is single valued. -/
theorem weak_laplacian_unique (hL : 0 < L) {k : IntervalL2 L}
    (ha : WeakDirichletLaplace u f) (hb : WeakDirichletLaplace u k) : f = k := by
  obtain ⟨w,hw,e⟩ := ha
  obtain ⟨z,hz,d⟩ := hb
  cases dirichlet_gradient_unique hL hw hz
  apply sub_eq_zero.mp
  apply smooth_control_separates
  intro φ
  rw [inner_sub_right, ← e _ _ (dirichlet_test φ), ← d _ _ (dirichlet_test φ),sub_self]
end PDEControl.Duality
