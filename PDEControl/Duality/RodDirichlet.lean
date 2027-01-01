module
public import PDEControl.Duality.WeakLaplacian
public import PDEControl.Duality.HeatGraph

@[expose] public section
namespace PDEControl.Duality
open PDEControl.KdV MeasureTheory Real Papers.arxiv_2008_02094
open scoped RealInnerProductSpace

/-- On the heat rod, compactly supported controls and continuous restrictions represent the same L² class. -/
theorem smooth_control_rod (φ : SmoothInput π) :
    smoothControl φ = rodClass φ φ.contDiff.continuous := by
  apply Lp.ext
  unfold smoothControl rodClass
  exact (smooth_memLp φ).coeFn_toLp.trans (MemLp.coeFn_toLp _).symm

/-- The interval closure graph embeds into the heat rod graph with zero wall traces. -/
theorem dirichlet_to_rod {u g : HeatState} (h : DirichletGradient (L := π) u g) :
    RodGradient u g := by
  change (u,g) ∈ rodSpace
  refine closure_minimal ?_ rod_closed h
  rintro _ ⟨φ,rfl⟩
  change RodGradient (smoothControl φ) (smoothControl (testDerivative φ))
  rw [smooth_control_rod, smooth_control_rod]
  have b := test_iterate_boundary φ 0
  exact rod_smooth _ _ (fun z => (φ.contDiff.differentiable (by simp) z).hasDerivAt)
    b.1 b.2.1

/-- The gradient in the variational Laplacian has the cosine expansion used in the heat equation. -/
theorem weak_laplacian_rod_series {u f : HeatState} (h : WeakDirichletLaplace (L := π) u f) :
    ∃ g : HeatState, ⟪u,f⟫ = ‖g‖ ^ 2 ∧
      HasSum (fun n => (rodFreq n * ⟪sineBasis n,u⟫) • rodCos n) g := by
  obtain ⟨g,hg,e⟩ := weak_laplacian_energy h
  exact ⟨g,e,rod_test_sum (dirichlet_to_rod hg)⟩
end PDEControl.Duality
