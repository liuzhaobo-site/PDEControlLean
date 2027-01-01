module
public import PDEControl.Duality.HeatWeak

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Set Real Filter Papers.arxiv_2008_02094 PDEControl.NS.Cutoff
open scoped Topology RealInnerProductSpace
variable {T : ℝ} {x : HeatState} {y f g : ℝ → HeatState}

/-- Embed a state into the dual of the Sobolev graph. -/
def rodEmbed : HeatState →L[ℝ] rodSpace →L[ℝ] ℝ :=
  ((innerSL ℝ).comp ((ContinuousLinearMap.fst ℝ HeatState HeatState).comp
    rodSpace.subtypeL)).flip

/-- Pair the gradient with the derivative of a Sobolev test. -/
def rodFlux : HeatState →L[ℝ] rodSpace →L[ℝ] ℝ :=
  ((innerSL ℝ).comp ((ContinuousLinearMap.snd ℝ HeatState HeatState).comp
    rodSpace.subtypeL)).flip

/-- The distributional time derivative is one square integrable dual-valued function. -/
theorem rod_time_derivative (ht : 0 ≤ T) (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (hy : RodWeak T x f y) :
    ∃ g : ℝ → HeatState, MemLp g 2 (volume.restrict (Ioc 0 T)) ∧
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), RodGradient (y s) (g s)) ∧
      MemLp (fun t => rodEmbed (f t) - rodFlux (g t)) 2 (volume.restrict (Ioc 0 T)) ∧
      ∀ v : rodSpace, RodAC T (fun t => rodEmbed (y t) v)
        (fun t => (rodEmbed (f t) - rodFlux (g t)) v) := by
  obtain ⟨_,_,_,g,hg,he,h⟩ := hy
  have aux {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) {z : ℝ → E}
      (hz : MemLp z 2 (volume.restrict (Ioc 0 T))) :
      MemLp (fun t => A (z t)) 2 (volume.restrict (Ioc 0 T)) :=
    A.comp_memLp' hz
  have h1 := aux (F := rodSpace →L[ℝ] ℝ) rodEmbed hf
  have h2 := aux (F := rodSpace →L[ℝ] ℝ) rodFlux hg
  refine ⟨g,hg,he,h1.sub h2,fun v => ?_⟩
  have hi := (rod_source hf v.val.1).sub (rod_source hg v.val.2)
  change RodAC T (fun t => ⟪v.val.1,y t⟫) (fun t => ⟪v.val.1,f t⟫ - ⟪v.val.2,g t⟫)
  apply rod_ac_congr ht (rod_primitive ⟪v.val.1,x⟫
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hi))
  intro t hm
  exact ((rod_balance hf hg _ _ hm).mp (h _ _ v.property t hm)).symm

end PDEControl.Duality
