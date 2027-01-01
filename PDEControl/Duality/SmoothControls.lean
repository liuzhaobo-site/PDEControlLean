module
public import PDEControl.Duality.IntervalSobolev
public import PDEControl.Duality.Terminal
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Set PDEControl.KdV
open scoped RealInnerProductSpace
variable {T : ℝ}

/-- The L² class of a smooth compactly supported control on the open time interval. -/
def smoothControl (g : SmoothInput T) : IntervalL2 T := (smooth_memLp g).toLp g

/-- Evaluation of a smooth test against an L² signal. -/
theorem smooth_control_pair (g : SmoothInput T) (x : IntervalL2 T) :
    ⟪smoothControl g, x⟫ = ∫ t, g t * x t ∂intervalMeasure T := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have h : ⇑(smoothControl g) =ᵐ[intervalMeasure T] g := (smooth_memLp g).coeFn_toLp
  filter_upwards [h] with t ht
  simp [ht, mul_comm]

/-- Smooth compactly supported time tests separate real L² signals. -/
theorem smooth_control_separates {x : IntervalL2 T}
    (h : ∀ g : SmoothInput T, ⟪smoothControl g, x⟫ = 0) : x = 0 := by
  have hz : ∀ᵐ t ∂intervalMeasure T, t ∈ Ioo 0 T → x t = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp x).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
    intro f hd hc hs
    simpa only [smul_eq_mul] using!
      (smooth_control_pair (T := T) ⟨f,hd,hc,hs⟩ x).symm.trans (h _)
  apply Lp.ext
  filter_upwards [hz, ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := T)),
    Lp.coeFn_zero ℝ 2 (intervalMeasure T)] with t ht hm e
  exact (ht hm).trans e.symm

/-- Smooth controls supported away from both endpoints are dense in real L². -/
theorem smooth_controls_dense (T : ℝ) : Dense (smoothSubspace T : Set (IntervalL2 T)) := by
  have h : (smoothSubspace T).topologicalClosure = ⊤ := by
    apply Submodule.topologicalClosure_eq_top_iff.mpr
    refine eq_bot_iff.mpr fun x hx => smooth_control_separates fun g => ?_
    exact hx (smoothControl g) ⟨g, (smooth_memLp g).coeFn_toLp⟩
  intro x
  exact (show x ∈ (smoothSubspace T).topologicalClosure by rw [h]; trivial)

/-- Every L² input can be approximated to any positive tolerance by a smooth control. -/
theorem smooth_control_approx (x : IntervalL2 T) {ε : ℝ} (he : 0 < ε) :
    ∃ g : SmoothInput T, dist x (smoothControl g) < ε := by
  obtain ⟨y, ⟨g,hg⟩, hy⟩ := (smooth_controls_dense T).exists_dist_lt x he
  have e : y = smoothControl g := Lp.ext (hg.trans (smooth_memLp g).coeFn_toLp.symm)
  exact ⟨g,e ▸ hy⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Smooth controls and L² controls give the same closed reachable set. -/
theorem smooth_reachable_closure (K : IntervalL2 T →L[ℝ] H) :
    closure (K '' (smoothSubspace T : Set (IntervalL2 T))) = closure (range K) := by
  refine le_antisymm (closure_mono (image_subset_range _ _)) (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨u,rfl⟩
  exact image_closure_subset_closure_image K.continuous ⟨u,smooth_controls_dense T u,rfl⟩

/-- Approximate controllability by smooth controls is equivalent to adjoint injectivity. -/
theorem smooth_approximate_iff (K : IntervalL2 T →L[ℝ] H) :
    Dense (K '' (smoothSubspace T : Set (IntervalL2 T))) ↔ Function.Injective K.adjoint := by
  rw [dense_iff_closure_eq, smooth_reachable_closure, ← approximate_iff_observation_injective]
  change (K.range.topologicalClosure : Set H) = univ ↔ _
  exact Submodule.coe_eq_univ
end PDEControl.Duality
