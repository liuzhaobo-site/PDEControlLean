import PDEControl.Duality.Terminal
import PDEControl.Duality.InteriorHeat
import PDEControl.Duality.SmoothControls

open PDEControl.Duality MeasureTheory Set Papers.arxiv_2008_02094
variable {H U X : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

-- An observation estimate gives a control with the same constant.
example (S : H →L[ℝ] X) (K : U →L[ℝ] X) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ φ, ‖S.adjoint φ‖ ≤ C * ‖K.adjoint φ‖) (z : H) :
    ∃ u, ‖u‖ ≤ C * ‖z‖ ∧ S z + K u = 0 :=
  (null_control_iff_observability S K hc).mpr h z

-- Conversely, a uniform null control bound gives the adjoint estimate.
example (S : H →L[ℝ] X) (K : U →L[ℝ] X) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ z, ∃ u, ‖u‖ ≤ C * ‖z‖ ∧ S z + K u = 0) :
    ∀ φ, ‖S.adjoint φ‖ ≤ C * ‖K.adjoint φ‖ :=
  (null_control_iff_observability S K hc).mp h

-- Exact control uses a lower bound for the adjoint of K.
example (K : U →L[ℝ] X) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ φ, ‖φ‖ ≤ C * ‖K.adjoint φ‖) (x : X) :
    ∃ u, ‖u‖ ≤ C * ‖x‖ ∧ K u = x :=
  (exact_control_iff_observability K hc).mpr h x

-- Abstract HUM duality on a test space E.
example {E : Type} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ φ, ‖A φ‖ ≤ C * ‖B φ‖) (z : H) :
    ∃ g : U, ‖g‖ ≤ C * ‖z‖ ∧ ∀ φ, inner ℝ g (B φ) = -inner ℝ z (A φ) :=
  observability_implies_control A B C hc h z

-- Heat equation on (0, π) at time 1 with an internal control supported in ω.
example {ω : Set ℝ} (ho : IsOpen ω) (hn : ω.Nonempty) (hs : ω ⊆ Ioo 0 Real.pi)
    (x : HeatState) :
    ∃ f : ℝ → HeatState, MemLp f 2 (volume.restrict (Ioc (0:ℝ) 1)) ∧
      (∀ t, ∀ᵐ z ∂volume.restrict (Ioo 0 Real.pi), z ∉ ω → f t z = 0) ∧
      ContinuousOn (heatPath x f) (Icc 0 1) ∧ heatPath x f 0 = x ∧ heatPath x f 1 = 0 :=
  interior_heat_null zero_lt_one ho hn hs x

-- Approximate a given input in the interval L² norm.
open PDEControl.KdV
example (T : ℝ) (u : IntervalL2 T) {ε : ℝ} (h : 0 < ε) :
    ∃ v ∈ smoothSubspace T, dist u v < ε :=
  (smooth_controls_dense T).exists_dist_lt u h
