module
public import PDEControl.Duality.Terminal
public import PDEControl.KdV.QuadraticFlow

@[expose] public section
namespace PDEControl.Duality
variable {X U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- A lower observation bound supplies a bounded linear right inverse with the same cost. -/
theorem right_inverse_of_observability (K : U →L[ℝ] X) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ φ, ‖φ‖ ≤ C * ‖K.adjoint φ‖) :
    ∃ L : X →L[ℝ] U, ‖L‖ ≤ C ∧ ∀ z, K (L z) = z := by
  obtain ⟨L,hL,hK,_⟩ := linear_null_control (-(ContinuousLinearMap.id ℝ X)) K hc
    (by simpa using h)
  exact ⟨L,hL,fun z => by symm; simpa [neg_add_eq_zero] using hK z⟩

/-- Reach a target under a quadratic perturbation of an observable linear endpoint map. -/
theorem quadratic_reachability (K : U →L[ℝ] X) (Q : U →L[ℝ] U →L[ℝ] X)
    {C R : ℝ} (hc : 0 ≤ C) (h : ∀ φ, ‖φ‖ ≤ C * ‖K.adjoint φ‖)
    (hr : 0 ≤ R) (hs : C * ‖Q‖ * R ≤ 1/4) (z : X) (hz : C * ‖z‖ ≤ R/2) :
    ∃ u : U, ‖u‖ ≤ R ∧ K u + Q u u = z := by
  obtain ⟨L,hL,hK⟩ := right_inverse_of_observability K hc h
  let B := -((ContinuousLinearMap.compL ℝ U X U L).comp Q)
  have hd : ‖L z‖ ≤ R/2 := (L.le_opNorm z).trans
    ((mul_le_mul_of_nonneg_right hL (norm_nonneg z)).trans hz)
  have hb : ‖B‖ ≤ C * ‖Q‖ := by
    apply B.opNorm_le_bound (mul_nonneg hc (norm_nonneg Q))
    intro x
    apply (B x).opNorm_le_bound (mul_nonneg (mul_nonneg hc (norm_nonneg Q)) (norm_nonneg x))
    intro y
    change ‖-(L (Q x y))‖ ≤ _
    rw [norm_neg, mul_assoc C, mul_assoc C]
    exact (L.le_opNorm _).trans (mul_le_mul hL (Q.le_opNorm₂ x y) (norm_nonneg _) hc)
  obtain ⟨u,hu,he⟩ := PDEControl.KdV.QuadraticFlow.exists_quadratic_solution B (L z) hr hd
    ((mul_le_mul_of_nonneg_right hb hr).trans hs)
  refine ⟨u,hu,?_⟩
  change L z + -(L (Q u u)) = u at he
  rw [← sub_eq_add_neg, ← map_sub] at he
  exact eq_sub_iff_add_eq.mp ((congrArg K he.symm).trans (hK _))
end PDEControl.Duality
