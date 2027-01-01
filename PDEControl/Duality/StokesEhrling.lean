module
public import PDEControl.Duality.CompactRows
public import PDEControl.Domain.D.D42_BochnerEhrling

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open NoSlip.NS NoSlip.Form MeasureTheory Set
open scoped RealInnerProductSpace
variable {d : ℕ} [NeZero d] {D : Set (Space d)}

theorem stokes_ehrling (hd : Regular D) (s : Spectrum D) (ε : ℝ) (he : 0 < ε) :
    ∃ F : Finset (s.Index × ℕ), ∀ u : Energy D,
      ‖inclusion hd u‖ ^ 2 ≤ ε * ‖u‖ ^ 2 +
        ∑ p ∈ F, (p.2 : ℝ) * ‖⟪s.basis p.1, inclusion hd u⟫‖ ^ 2 := by
  apply NoSlip.D.d3_ehrling_finite (inclusion hd) (compact_ball (compact_inclusion hd) 1)
    (fun i => innerSL ℝ (s.basis i)) _ ε he
  intro x hx
  by_contra! h
  apply hx
  apply eq_of_coeff s.basis
  intro i
  rw [inner_zero_right]
  exact h i

theorem stokes_ehrling_L2 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (hd : Regular D) (s : Spectrum D) (ε : ℝ) (he : 0 < ε) :
    ∃ F : Finset (s.Index × ℕ), ∀ f : Lp (Energy D) 2 μ,
      ‖(inclusion hd).compLp f‖ ^ 2 ≤ ε * ‖f‖ ^ 2 +
        ∑ p ∈ F, (p.2 : ℝ) * ‖(innerSL ℝ (s.basis p.1)).compLp ((inclusion hd).compLp f)‖ ^ 2 := by
  obtain ⟨F, hF⟩ := stokes_ehrling hd s ε he
  exact ⟨F, NoSlip.D.d3_integrate_finite_tests μ (inclusion hd)
    (fun i => innerSL ℝ (s.basis i)) ε F hF⟩

end PDEControl.Duality
