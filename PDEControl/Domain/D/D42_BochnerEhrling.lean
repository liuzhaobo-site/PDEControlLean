/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.Domain.D.D41_EhrlingFinite
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace NoSlip.D

open MeasureTheory Filter Set
open scoped ENNReal BigOperators

/-- Bochner squared norm identity via the actual L² inner product. -/
theorem d3_L2_norm_sq_integral {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure X) (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := by
  calc
    ‖f‖ ^ 2 = inner ℝ f f := (real_inner_self_eq_norm_sq f).symm
    _ = ∫ t, inner ℝ (f t) (f t) ∂μ := L2.inner_def f f
    _ = _ := by simp only [real_inner_self_eq_norm_sq]

theorem d3_L2_sq_integrable {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) (f : Lp E 2 μ) :
    Integrable (fun t => ‖f t‖ ^ 2) μ := by
  exact (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)

/-- Composition with a continuous linear map commutes with subtraction in the quotient. -/
theorem d3_compLp_sub {X E G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X) (L : E →L[ℝ] G) (f g : Lp E 2 μ) :
    L.compLp (f - g) = L.compLp f - L.compLp g := by
  exact (L.compLpₗ 2 μ).map_sub f g

/-- Integrate a pointwise finite-test bound in the genuine Bochner L² quotient.
Every scalar integrand is proved integrable; representative changes are a.e. -/
theorem d3_integrate_finite_tests {X V H ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure X) (i : V →L[ℝ] H) (ℓ : ι → H →L[ℝ] ℝ)
    (ε : ℝ) (F : Finset (ι × ℕ))
    (hF : ∀ v : V, ‖i v‖ ^ 2 ≤ ε * ‖v‖ ^ 2 +
        ∑ p ∈ F, (p.2 : ℝ) * ‖ℓ p.1 (i v)‖ ^ 2)
    (f : Lp V 2 μ) :
    ‖i.compLp f‖ ^ 2 ≤ ε * ‖f‖ ^ 2 +
        ∑ p ∈ F, (p.2 : ℝ) * ‖(ℓ p.1).compLp (i.compLp f)‖ ^ 2 := by
  classical
  let J : Lp H 2 μ := i.compLp f
  let q : ι × ℕ → Lp ℝ 2 μ := fun p => (ℓ p.1).compLp J
  have hq (p : ι × ℕ) :
      (fun t => ‖q p t‖ ^ 2) =ᵐ[μ] (fun t => ‖ℓ p.1 (J t)‖ ^ 2) := by
    filter_upwards [(ℓ p.1).coeFn_compLp J] with t ht
    change ‖(ℓ p.1).compLp J t‖ ^ 2 = ‖ℓ p.1 (J t)‖ ^ 2
    rw [ht]
  have hterm (p : ι × ℕ) : Integrable (fun t => ‖ℓ p.1 (J t)‖ ^ 2) μ :=
    (integrable_congr (hq p)).mp (d3_L2_sq_integrable μ (q p))
  have hi₁ : Integrable (fun t => ε * ‖f t‖ ^ 2) μ :=
    (d3_L2_sq_integrable μ f).const_mul ε
  have hi₂ : Integrable (fun t => ∑ p ∈ F, (p.2 : ℝ) * ‖ℓ p.1 (J t)‖ ^ 2) μ :=
    integrable_finsetSum F (fun p _ => (hterm p).const_mul (p.2 : ℝ))
  have hm : (∫ t, ‖J t‖ ^ 2 ∂μ) ≤
      ∫ t, ε * ‖f t‖ ^ 2 + ∑ p ∈ F, (p.2 : ℝ) * ‖ℓ p.1 (J t)‖ ^ 2 ∂μ := by
    apply integral_mono_ae (d3_L2_sq_integrable μ J) (hi₁.add hi₂)
    filter_upwards [i.coeFn_compLp f] with t ht
    change ‖J t‖ ^ 2 ≤ ε * ‖f t‖ ^ 2 + ∑ p ∈ F, (p.2 : ℝ) * ‖ℓ p.1 (J t)‖ ^ 2
    have ht' : J t = i (f t) := ht
    rw [ht']
    exact hF (f t)
  have hs : (∫ t, ∑ p ∈ F, (p.2 : ℝ) * ‖ℓ p.1 (J t)‖ ^ 2 ∂μ) =
      ∑ p ∈ F, (p.2 : ℝ) * ‖q p‖ ^ 2 := by
    rw [integral_finsetSum F (fun p _ => (hterm p).const_mul (p.2 : ℝ))]
    apply Finset.sum_congr rfl
    intro p hp
    rw [integral_const_mul, d3_L2_norm_sq_integral μ (q p)]
    rw [integral_congr_ae (hq p)]
  change ‖J‖ ^ 2 ≤ ε * ‖f‖ ^ 2 + ∑ p ∈ F, (p.2 : ℝ) * ‖q p‖ ^ 2
  calc
    ‖J‖ ^ 2 = ∫ t, ‖J t‖ ^ 2 ∂μ := d3_L2_norm_sq_integral μ J
    _ ≤ _ := hm
    _ = _ := by rw [integral_add hi₁ hi₂, integral_const_mul, hs,
      d3_L2_norm_sq_integral μ f]

/-- The finite set of tests depends only on ε and the spatial embedding, not on time. -/
theorem d3_ehrling_L2 {X V H ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure X) (i : V →L[ℝ] H)
    (hc : IsCompact (closure (i '' Metric.closedBall (0 : V) 1)))
    (ℓ : ι → H →L[ℝ] ℝ)
    (hsep : ∀ x : H, x ≠ 0 → ∃ j, ℓ j x ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset (ι × ℕ), ∀ f : Lp V 2 μ,
      ‖i.compLp f‖ ^ 2 ≤ ε * ‖f‖ ^ 2 +
        ∑ p ∈ F, (p.2 : ℝ) * ‖(ℓ p.1).compLp (i.compLp f)‖ ^ 2 := by
  obtain ⟨F, hF⟩ := d3_ehrling_finite i hc ℓ hsep ε hε
  exact ⟨F, d3_integrate_finite_tests μ i ℓ ε F hF⟩

end NoSlip.D
