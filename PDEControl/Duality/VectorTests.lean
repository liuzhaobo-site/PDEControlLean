module
public import PDEControl.Duality.Gelfand
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open PDEControl.KdV MeasureTheory Set TauCeti
open scoped RealInnerProductSpace
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}

/-- Under L² integrability, scalar distributional tests against every vector are
equivalent to the vector distributional derivative in the strong dual. -/
theorem dual_tests_iff {y d : ℝ → StrongDual ℝ V}
    (hy : MemLp y 2 (intervalMeasure T)) (hd : MemLp d 2 (intervalMeasure T)) :
    (∀ v, HasIntervalWeakDeriv T (fun t => y t v) (fun t => d t v)) ↔
      HasWeakLineDerivOn volume (intervalOpen T) y d 1 := by
  have hy' : LocallyIntegrableOn y (intervalOpen T) volume :=
    (show IntegrableOn y (Ioo 0 T) volume from hy.integrable one_le_two).locallyIntegrableOn
  have hd' : LocallyIntegrableOn d (intervalOpen T) volume :=
    (show IntegrableOn d (Ioo 0 T) volume from hd.integrable one_le_two).locallyIntegrableOn
  have pair (φ : SmoothInput T) (v : V) :
      ((∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • y t) v =
        (-(∫ t, φ t • d t)) v) ↔
      (∫ t, deriv φ t * y t v ∂intervalMeasure T) =
        -(∫ t, φ t * d t v ∂intervalMeasure T) := by
    rw [ContinuousLinearMap.integral_apply
      (integrable_lineDeriv_smul_of_locallyIntegrableOn hy' φ 1),
      show ∀ f : StrongDual ℝ V, (-f) v = -(f v) from fun _ => rfl, ContinuousLinearMap.integral_apply (φ.integrable_smul hd')]
    have X := setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
      (μ := volume) (w := fun t => y t v) φ (1 : ℝ)
    have Y := setIntegral_smul_eq_integral_smul (μ := volume) (w := fun t => d t v) φ
    simp only [lineDeriv_one, smul_eq_mul, show ∀ (r : ℝ) (f : StrongDual ℝ V), (r • f) v = r * f v from fun _ _ => rfl] at X Y ⊢
    rw [← X, ← Y]
    rfl
  rw [hasWeakLineDerivOn_iff_testFunction]
  constructor
  · intro h
    refine ⟨inferInstance, hy', hd', fun φ => ?_⟩
    ext v
    exact (pair φ v).mpr (h v φ)
  · intro h v φ
    exact (pair φ v).mp (congrArg (fun f : StrongDual ℝ V => f v) (h.2.2.2 φ))

/-- The scalar energy evolution criterion supplies exactly the vector time derivative
needed in both Lions–Magenes and Aubin–Lions. -/
theorem energy_vector_tests {G : GelfandTriple V H} {u : ℝ → V} {d : ℝ → StrongDual ℝ V}
    (h : EnergyEvolution G T u d) :
    HasWeakLineDerivOn volume (intervalOpen T) (fun t => G.J.gelfandDual (G.J (u t))) d 1 := by
  apply (dual_tests_iff (G.J.gelfandDual.comp_memLp' (G.J.comp_memLp' h.1)) h.2.1).mp
  intro v
  simp only [Function.comp_apply, ContinuousLinearMap.gelfandDual_apply]
  exact h.2.2 v

end PDEControl.Duality
