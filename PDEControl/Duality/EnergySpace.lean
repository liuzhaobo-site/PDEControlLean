/- Modified by PDEControlLean. Includes adapted material. See NOTICE.md for attribution and changes. -/
module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory
variable {X H V Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {μ : Measure ℝ} (J : X →L[ℝ] Lp H 2 μ) (P : V →L[ℝ] H) (B : V →L[ℝ] Z)

/-- Reconstruction and boundary residuals for a trajectory and its L² auxiliary field. -/
def energyResidual : (X × Lp V 2 μ) →L[ℝ] (Lp H 2 μ × Lp Z 2 μ) :=
  let x := ContinuousLinearMap.fst ℝ X (Lp V 2 μ)
  let g := ContinuousLinearMap.snd ℝ X (Lp V 2 μ)
  ((J.comp x) - ((P.compLpL 2 μ).comp g)).prod ((B.compLpL 2 μ).comp g)

/-- The energy space consists of pairs satisfying both constraints. -/
def energySpace : Submodule ℝ (X × Lp V 2 μ) := (energyResidual J P B).ker

/-- The energy space is closed in the product norm. -/
theorem energy_closed : IsClosed (energySpace J P B : Set (X × Lp V 2 μ)) :=
  (energyResidual J P B).isClosed_ker

/-- Completeness of the constrained energy space. -/
theorem energy_complete [CompleteSpace X] [CompleteSpace V] :
    CompleteSpace (energySpace J P B) :=
  (energy_closed J P B).isComplete.completeSpace_coe

/-- Characterize energy pairs by reconstruction and zero trace almost everywhere. -/
theorem energy_iff (x : X) (g : Lp V 2 μ) :
    (x,g) ∈ energySpace J P B ↔ ∀ᵐ t ∂μ, J x t = P (g t) ∧ B (g t) = 0 := by
  have hp := P.coeFn_compLpL g
  have hb := B.coeFn_compLpL g
  have hz := Lp.coeFn_zero Z 2 μ
  change (J x - P.compLpL 2 μ g, B.compLpL 2 μ g) = (0,0) ↔ _
  rw [Prod.mk.injEq, sub_eq_zero]
  constructor
  · rintro ⟨hx,ht⟩
    rw [ht] at hb
    rw [hx]
    filter_upwards [hp,hb,hz] with t h₁ h₂ h₃
    exact ⟨h₁,h₂.symm.trans h₃⟩
  · intro ha
    constructor
    · apply Lp.ext
      filter_upwards [hp,ha] with t h e
      exact e.1.trans h.symm
    · apply Lp.ext
      filter_upwards [hb,hz,ha] with t h z e
      exact h.trans (e.2.trans z.symm)

/-- A strong limit of admissible pairs preserves the two almost everywhere constraints. -/
theorem energy_limit {x : X} {g : Lp V 2 μ} {z : ℕ → X × Lp V 2 μ}
    (hc : Filter.Tendsto z Filter.atTop (nhds (x,g)))
    (hz : ∀ n, ∀ᵐ t ∂μ, J (z n).1 t = P ((z n).2 t) ∧ B ((z n).2 t) = 0) :
    ∀ᵐ t ∂μ, J x t = P (g t) ∧ B (g t) = 0 :=
  (energy_iff J P B x g).mp ((energy_closed J P B).mem_of_tendsto hc
    (Filter.Eventually.of_forall fun n => (energy_iff J P B _ _).mpr (hz n)))

/-- Injectivity on the zero-trace subspace makes the auxiliary field unique. -/
theorem energy_field_unique (hi : Set.InjOn P (B.ker : Set V)) {x : X} {g h : Lp V 2 μ}
    (hg : (x,g) ∈ energySpace J P B) (hh : (x,h) ∈ energySpace J P B) : g = h := by
  apply Lp.ext
  filter_upwards [(energy_iff J P B _ _).mp hg, (energy_iff J P B _ _).mp hh] with t a b
  exact hi a.2 b.2 (a.1.symm.trans b.1)

end PDEControl.Duality
