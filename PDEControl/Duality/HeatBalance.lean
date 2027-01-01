module
public import PDEControl.Duality.HeatGraph
public import PDEControl.Duality.HeatModes

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Set Real Filter Papers.arxiv_2008_02094 PDEControl.NS.Cutoff
open scoped Topology RealInnerProductSpace
variable {T : ℝ} {x : HeatState} {y f g : ℝ → HeatState}

/-- Integrated energy solution, tested against all Dirichlet Sobolev functions. -/
def RodWeak (T : ℝ) (x : HeatState) (f y : ℝ → HeatState) : Prop :=
  IntegrableOn f (Ioc 0 T) volume ∧ ContinuousOn y (Icc 0 T) ∧ y 0 = x ∧ ∃ g : ℝ → HeatState,
    MemLp g 2 (volume.restrict (Ioc 0 T)) ∧
    (∀ᵐ s ∂volume.restrict (Ioc 0 T), RodGradient (y s) (g s)) ∧
    ∀ v w, RodGradient v w → ∀ t ∈ Icc 0 T,
      ⟪v,y t - x - ∫ s in Ioc 0 t, f s⟫ + ⟪w,∫ s in Ioc 0 t, g s⟫ = 0

/-- Extend an identity from individual modes to the full Sobolev test space. -/
theorem rod_density (a b : HeatState) (h : ∀ n, ⟪sineBasis n,a⟫ +
    ⟪rodFreq n • rodCos n,b⟫ = 0) (v w : HeatState) (hv : RodGradient v w) :
    ⟪v,a⟫ + ⟪w,b⟫ = 0 := by
  have hs := ((rod_state_sum v).mapL (innerSL ℝ a)).add
    ((rod_test_sum hv).mapL (innerSL ℝ b))
  simp only [innerSL_apply_apply,inner_smul_right] at hs
  rw [real_inner_comm a,real_inner_comm b]
  apply hs.unique
  convert (hasSum_zero (α := ℝ) (β := ℕ)) using 1
  funext n
  have e := h n
  rw [real_inner_smul_left,real_inner_comm a,real_inner_comm b] at e
  linear_combination ⟪sineBasis n,v⟫ * e

/-- Bochner balance is the time primitive of the scalar variational equation. -/
theorem rod_balance (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (hg : MemLp g 2 (volume.restrict (Ioc 0 T))) (v w : HeatState) {t : ℝ}
    (hm : t ∈ Icc 0 T) :
    (⟪v,y t - x - ∫ s in Ioc 0 t, f s⟫ + ⟪w,∫ s in Ioc 0 t, g s⟫ = 0) ↔
    ⟪v,y t⟫ = ⟪v,x⟫ + ∫ s in (0:ℝ)..t, (⟪v,f s⟫ - ⟪w,g s⟫) := by
  have hi {z : ℝ → HeatState} (hz : MemLp z 2 (volume.restrict (Ioc 0 T))) :
      IntegrableOn z (Ioc 0 t) :=
    (show IntegrableOn z (Ioc 0 T) volume from hz.integrable one_le_two).mono_set
      (Ioc_subset_Ioc_right hm.2)
  rw [intervalIntegral.integral_of_le hm.1,integral_sub ((hi hf).const_inner (𝕜 := ℝ) v)
    ((hi hg).const_inner (𝕜 := ℝ) w),integral_inner (hi hf),integral_inner (hi hg),
    inner_sub_right,inner_sub_right]
  constructor <;> intro e <;> linarith

/-- A Sobolev solution satisfies the mode balance with its actual weak derivative. -/
theorem rod_modal_balance (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (hg : MemLp g 2 (volume.restrict (Ioc 0 T)))
    (hy : ∀ᵐ s ∂volume.restrict (Ioc 0 T), RodGradient (y s) (g s))
    (n : ℕ) {t : ℝ} (hm : t ∈ Icc 0 T) :
    (⟪sineBasis n,y t - x - ∫ s in Ioc 0 t, f s⟫ +
      ⟪rodFreq n • rodCos n,∫ s in Ioc 0 t, g s⟫ = 0) ↔
    ⟪sineBasis n,y t⟫ = ⟪sineBasis n,x⟫ + ∫ s in (0:ℝ)..t,
      (⟪sineBasis n,f s⟫ - heatRate n * ⟪sineBasis n,y s⟫) := by
  rw [rod_balance hf hg _ _ hm]
  apply iff_of_eq
  congr 2
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hm.1]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hm.2) hy] with s hs
  rw [real_inner_smul_left,rod_coeff hs,← mul_assoc,← sq]
  rfl

end PDEControl.Duality
