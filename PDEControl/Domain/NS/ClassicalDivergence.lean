/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.NS.ClassicalSlice
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-! A smooth spatial representative of a weakly solenoidal velocity is
pointwise divergence-free throughout the open set. -/
namespace NoSlip.NS
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {D : Set (Space d)} {f : Space d → Space d} {v : Field D}

theorem divergence_continuous (hd : IsOpen D) (hf : ContDiffOn ℝ ∞ f D) :
    ContinuousOn (divergence f) D := by
  unfold divergence
  apply continuousOn_finsetSum
  intro i _
  exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hd (by simp)).clm_apply continuousOn_const)

theorem weak_divergence_test (hd : IsOpen D) (hf : ContDiffOn ℝ ∞ f D)
    {φ : Space d → ℝ} (hφ : ScalarTest φ) (hs : tsupport φ ⊆ D) :
    (∫ x in D, ⟪grad φ x, f x⟫) = - ∫ x in D, φ x • divergence f x := by
  let A (i : Fin d) (x : Space d) := fderiv ℝ φ x (axis i) * f x i
  let B (i : Fin d) (x : Space d) := φ x * (fderiv ℝ f x (axis i)) i
  have hw : Weight φ := ⟨hφ.1.continuous,hφ.2⟩
  have hj (i : Fin d) := weight_integrable_open hf.continuousOn (hφ.partialWeight i)
    ((tsupport_fderiv_apply_subset ℝ (f := φ) (axis i)).trans hs)
  have hk (i : Fin d) := weight_integrable_open
    ((hf.continuousOn_fderiv_of_isOpen hd (by simp)).clm_apply
      (continuousOn_const (c := axis i))) hw hs
  let P (i : Fin d) := PiLp.proj 2 (fun _ : Fin d => ℝ) (𝕜 := ℝ) i
  have ha (i : Fin d) : IntegrableOn (A i) D volume :=
    (P i).integrable_comp (hj i).integrableOn
  have hb (i : Fin d) : IntegrableOn (B i) D volume :=
    (P i).integrable_comp (hk i).integrableOn
  have h (i : Fin d) : (∫ x in D, A i x) = - ∫ x in D, B i x := by
    have e := congrArg (P i) (classical_ibp hd hf hφ hs i)
    rw [map_neg, ← (P i).integral_comp_comm (hj i).integrableOn,
      ← (P i).integral_comp_comm (hk i).integrableOn] at e
    exact e
  have h1 (x : Space d) : ⟪grad φ x,f x⟫ = ∑ i, A i x := by
    rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,Pi.star_apply,star_trivial]
    rfl
  have h2 (x : Space d) : φ x • divergence f x = ∑ i, B i x := by
    simp only [divergence,smul_eq_mul,Finset.mul_sum,B]
  simp only [h1,h2]
  rw [integral_finsetSum _ (fun i _ => ha i),integral_finsetSum _ (fun i _ => hb i)]
  simp only [h,Finset.sum_neg_distrib]

theorem classical_solenoidal (hd : IsOpen D) (hf : ContDiffOn ℝ ∞ f D)
    (hv : v ∈ sol D) (he : (fun x => v x) =ᵐ[volume.restrict D] f) :
    ∀ x ∈ D, divergence f x = 0 := by
  have hc := divergence_continuous hd hf
  have hl : LocallyIntegrableOn (divergence f) D (volume.restrict D) :=
    hc.locallyIntegrableOn hd.measurableSet
  have hz : ∀ᵐ x ∂volume.restrict D, x ∈ D → divergence f x = 0 := by
    refine hd.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl ?_
    intro φ hφ hcomp hs
    have hp : ScalarTest φ := ⟨hφ,hcomp⟩
    have e : (∫ x in D, ⟪grad φ x,f x⟫) = 0 := by
      rw [← (weak_normal_iff v).mp hv φ hp]
      apply integral_congr_ae
      filter_upwards [he] with x hx
      exact congrArg (fun y => ⟪grad φ x,y⟫) hx.symm
    rw [weak_divergence_test hd hf hp hs] at e
    exact neg_eq_zero.mp e
  have he' : divergence f =ᵐ[volume.restrict D] fun _ => 0 := by
    filter_upwards [hz,ae_restrict_mem hd.measurableSet] with x hx hm
    exact hx hm
  exact fun _ hx => Measure.eqOn_open_of_ae_eq he' hd hc continuousOn_const hx

end
end NoSlip.NS
