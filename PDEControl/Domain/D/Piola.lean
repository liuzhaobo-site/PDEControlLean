/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.Motions

@[expose] public section

/-! Piola transform on the ambient space. All estimates are global. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS Set Filter MeasureTheory
open scoped ContDiff Topology
variable {d : ℕ} {D : Set (Space d)} {G f : Space d → Space d}

def piola (m : Motion D G) (f : Space d → Space d) (y : Space d) : Space d :=
  let x := m.e.symm y
  let A := differential G m.t x
  A.det⁻¹ • A (f x)

theorem piola_apply (m : Motion D G) (f : Space d → Space d) (x : Space d) :
    piola m f (m.e x) = (differential G m.t x).det⁻¹ • differential G m.t x (f x) := by
  simp [piola]

theorem piola_bound (m : Motion D G) (f : Space d → Space d) (y : Space d) :
    ‖piola m f y‖ ≤ 4 * ‖f (m.e.symm y)‖ := by
  let x := m.e.symm y
  let A := differential G m.t x
  have hd : 0 < A.det := m.det_pos x
  have hi : ‖A.det⁻¹‖ ≤ 2 := by
    rw [norm_inv,Real.norm_of_nonneg hd.le,inv_le_iff_one_le_mul₀ hd]
    linarith [(show (1:ℝ)/2 < A.det from (m.bound x).1)]
  change ‖A.det⁻¹ • A (f x)‖ ≤ 4 * ‖f x‖
  rw [norm_smul]
  calc
    _ ≤ 2 * (2 * ‖f x‖) := by
      apply mul_le_mul hi _ (norm_nonneg _) (by norm_num)
      exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right (m.bound x).2.2.le (norm_nonneg _))
    _ = _ := by ring

theorem paired_measurable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (A : E → E →L[ℝ] E) (f : E → E) (ha : Continuous A) (hf : Measurable f)
    (hd : ∀ x, (A x).det ≠ 0) :
    Measurable (fun y => (A y).det⁻¹ • A y (f y)) := by
  have hi : Continuous (fun y => (A y).det⁻¹) :=
    (ContinuousLinearMap.continuous_det.comp ha).inv₀ hd
  have he : Continuous (fun z : E × E => A z.1 z.2) :=
    (ha.comp continuous_fst).clm_apply continuous_snd
  have hm : Measurable (fun y => A y (f y)) :=
    he.measurable.comp (measurable_id.prodMk hf)
  exact hi.measurable.smul hm

theorem piola_measurable (m : Motion D G) (hg : ContDiff ℝ ∞ G) (hf : Measurable f) :
    Measurable (piola m f) := by
  let A (y : Space d) := differential G m.t (m.e.symm y)
  have hA : Continuous A := (differential_continuous hg).comp
    (continuous_const.prodMk m.e.symm.continuous)
  exact paired_measurable A (f ∘ m.e.symm) hA (hf.comp m.e.symm.continuous.measurable)
    (fun y => (m.det_pos _).ne')

theorem piola_support (m : Motion D G) {K : Set (Space d)}
    (hk : IsCompact K) (hf : Function.support f ⊆ K) :
    tsupport (piola m f) ⊆ m.e '' K := by
  apply closure_minimal _ (hk.image m.e.continuous).isClosed
  intro y hy
  refine ⟨m.e.symm y,hf ?_,m.e.apply_symm_apply _⟩
  intro hz
  exact hy (by simp [piola,hz])

end
end NoSlip.Push
