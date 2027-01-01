/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.NS.ClassicalSlice

@[expose] public section

/-! H¹₀ is defined independently here by the closure of compactly
supported smooth pairs in the product of the L² spaces. No solenoidality
is imposed on the approximating vector fields in this definition. -/
namespace NoSlip.NS
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
variable {d : ℕ} {D : Set (Space d)} {v : Field D} {q : Grad D}

def SmoothPair (v : Field D) (q : Grad D) : Prop :=
  ∃ f : Space d → Space d, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ D ∧
    (fun x => v x) =ᵐ[volume.restrict D] f ∧
    ∀ i : Fin d, (fun x => q i x) =ᵐ[volume.restrict D] fun x => fderiv ℝ f x (axis i)

def H10 (v : Field D) (q : Grad D) : Prop :=
  (v,q) ∈ closure {p : Field D × Grad D | SmoothPair p.1 p.2}

theorem SmoothPair.dirichlet (h : SmoothPair v q) : Dirichlet v q := by
  obtain ⟨f,hf,_,hs,he,hq⟩ := h
  intro φ hφ _ i
  have ht := classical_ibp isOpen_univ hf.contDiffOn hφ (subset_univ _) i
  simp only [setIntegral_univ] at ht
  have e1 : (∫ x in D, fderiv ℝ φ x (axis i) • v x) =
      ∫ x, fderiv ℝ φ x (axis i) • f x := by
    refine Eq.trans (b := ∫ x in D, fderiv ℝ φ x (axis i) • f x)
      (integral_congr_ae ?_) (setIntegral_eq_integral_of_forall_compl_eq_zero ?_)
    · filter_upwards [he] with x hx
      rw [hx]
    · intro x hx
      rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport f from fun h => hx (hs h)),smul_zero]
  have e2 : (∫ x in D, φ x • q i x) = ∫ x, φ x • fderiv ℝ f x (axis i) := by
    refine Eq.trans (b := ∫ x in D, φ x • fderiv ℝ f x (axis i))
      (integral_congr_ae ?_) (setIntegral_eq_integral_of_forall_compl_eq_zero ?_)
    · filter_upwards [hq i] with x hx
      rw [hx]
    · intro x hx
      have hz : x ∉ tsupport (fun y => fderiv ℝ f y (axis i)) :=
        fun h => hx (hs (tsupport_fderiv_apply_subset _ _ h))
      exact (congrArg (fun w => φ x • w) (image_eq_zero_of_notMem_tsupport hz)).trans (smul_zero _)
  rw [e1,e2]
  exact ht

theorem H10.dirichlet (h : H10 v q) : Dirichlet v q :=
  closure_minimal (fun _ hu => SmoothPair.dirichlet hu) (dirichlet_closed D) h

end
end NoSlip.NS
