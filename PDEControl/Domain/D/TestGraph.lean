/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.CorePair
public import PDEControl.Domain.D.ZeroExtension
public import PDEControl.Domain.D.WholeWeak

@[expose] public section

/-! Every smooth solenoidal test belongs to the actual Dirichlet graph
and satisfies the global gradient orthogonality defining H. -/
namespace NoSlip.NS.Test
noncomputable section
open Set Filter MeasureTheory NoSlip.Push
open scoped ContDiff
variable {d : ℕ} {D : Set (Space d)}

def value (a : Test D) : NS.Field D :=
  (a.smooth.continuous.memLp_of_hasCompactSupport (p := 2)
    (μ := volume.restrict D) a.compact).toLp _

theorem value_ae (a : Test D) : (fun x => a.value x) =ᵐ[volume.restrict D] a.field :=
  (a.smooth.continuous.memLp_of_hasCompactSupport (p := 2)
    (μ := volume.restrict D) a.compact).coeFn_toLp

def column (a : Test D) (i : Fin d) (x : Space d) := fderiv ℝ a.field x (axis i)

theorem column_supp (a : Test D) (i : Fin d) : tsupport (a.column i) ⊆ tsupport a.field :=
  tsupport_fderiv_apply_subset _ _

theorem column_mem (a : Test D) (i : Fin d) : MemLp (a.column i) 2 (volume.restrict D) := by
  have hc : Continuous (a.column i) :=
    (a.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  exact hc.memLp_of_hasCompactSupport
    (a.compact.isCompact.of_isClosed_subset (isClosed_tsupport _) (a.column_supp i))

def gradient (a : Test D) : Grad D := fun i => (a.column_mem i).toLp _

theorem gradient_ae (a : Test D) (i : Fin d) :
    (fun x => a.gradient i x) =ᵐ[volume.restrict D] a.column i := (a.column_mem i).coeFn_toLp

theorem smoothPair (a : Test D) : SmoothPair a.value a.gradient :=
  ⟨a.field,a.smooth,a.compact,a.inside,a.value_ae,a.gradient_ae⟩

theorem graph (a : Test D) : Dirichlet a.value a.gradient := a.smoothPair.dirichlet

theorem value_sol (a : Test D) : a.value ∈ sol D := by
  have hw : Weak univ a.field := by
    apply weak_of_pointwise a.smooth
    intro x
    by_cases hx : x ∈ D
    · exact a.solenoidal x hx
    have hz (i : Fin d) : fderiv ℝ a.field x (axis i) = 0 := by
      change a.column i x = 0
      exact image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (a.column i) from fun h => hx (a.inside (a.column_supp i h)))
    simp [divergence,hz]
  apply (weak_iff a.value_ae).mp
  intro φ hφ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)]
  · simpa only [setIntegral_univ] using hw φ hφ
  · rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport a.field from fun h => hx (a.inside h)),map_zero]

theorem in_V (a : Test D) : V D ⟨a.value,a.value_sol⟩ (diss a.gradient) := ⟨_,a.graph,rfl⟩

end
end NoSlip.NS.Test
