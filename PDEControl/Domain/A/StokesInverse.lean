/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.EnergyComplete

@[expose] public section

/-! The graph is stated without spectral coordinates, auxiliary
parameters or a choice of representative. It determines both input and output. -/
namespace NoSlip.Form
noncomputable section
open NoSlip.NS Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
variable {d : ℕ} {D : Set (Space d)}

def Stokes (u f : State D) : Prop :=
  ∃ q : Grad D, Dirichlet u.val q ∧
    ∀ (v : State D) (r : Grad D), Dirichlet v.val r → (∑ i, ⟪q i,r i⟫) = ⟪f,v⟫

variable [NeZero d]

def inverse (hd : Regular D) : State D →L[ℝ] State D :=
  (inclusion hd).comp (solve hd)

theorem inverse_pair (hd : Regular D) (f g : State D) :
    ⟪f,inverse hd g⟫ = ⟪solve hd f,solve hd g⟫ := (solve_test hd f (solve hd g)).symm

theorem inverse_symmetric (hd : Regular D) : (inverse hd).IsSymmetric := by
  intro f g
  change ⟪inverse hd f,g⟫ = ⟪f,inverse hd g⟫
  rw [real_inner_comm,inverse_pair,inverse_pair,real_inner_comm]

theorem inverse_nonneg (hd : Regular D) (f : State D) : 0 ≤ ⟪inverse hd f,f⟫ := by
  rw [real_inner_comm,inverse_pair,real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem inverse_injective (hd : Regular D) : Function.Injective (inverse hd) :=
  (inclusion_injective hd).comp (solve_injective hd)

theorem Stokes.of_inverse (hd : Regular D) (f : State D) : Stokes (inverse hd f) f := by
  refine ⟨_,inclusion_graph hd (solve hd f),?_⟩
  intro v r hr
  have he := solve_test hd f (lift v hr)
  rw [inclusion_lift] at he
  exact he

theorem stokes_iff (hd : Regular D) (u f : State D) : Stokes u f ↔ inverse hd f = u := by
  constructor
  · rintro ⟨q,hq,h⟩
    have he : lift u hq = solve hd f :=
      solve_unique hd f _ (fun x => h _ _ (inclusion_graph hd x))
    rw [inverse,ContinuousLinearMap.comp_apply,← he,inclusion_lift]
  · rintro rfl
    exact Stokes.of_inverse hd f

theorem Stokes.single (hd : Regular D) {u f g : State D} (hf : Stokes u f) (hg : Stokes u g) :
    f = g := inverse_injective hd (((stokes_iff hd u f).mp hf).trans ((stokes_iff hd u g).mp hg).symm)

omit [NeZero d] in
theorem Stokes.dissipation (hd : Regular D) {u f : State D} (h : Stokes u f)
    {q : Grad D} (hq : Dirichlet u.val q) : ⟪f,u⟫ = diss q := by
  obtain ⟨r,hr,h⟩ := h
  rw [← h u q hq,hr.unique hd.isOpen hq]
  simp only [real_inner_self_eq_norm_sq,diss]

end
end NoSlip.Form
