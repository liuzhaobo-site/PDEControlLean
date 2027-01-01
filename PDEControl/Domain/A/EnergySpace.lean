/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.Poincare
public import PDEControl.Domain.NS.GraphUnique

@[expose] public section

/-! An isometric gradient realization of the energy space.
Every vector of the gradient subspace has a unique velocity in H. -/
namespace NoSlip.Form
noncomputable section
open NoSlip.NS Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
variable {d : ℕ} {D : Set (Space d)}

abbrev Columns (D : Set (Space d)) := PiLp 2 (fun _ : Fin d => NS.Field D)

def gradients (D : Set (Space d)) : Submodule ℝ (Columns D) where
  carrier := {g | ∃ v : State D, Dirichlet v.val (WithLp.ofLp g)}
  zero_mem' := ⟨0,dirichlet_zero D⟩
  add_mem' := by
    rintro g h ⟨v,hv⟩ ⟨w,hw⟩
    exact ⟨v+w,WeakJacobian.add hv hw⟩
  smul_mem' := by
    rintro c g ⟨v,hv⟩
    exact ⟨c • v,WeakJacobian.smul hv c⟩

abbrev Energy (D : Set (Space d)) := ↥(gradients D)

def deriv (x : Energy D) : Grad D := WithLp.ofLp x.val

theorem norm_energy (x : Energy D) : ‖x‖^2 = diss (deriv x) :=
  PiLp.norm_sq_eq_of_L2 _ x.val

def primitive (x : Energy D) : State D := x.property.choose

theorem primitive_graph (x : Energy D) : Dirichlet (primitive x).val (deriv x) :=
  x.property.choose_spec

def lift (v : State D) {q : Grad D} (h : Dirichlet v.val q) : Energy D :=
  ⟨WithLp.toLp 2 q,v,h⟩

@[simp] theorem deriv_lift (v : State D) {q : Grad D} (h : Dirichlet v.val q) :
    deriv (lift v h) = q := rfl

variable [NeZero d]

theorem primitive_unique (hd : Regular D) {v w : State D} {q : Grad D}
    (h : Dirichlet v.val q) (g : Dirichlet w.val q) : v = w := by
  obtain ⟨K,_,hK⟩ := poincare hd
  have hle := hK (v-w) (q-q) (WeakJacobian.sub h g)
  rw [sub_self,diss_zero,mul_zero] at hle
  apply sub_eq_zero.mp
  exact norm_eq_zero.mp (by nlinarith)

theorem primitive_lift (hd : Regular D) (v : State D) {q : Grad D} (h : Dirichlet v.val q) :
    primitive (lift v h) = v := primitive_unique hd (primitive_graph (lift v h)) h

def inclusionLinear (hd : Regular D) : Energy D →ₗ[ℝ] State D where
  toFun := primitive
  map_add' := fun x y => primitive_unique hd (primitive_graph (x+y))
    (WeakJacobian.add (primitive_graph x) (primitive_graph y))
  map_smul' := fun c x => primitive_unique hd (primitive_graph (c • x))
    (WeakJacobian.smul (primitive_graph x) c)

theorem primitive_bound (hd : Regular D) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : Energy D, ‖primitive x‖ ≤ K * ‖x‖ := by
  obtain ⟨K,hp,hK⟩ := poincare hd
  refine ⟨K,hp,?_⟩
  intro x
  have he := hK _ _ (primitive_graph x)
  rw [← norm_energy,← mul_pow] at he
  exact le_of_sq_le_sq he (by positivity)

def inclusion (hd : Regular D) : Energy D →L[ℝ] State D :=
  (inclusionLinear hd).mkContinuous (primitive_bound hd).choose (primitive_bound hd).choose_spec.2

theorem inclusion_graph (hd : Regular D) (x : Energy D) :
    Dirichlet (inclusion hd x).val (deriv x) := primitive_graph x

@[simp] theorem inclusion_lift (hd : Regular D) (v : State D) {q : Grad D} (h : Dirichlet v.val q) :
    inclusion hd (lift v h) = v := primitive_lift hd v h

theorem inclusion_injective (hd : Regular D) : Function.Injective (inclusion hd) := by
  intro x y h
  have he := (inclusion_graph hd x).sobolev.congr_value hd.isOpen
    (inclusion_graph hd y).sobolev (congrArg Subtype.val h)
  exact Subtype.ext (congrArg (WithLp.toLp 2) he)

theorem inclusion_range (hd : Regular D) : range (inclusion hd) = {v | ∃ e, V D v e} := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,_,inclusion_graph hd x,rfl⟩
  · rintro ⟨_,q,h,_⟩
    exact ⟨_,inclusion_lift hd v h⟩

theorem inclusion_dense (hd : Regular D) : DenseRange (inclusion hd) := by
  change Dense (range (inclusion hd))
  rw [inclusion_range]
  exact Push.dense_V_in_H hd

end
end NoSlip.Form
