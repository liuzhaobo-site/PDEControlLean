/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.NS.Space

@[expose] public section

/-! Sobolev membership by integration by parts. Testing against ambient compact
    smooth functions imposes the zero-extension derivative condition. Testing
    only against functions with support inside D gives the free-trace graph. -/
namespace NoSlip.NS
open Set Filter MeasureTheory
noncomputable section
variable {d : ℕ} {D : Set (Space d)}

def WeakJacobian (v : Field D) (q : Grad D) (tests : (Space d → ℝ) → Prop) : Prop :=
  ∀ φ, ScalarTest φ → tests φ → ∀ i : Fin d,
    (∫ x in D, fderiv ℝ φ x (axis i) • v x) = - ∫ x in D, φ x • q i x

def Dirichlet (v : Field D) (q : Grad D) : Prop := WeakJacobian v q (fun _ => True)

def Sobolev (v : Field D) (q : Grad D) : Prop := WeakJacobian v q (fun φ => tsupport φ ⊆ D)

theorem Dirichlet.sobolev {v : Field D} {q : Grad D} (h : Dirichlet v q) : Sobolev v q :=
  fun φ hp _ => h φ hp trivial

def diss (q : Grad D) : ℝ := ∑ i, ‖q i‖^2

theorem diss_nonneg (q : Grad D) : 0 ≤ diss q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem diss_zero (D : Set (Space d)) : diss (0 : Grad D) = 0 := by simp [diss]

theorem dirichlet_zero (D : Set (Space d)) : Dirichlet (0 : Field D) 0 := by
  intro φ _ _ i
  have hz (f : Space d → ℝ) : (∫ x in D, f x • (0 : Field D) x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero (Space d) 2 (volume.restrict D)] with x hx
    simp only [hx, Pi.zero_apply, smul_zero]
  rw [hz, show (0 : Grad D) i = (0 : Field D) by rfl, hz, neg_zero]

/-- The energy of the distributional derivative is the quantity sampled in §2. -/
def V (D : Set (Space d)) (v : State D) (e : ℝ) : Prop :=
  ∃ q : Grad D, Dirichlet v.val q ∧ diss q = e

theorem V.nonneg {v : State D} {e : ℝ} (h : V D v e) : 0 ≤ e := by
  obtain ⟨q,_,rfl⟩ := h
  exact diss_nonneg q

end
end NoSlip.NS
