/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.FiniteAtlas
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-! A finite smooth partition on a neighborhood of the entire wall.
The product term in the denominator avoids division by zero off the
cover, without changing the weights on the covered cores. -/
namespace NoSlip.Charts
noncomputable section
open NoSlip.NS Set
open scoped ContDiff
variable {d : ℕ} {D : Set (Space d)} (s : Finset (Patch D))

def mass (x : Space d) :=
  (∑ p ∈ s, p.bump x) + ∏ p ∈ s, (1 - p.bump x)

theorem mass_pos (x : Space d) : 0 < mass s x := by
  have h : ∀ p ∈ s, 0 ≤ p.bump x := fun p _ => p.bump.nonneg
  have hp : 0 ≤ ∏ p ∈ s, (1-p.bump x) :=
    Finset.prod_nonneg (fun p _ => sub_nonneg.mpr p.bump.le_one)
  unfold mass
  by_cases he : ∃ p ∈ s, 0 < p.bump x
  · exact add_pos_of_pos_of_nonneg (Finset.sum_pos' h he) hp
  · have hz (p : Patch D) (hps : p ∈ s) : p.bump x = 0 :=
      le_antisymm (le_of_not_gt fun ht => he ⟨p,hps,ht⟩) (h p hps)
    rw [Finset.sum_eq_zero hz,Finset.prod_eq_one (fun p hp => by rw [hz p hp,sub_zero])]
    exact by simp

theorem mass_smooth : ContDiff ℝ ∞ (mass s) := by
  apply ContDiff.add
  · exact ContDiff.sum (fun p _ => p.bump.contDiff)
  · exact contDiff_prod (fun p _ => contDiff_const.sub p.bump.contDiff)

def weight (p : Patch D) (x : Space d) := p.bump x * (mass s x)⁻¹

theorem weight_smooth (p : Patch D) : ContDiff ℝ ∞ (weight s p) :=
  p.bump.contDiff.mul ((mass_smooth s).inv (fun x => (mass_pos s x).ne'))

theorem weight_nonneg (p : Patch D) (x : Space d) : 0 ≤ weight s p x :=
  mul_nonneg p.bump.nonneg (inv_nonneg.mpr (mass_pos s x).le)

theorem weight_support (p : Patch D) : tsupport (weight s p) ⊆ p.c.e.source :=
  (tsupport_mul_subset_left (f := p.bump) (g := fun x => (mass s x)⁻¹)).trans p.withinChart

theorem weight_compact (p : Patch D) : HasCompactSupport (weight s p) :=
  p.bump.hasCompactSupport.mul_right

theorem weight_sum {x : Space d} (hx : x ∈ zone s) :
    ∑ p ∈ s, weight s p x = 1 := by
  obtain ⟨p,hp,hx'⟩ := mem_iUnion₂.mp hx
  have hz : (∏ q ∈ s, (1-q.bump x)) = 0 :=
    Finset.prod_eq_zero hp (by rw [p.one_on_core x hx',sub_self])
  have he : mass s x = ∑ p ∈ s, p.bump x := by rw [mass,hz,add_zero]
  unfold weight
  rw [← Finset.sum_mul,← he,mul_inv_cancel₀ (mass_pos s x).ne']

end
end NoSlip.Charts
