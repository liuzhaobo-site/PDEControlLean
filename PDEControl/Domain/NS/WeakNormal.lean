/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.NS.Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

/-! Eliminate the membership and integrability side conditions for ambient tests. -/
namespace NoSlip.NS
open Set MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ} {D : Set (Space d)}

theorem ScalarTest.grad_memLp {φ : Space d → ℝ} (hφ : ScalarTest φ) (D : Set (Space d)) :
    MemLp (grad φ) 2 (volume.restrict D) := by
  let T : (Space d →L[ℝ] ℝ) → Space d :=
    fun L => WithLp.toLp 2 (fun i : Fin d => L (axis i))
  have hc : Continuous (grad φ) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    apply continuous_pi
    intro i
    exact (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hz : T 0 = 0 := by ext i; rfl
  have hs : HasCompactSupport (grad φ) := (hφ.2.fderiv ℝ).comp_left hz
  exact hc.memLp_of_hasCompactSupport hs

theorem weak_normal_iff (v : Field D) : v ∈ sol D ↔
    ∀ φ : Space d → ℝ, ScalarTest φ → ∫ x in D, ⟪grad φ x, v x⟫ = 0 := by
  constructor
  · exact fun h φ hp => zero_extended_divergence (D := D) ⟨v,h⟩ hp (hp.grad_memLp D)
  intro h
  have hg : ∀ g ∈ gradTests D, ⟪v,g⟫ = 0 := by
    rintro g ⟨φ,hφ,he⟩
    rw [real_inner_comm, L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) (h φ hφ)
    filter_upwards [he] with x hx
    rw [hx]
  rw [sol, Submodule.mem_orthogonal']
  intro g hmem
  unfold potential at hmem
  induction hmem using Submodule.span_induction with
  | mem x hx => exact hg x hx
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]

theorem ambient_grad_killed {φ : Space d → ℝ} (hφ : ScalarTest φ) :
    leray D ((hφ.grad_memLp D).toLp _) = 0 :=
  leray_grad ⟨φ,hφ,(hφ.grad_memLp D).coeFn_toLp⟩

end NoSlip.NS
