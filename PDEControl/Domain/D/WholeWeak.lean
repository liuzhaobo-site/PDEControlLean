/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.NS.ClassicalDivergence
public import PDEControl.Domain.D.WholeMollifier

@[expose] public section

/-! A whole-space smooth solenoidal approximation can be pushed into D,
provided its support fits the inverse image. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {f : Space d → Space d}

theorem weak_of_pointwise (hf : ContDiff ℝ ∞ f) (hdiv : ∀ x, divergence f x = 0) :
    Weak univ f := by
  intro φ hφ
  have h := weak_divergence_test isOpen_univ hf.contDiffOn hφ (subset_univ _)
  simp only [grad_action,hdiv,smul_zero,integral_zero,neg_zero] at h
  exact h

theorem pointwise_of_weak (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hw : Weak univ f) :
    ∀ x, divergence f x = 0 := by
  have hm : MemLp f 2 (volume.restrict univ) := hf.continuous.memLp_of_hasCompactSupport hc
  have hs : hm.toLp f ∈ sol univ := (weak_iff hm.coeFn_toLp).mp hw
  exact fun x => classical_solenoidal isOpen_univ hf.contDiffOn hs hm.coeFn_toLp x (mem_univ _)

theorem regularize_smooth (hf : MemLp f 2 volume) (n : ℕ) :
    ContDiff ℝ ∞ (regularize f n) :=
  smoothBy_smooth (bump_test d n) (hf.locallyIntegrable (by norm_num))

theorem regularize_weak (hf : MemLp f 2 volume) (hw : Weak univ f) (n : ℕ) :
    Weak univ (regularize f n) :=
  weak_of_pointwise (regularize_smooth hf n)
    (smoothBy_sol (bump_test d n) (hf.locallyIntegrable (by norm_num)) hw)

end
end NoSlip.Push
