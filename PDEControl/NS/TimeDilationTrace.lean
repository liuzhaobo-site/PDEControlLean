/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

open Filter Set
open scoped ContDiff Topology

@[expose] public section
namespace PDEControl.NS.TimeDilationTrace

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The continuous linear equivalence given by multiplication on the right by `c`. -/
noncomputable def scalarDilation (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)

@[simp] private theorem scalarDilation_apply (c : ℝ) (hc : c ≠ 0) (x : ℝ) :
    scalarDilation c hc x = x * c := by
  simp [scalarDilation]

/-- Dilation of the independent variable transports all within-derivatives, even when the
function itself has no differentiability. -/
theorem iteratedDerivWithin_comp_mul_right
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {c x : ℝ} (hc : c ≠ 0) (hx : x * c ∈ s)
    (f : ℝ → V) (k : ℕ) :
    iteratedDerivWithin k (fun y : ℝ => f (y * c))
      (scalarDilation c hc ⁻¹' s) x =
        c ^ k • iteratedDerivWithin k f s (x * c) := by
  let e : ℝ ≃L[ℝ] ℝ := scalarDilation c hc
  have he : ∀ y : ℝ, e y = y * c := by
    intro y
    simp [e, scalarDilation]
  have hcomp := e.iteratedFDerivWithin_comp_right f hs
    (x := x) (by simpa [he] using hx) k
  have hval := congrArg
    (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) V =>
      D (fun _ => (1 : ℝ))) hcomp
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedDerivWithin_eq_iteratedFDerivWithin]
  calc
    (iteratedFDerivWithin ℝ k (fun y : ℝ => f (y * c))
        (scalarDilation c hc ⁻¹' s) x) (fun _ => (1 : ℝ))
      = (iteratedFDerivWithin ℝ k f s (x * c)) (fun _ => c) := by
          simpa [Function.comp_def, he] using hval
    _ = c ^ k • iteratedDerivWithin k f s (x * c) := by
          rw [iteratedFDerivWithin_apply_eq_iteratedDerivWithin_mul_prod]
          simp

/-- Postcomposition by a continuous linear map commutes with one-dimensional iterated
Fréchet derivatives. -/
private theorem iteratedDeriv_clm_comp
    (L : E →L[ℝ] V) {f : ℝ → E} {x : ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ (k : ℕ∞ω) f x) :
    iteratedDeriv k (fun y : ℝ => L (f y)) x = L (iteratedDeriv k f x) := by
  have hcomp := L.iteratedFDeriv_comp_left (f := f) hf (i := k) le_rfl
  have hval := congrArg
    (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) V =>
      D (fun _ => (1 : ℝ))) hcomp
  simpa only [iteratedDeriv_eq_iteratedFDeriv,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_def] using hval

/-- Left trace formula for a time-dilated curve.  No regularity assumption is imposed on `w`:
its left iterated derivatives are defined by `iteratedDerivWithin` on `Iic t`. -/
theorem timeDilationTrace
    {n : ℕ} {a b T : ℝ}
    (_ha0 : 0 < a) (ha1 : a < 1) (h1b : 1 < b)
    (ev : ℝ → E →L[ℝ] V) (u : ℝ → E) (w : ℝ → V)
    (hu : ContDiffOn ℝ (n : ℕ∞ω) u (Ioo a b))
    (hscale : ∀ {t r : ℝ}, 0 < t → t ≤ T → a < r → r ≤ 1 →
      ev t (u r) = w (r * t)) :
    ∀ {t : ℝ}, 0 < t → t ≤ T → ∀ k : ℕ, k ≤ n →
      t ^ k • iteratedDerivWithin k w (Iic t) t =
        ev t (iteratedDeriv k u 1) := by
  intro t ht hT k hk
  have hpre : (scalarDilation t (ne_of_gt ht) ⁻¹' Iic t) = Iic 1 := by
    ext r
    simp only [Set.mem_preimage, Set.mem_Iic, scalarDilation_apply]
    constructor
    · intro hr
      exact (mul_le_mul_iff_of_pos_right ht).mp (by simpa using hr)
    · intro hr
      simpa using (mul_le_mul_iff_of_pos_right ht).mpr hr
  have hDil0 :
      iteratedDerivWithin k (fun r : ℝ => w (r * t))
        (scalarDilation t (ne_of_gt ht) ⁻¹' Iic t) 1 =
      t ^ k • iteratedDerivWithin k w (Iic t) t := by
    simpa using
      (iteratedDerivWithin_comp_mul_right
        (hs := uniqueDiffOn_Iic t) (hc := ne_of_gt ht)
        (hx := by simp) (f := w) (k := k) (x := 1) (c := t))
  have hDil :
      iteratedDerivWithin k (fun r : ℝ => w (r * t)) (Iic 1) 1 =
      t ^ k • iteratedDerivWithin k w (Iic t) t := by
    simpa [hpre] using hDil0
  have hgt : ∀ᶠ r : ℝ in 𝓝[Iic (1 : ℝ)] 1, a < r :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_gt_nhds ha1)
  have hleft :
      (fun r : ℝ => w (r * t)) =ᶠ[𝓝[Iic (1 : ℝ)] 1]
        (fun r : ℝ => ev t (u r)) := by
    filter_upwards [hgt, self_mem_nhdsWithin] with r hra hr1
    exact (hscale ht hT hra (by simpa using hr1)).symm
  have hAt : w (1 * t) = ev t (u 1) :=
    (hscale ht hT ha1 le_rfl).symm
  have hEq := hleft.iteratedDerivWithin_eq (n := k) hAt
  have hI : Ioo a b ∈ 𝓝 (1 : ℝ) :=
    isOpen_Ioo.mem_nhds ⟨ha1, h1b⟩
  have hu1 : ContDiffAt ℝ (n : ℕ∞ω) u 1 := hu.contDiffAt hI
  have hkn : (k : ℕ∞ω) ≤ (n : ℕ∞ω) := by
    exact (WithTop.coe_le_coe).2 ((WithTop.coe_le_coe).2 hk)
  have huK : ContDiffAt ℝ (k : ℕ∞ω) u 1 := hu1.of_le hkn
  have hG : ContDiffAt ℝ (k : ℕ∞ω) (fun r : ℝ => ev t (u r)) 1 := by
    simpa only [Function.comp_def] using
      (ContDiffAt.continuousLinearMap_comp (ev t) huK)
  have hWithin :
      iteratedDerivWithin k (fun r : ℝ => ev t (u r)) (Iic 1) 1 =
        iteratedDeriv k (fun r : ℝ => ev t (u r)) 1 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 1) hG (by simp)
  calc
    t ^ k • iteratedDerivWithin k w (Iic t) t
        = iteratedDerivWithin k (fun r : ℝ => w (r * t)) (Iic 1) 1 := hDil.symm
    _ = iteratedDerivWithin k (fun r : ℝ => ev t (u r)) (Iic 1) 1 := hEq
    _ = iteratedDeriv k (fun r : ℝ => ev t (u r)) 1 := hWithin
    _ = ev t (iteratedDeriv k u 1) := iteratedDeriv_clm_comp (ev t) huK

end PDEControl.NS.TimeDilationTrace
