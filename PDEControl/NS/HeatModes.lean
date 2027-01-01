/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.GCongr
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/- Adapted from Extra High window B. Source ranges recorded in verification/plan/window_sources.json. -/
namespace PDEControl.NS.WindowB
noncomputable section
open Set Filter
open scoped BigOperators
set_option maxHeartbeats 1000000

/- ============================================================
   B06. Section 5: actual half-line heat modes
   ============================================================ -/

def modeC (k a s xi : ℝ) : ℝ :=
  Real.exp (-a * xi) * Real.cos (k * s - a * xi)

def modeS (k a s xi : ℝ) : ℝ :=
  Real.exp (-a * xi) * Real.sin (k * s - a * xi)

/-- Positive real part of sqrt(ik/ν), k > 0. -/
theorem positive_heat_rate
    (nu k : ℝ) (hnu : 0 < nu) (hk : 0 < k) :
    let a := Real.sqrt (k / (2 * nu))
    0 < a ∧ k = 2 * nu * a^2 := by
  dsimp
  constructor
  · exact Real.sqrt_pos.2 (div_pos hk (by positivity))
  · rw [Real.sq_sqrt
      (show 0 ≤ k / (2 * nu) by positivity)]
    field_simp [ne_of_gt hnu]

theorem expNeg_dx (a x : ℝ) :
    HasDerivAt (fun z : ℝ => Real.exp (-a * z))
      (-a * Real.exp (-a * x)) x := by
  have h :
      HasDerivAt (fun z : ℝ => -a * z) (-a) x := by
    simpa using (hasDerivAt_id x).const_mul (-a)
  convert (Real.hasDerivAt_exp (-a * x)).comp x h using 1
  all_goals first | rfl | ring

theorem phase_dx (k a s x : ℝ) :
    HasDerivAt (fun z : ℝ => k * s - a * z) (-a) x := by
  convert
    (hasDerivAt_const x (k * s)).sub
      ((hasDerivAt_id x).const_mul a) using 1
  all_goals first | rfl | ring

theorem phase_ds (k a s x : ℝ) :
    HasDerivAt (fun t : ℝ => k * t - a * x) k s := by
  convert
    ((hasDerivAt_id s).const_mul k).sub
      (hasDerivAt_const s (a * x)) using 1
  all_goals first | rfl | ring

theorem modeC_dx (k a s x : ℝ) :
    HasDerivAt (modeC k a s)
      (a * (modeS k a s x - modeC k a s x)) x := by
  have hc :=
    (Real.hasDerivAt_cos (k * s - a * x)).comp x
      (phase_dx k a s x)
  convert (expNeg_dx a x).mul hc using 1
  all_goals first | rfl | (simp [modeC, modeS]; ring)

theorem modeS_dx (k a s x : ℝ) :
    HasDerivAt (modeS k a s)
      (-a * (modeC k a s x + modeS k a s x)) x := by
  have hs :=
    (Real.hasDerivAt_sin (k * s - a * x)).comp x
      (phase_dx k a s x)
  convert (expNeg_dx a x).mul hs using 1
  all_goals first | rfl | (simp [modeC, modeS]; ring)

theorem modeC_ds (k a s x : ℝ) :
    HasDerivAt (fun t : ℝ => modeC k a t x)
      (-k * modeS k a s x) s := by
  have hc :=
    (Real.hasDerivAt_cos (k * s - a * x)).comp s
      (phase_ds k a s x)
  convert hc.const_mul (Real.exp (-a * x)) using 1
  all_goals first | rfl | (simp [modeS]; ring)

theorem modeS_ds (k a s x : ℝ) :
    HasDerivAt (fun t : ℝ => modeS k a t x)
      (k * modeC k a s x) s := by
  have hs :=
    (Real.hasDerivAt_sin (k * s - a * x)).comp s
      (phase_ds k a s x)
  convert hs.const_mul (Real.exp (-a * x)) using 1
  all_goals first | rfl | (simp [modeC]; ring)

theorem modeC_dxx (k a s x : ℝ) :
    HasDerivAt
      (fun z : ℝ => deriv (modeC k a s) z)
      (-2 * a^2 * modeS k a s x) x := by
  have he :
      (fun z : ℝ => deriv (modeC k a s) z) =
        (fun z : ℝ =>
          a * (modeS k a s z - modeC k a s z)) := by
    funext z
    exact (modeC_dx k a s z).deriv
  rw [he]
  convert
    ((modeS_dx k a s x).sub
      (modeC_dx k a s x)).const_mul a using 1
  ring

theorem modeS_dxx (k a s x : ℝ) :
    HasDerivAt
      (fun z : ℝ => deriv (modeS k a s) z)
      (2 * a^2 * modeC k a s x) x := by
  have he :
      (fun z : ℝ => deriv (modeS k a s) z) =
        (fun z : ℝ =>
          -a * (modeC k a s z + modeS k a s z)) := by
    funext z
    exact (modeS_dx k a s z).deriv
  rw [he]
  convert
    ((modeC_dx k a s x).add
      (modeS_dx k a s x)).const_mul (-a) using 1
  ring

/-- The real component satisfies ∂s U - ν∂ξξ U = 0. -/
theorem modeC_heat
    (nu k a s x : ℝ) (hk : k = 2 * nu * a^2) :
    deriv (fun t : ℝ => modeC k a t x) s -
      nu * deriv (fun z : ℝ => deriv (modeC k a s) z) x =
      0 := by
  rw [(modeC_ds k a s x).deriv,
      (modeC_dxx k a s x).deriv, hk]
  ring

/-- The imaginary component satisfies the same PDE. -/
theorem modeS_heat
    (nu k a s x : ℝ) (hk : k = 2 * nu * a^2) :
    deriv (fun t : ℝ => modeS k a t x) s -
      nu * deriv (fun z : ℝ => deriv (modeS k a s) z) x =
      0 := by
  rw [(modeS_ds k a s x).deriv,
      (modeS_dxx k a s x).deriv, hk]
  ring

theorem mode_boundary (k a s : ℝ) :
    modeC k a s 0 = Real.cos (k * s) ∧
      modeS k a s 0 = Real.sin (k * s) := by
  simp [modeC, modeS]

end
end PDEControl.NS.WindowB
