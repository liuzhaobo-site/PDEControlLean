/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

open Set

namespace PDEControl.NS.Resolvent

noncomputable section

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

local instance : CompleteSpace C(K, ℂ) :=
  (ContinuousMap.isometryEquivBoundedOfCompact K ℂ).completeSpace

def complexify (p : C(K, ℝ)) : C(K, ℂ) :=
  ⟨fun x => (p x : ℂ),
    Complex.continuous_ofReal.comp p.continuous⟩

omit [CompactSpace K] in
@[simp]
theorem complexify_apply (p : C(K, ℝ)) (x : K) :
    complexify p x = (p x : ℂ) :=
  rfl

def denom (p : C(K, ℝ)) (z : ℂ) : C(K, ℂ) :=
  z • (1 : C(K, ℂ)) - complexify p

omit [CompactSpace K] in
@[simp]
theorem denom_apply
    (p : C(K, ℝ)) (z : ℂ) (x : K) :
    denom p z x = z - (p x : ℂ) := by
  change z * 1 - (p x : ℂ) = _
  rw [mul_one]

def regularSet (p : C(K, ℝ)) : Set ℂ :=
  {z | ∀ x : K, z ≠ (p x : ℂ)}

private def reciprocal
    (p : C(K, ℝ)) (z : ℂ)
    (hz : ∀ x : K, z ≠ (p x : ℂ)) : C(K, ℂ) :=
  ⟨fun x => (denom p z x)⁻¹,
    (denom p z).continuous.inv₀
      (fun x => by
        rw [denom_apply]
        exact sub_ne_zero.mpr (hz x))⟩

private def denomUnit
    (p : C(K, ℝ)) (z : ℂ)
    (hz : ∀ x : K, z ≠ (p x : ℂ)) : C(K, ℂ)ˣ where
  val := denom p z
  inv := reciprocal p z hz
  val_inv := by
    apply ContinuousMap.ext
    intro x
    change denom p z x * (denom p z x)⁻¹ = 1
    apply mul_inv_cancel₀
    rw [denom_apply]
    exact sub_ne_zero.mpr (hz x)
  inv_val := by
    apply ContinuousMap.ext
    intro x
    change (denom p z x)⁻¹ * denom p z x = 1
    apply inv_mul_cancel₀
    rw [denom_apply]
    exact sub_ne_zero.mpr (hz x)

omit [CompactSpace K] in

theorem denom_isUnit_iff
    (p : C(K, ℝ)) (z : ℂ) :
    IsUnit (denom p z) ↔ z ∈ regularSet p := by
  constructor
  · rintro ⟨u, hu⟩
    intro x hx
    have hm :
        denom p z * (↑(u⁻¹) : C(K, ℂ)) = 1 := by
      rw [← hu]
      exact u.val_inv
    have he := congrArg (fun g : C(K, ℂ) => g x) hm
    change
      denom p z x * (↑(u⁻¹) : C(K, ℂ)) x = (1 : ℂ)
      at he
    rw [denom_apply, hx, sub_self, zero_mul] at he
    exact zero_ne_one he
  · intro hz
    exact ⟨denomUnit p z hz, rfl⟩

def resolvent (p : C(K, ℝ)) (z : ℂ) : C(K, ℂ) :=
  Ring.inverse (denom p z)

omit [CompactSpace K] in
private theorem resolvent_eq_reciprocal
    (p : C(K, ℝ)) (z : ℂ)
    (hz : ∀ x : K, z ≠ (p x : ℂ)) :
    resolvent p z = reciprocal p z hz :=
  Ring.inverse_unit (denomUnit p z hz)

omit [CompactSpace K] in
theorem resolvent_apply
    (p : C(K, ℝ)) (z : ℂ)
    (hz : ∀ x : K, z ≠ (p x : ℂ)) (x : K) :
    resolvent p z x = (z - (p x : ℂ))⁻¹ := by
  rw [resolvent_eq_reciprocal p z hz]
  change (denom p z x)⁻¹ = _
  rw [denom_apply]

def R (p : C(K, ℝ)) (n : ℕ) (z : ℂ) : C(K, ℂ) :=
  (n.factorial : ℂ) • (resolvent p z)^(n + 1)

omit [CompactSpace K] in
theorem R_apply
    (p : C(K, ℝ)) (n : ℕ) (z : ℂ)
    (hz : ∀ x : K, z ≠ (p x : ℂ)) (x : K) :
    R p n z x =
      (n.factorial : ℂ) / (z - (p x : ℂ))^(n + 1) := by
  change
    (n.factorial : ℂ) * (resolvent p z x)^(n + 1) = _
  rw [resolvent_apply p z hz x, div_eq_mul_inv, inv_pow]

omit [CompactSpace K] in
theorem R_eq_zero_of_pole
    (p : C(K, ℝ)) (n : ℕ) (z : ℂ)
    (hz : ∃ x : K, z = (p x : ℂ)) :
    R p n z = 0 := by
  have hn : ¬ IsUnit (denom p z) := by
    intro hu
    obtain ⟨x, hx⟩ := hz
    exact (denom_isUnit_iff p z).mp hu x hx
  ext x
  simp [R, resolvent, Ring.inverse_non_unit _ hn]

theorem denom_hasDerivAt
    (p : C(K, ℝ)) (z : ℂ) :
    HasDerivAt (denom p) (1 : C(K, ℂ)) z := by
  have h := ((hasDerivAt_id z).smul_const (1 : C(K, ℂ))).sub_const (complexify p)
  rw [one_smul] at h
  exact h

theorem isOpen_regularSet (p : C(K, ℝ)) :
    IsOpen (regularSet p) := by
  have hc : Continuous (denom p) :=
    continuous_iff_continuousAt.mpr fun z =>
      (denom_hasDerivAt p z).continuousAt
  have hu : IsOpen {a : C(K, ℂ) | IsUnit a} :=
    Units.isOpen
  have he :
      regularSet p =
        (denom p) ⁻¹' {a : C(K, ℂ) | IsUnit a} := by
    ext z
    exact (denom_isUnit_iff p z).symm
  rw [he]
  exact hu.preimage hc

theorem resolvent_hasDerivAt
    (p : C(K, ℝ)) (z : ℂ)
    (hz : ∀ x : K, z ≠ (p x : ℂ)) :
    HasDerivAt (resolvent p) (-(resolvent p z)^2) z := by
  let u := denomUnit p z hz
  let v : C(K, ℂ) := ↑(u⁻¹)
  have hu : (u : C(K, ℂ)) = denom p z := rfl
  have hv : resolvent p z = v :=
    Ring.inverse_unit u
  have hi :
      HasFDerivAt
        (Ring.inverse : C(K, ℂ) → C(K, ℂ))
        (-ContinuousLinearMap.mulLeftRight ℂ C(K, ℂ) v v)
        (denom p z) := by
    rw [← hu]
    exact hasFDerivAt_ringInverse (𝕜 := ℂ) u
  have hd :=
    hi.comp_hasDerivAt z (denom_hasDerivAt p z)
  have hd' :
      HasDerivAt (resolvent p) (-(v * v)) z := by
    simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, mul_one] at hd
    exact hd
  rw [← hv, ← pow_two] at hd'
  exact hd'

theorem R_hasDerivAt
    (p : C(K, ℝ)) (n : ℕ) (z : ℂ)
    (hz : ∀ x : K, z ≠ (p x : ℂ)) :
    HasDerivAt (R p n) (-R p (n + 1) z) z := by
  have hd :=
    ((resolvent_hasDerivAt p z hz).pow
      (n + 1)).const_smul (n.factorial : ℂ)
  have hcoef :
      (n.factorial : ℂ) •
        (((n + 1 : ℕ) : C(K, ℂ)) *
          (resolvent p z)^((n + 1) - 1) *
          (-(resolvent p z)^2)) =
        -R p (n + 1) z := by
    apply ContinuousMap.ext
    intro x
    change
      (n.factorial : ℂ) *
        (((n + 1 : ℕ) : ℂ) *
          (resolvent p z x)^((n + 1) - 1) *
          (-(resolvent p z x)^2)) =
        -(((n + 1).factorial : ℂ) *
          (resolvent p z x)^(n + 1 + 1))
    simp only [Nat.add_sub_cancel, Nat.factorial_succ,
      Nat.cast_mul]
    have hp :
        (resolvent p z x)^(n + 1 + 1) =
          (resolvent p z x)^n *
            (resolvent p z x)^2 :=
      pow_add (resolvent p z x) n 2
    rw [hp]
    ring
  rw [hcoef] at hd
  exact hd

theorem R_analyticOnNhd
    (p : C(K, ℝ)) (n : ℕ) :
    AnalyticOnNhd ℂ (R p n) (regularSet p) := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_regularSet p)
  intro z hz
  exact (R_hasDerivAt p n z hz).differentiableAt.differentiableWithinAt

def cauchy
    (p : C(K, ℝ)) (L : C(K, ℂ) →L[ℂ] ℂ)
    (n : ℕ) (z : ℂ) : ℂ :=
  L (R p n z)

theorem cauchy_hasDerivAt
    (p : C(K, ℝ)) (L : C(K, ℂ) →L[ℂ] ℂ)
    (n : ℕ) (z : ℂ)
    (hz : ∀ x : K, z ≠ (p x : ℂ)) :
    HasDerivAt (cauchy p L n) (-cauchy p L (n + 1) z) z := by
  have ht := L.hasFDerivAt.comp_hasDerivAt z (R_hasDerivAt p n z hz)
  rw [map_neg] at ht
  exact ht

theorem cauchy_deriv
    (p : C(K, ℝ)) (L : C(K, ℂ) →L[ℂ] ℂ)
    (n : ℕ) (z : ℂ)
    (hz : ∀ x : K, z ≠ (p x : ℂ)) :
    deriv (cauchy p L n) z = -cauchy p L (n + 1) z :=
  (cauchy_hasDerivAt p L n z hz).deriv

theorem cauchy_analyticOnNhd
    (p : C(K, ℝ)) (L : C(K, ℂ) →L[ℂ] ℂ)
    (n : ℕ) :
    AnalyticOnNhd ℂ (cauchy p L n) (regularSet p) := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_regularSet p)
  intro z hz
  exact
    (cauchy_hasDerivAt p L n z hz).differentiableAt.differentiableWithinAt

omit [CompactSpace K] in

theorem regular_of_im_ne_zero
    (p : C(K, ℝ)) (z : ℂ) (hz : z.im ≠ 0) :
    z ∈ regularSet p := by
  intro x he
  apply hz
  simpa using congrArg Complex.im he

theorem cauchy_analytic_upper
    (p : C(K, ℝ)) (L : C(K, ℂ) →L[ℂ] ℂ)
    (n : ℕ) :
    AnalyticOnNhd ℂ (cauchy p L n)
      {z : ℂ | 0 < z.im} := by
  intro z hz
  exact cauchy_analyticOnNhd p L n z
    (regular_of_im_ne_zero p z (ne_of_gt hz))

theorem cauchy_analytic_lower
    (p : C(K, ℝ)) (L : C(K, ℂ) →L[ℂ] ℂ)
    (n : ℕ) :
    AnalyticOnNhd ℂ (cauchy p L n)
      {z : ℂ | z.im < 0} := by
  intro z hz
  exact cauchy_analyticOnNhd p L n z
    (regular_of_im_ne_zero p z (ne_of_lt hz))

theorem cauchy_realShift_hasDerivAt
    (p : C(K, ℝ)) (L : C(K, ℂ) →L[ℂ] ℂ)
    (n : ℕ) (ε w : ℝ) (he : ε ≠ 0) :
    HasDerivAt
      (fun t : ℝ =>
        L (R p n ((t : ℂ) + (ε : ℂ) * Complex.I)))
      (-L (R p (n + 1)
        ((w : ℂ) + (ε : ℂ) * Complex.I))) w := by
  let z : ℂ := (w : ℂ) + (ε : ℂ) * Complex.I
  have him : z.im = ε := by
    simp [z, Complex.mul_im]
  have hz : z ∈ regularSet p :=
    regular_of_im_ne_zero p z (by rwa [him])
  have hc := cauchy_hasDerivAt p L n z hz
  have ht :
      HasDerivAt
        (fun t : ℂ => t + (ε : ℂ) * Complex.I)
        (1 : ℂ) (w : ℂ) :=
    (hasDerivAt_id (w : ℂ)).add_const ((ε : ℂ) * Complex.I)
  have hh := hc.comp (w : ℂ) ht
  simpa only [cauchy, Function.comp_def, z, mul_one]
    using hh.comp_ofReal

theorem cauchy_realShift_deriv
    (p : C(K, ℝ)) (L : C(K, ℂ) →L[ℂ] ℂ)
    (n : ℕ) (ε w : ℝ) (he : ε ≠ 0) :
    deriv
      (fun t : ℝ =>
        L (R p n ((t : ℂ) + (ε : ℂ) * Complex.I))) w =
      -L (R p (n + 1)
        ((w : ℂ) + (ε : ℂ) * Complex.I)) :=
  (cauchy_realShift_hasDerivAt p L n ε w he).deriv

end

end PDEControl.NS.Resolvent
