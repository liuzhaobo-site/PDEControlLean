module
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace PDEControl.Duality
open Set Real MeasureTheory

/-- Differentiate the energy flux in the conjugated scalar heat equation. -/
theorem carleman_flux {φ p u : ℝ → ℝ} {t q v : ℝ} (lam : ℝ)
    (hφ : HasDerivAt φ (p t) t) (hp : HasDerivAt p q t) (hu : HasDerivAt u v t) :
    HasDerivAt (fun s => (lam - p s) * (exp (φ s) * u s)^2)
      (-q * (exp (φ t) * u t)^2 +
        (lam-p t) * (2 * (exp (φ t) * u t) * (exp (φ t) * p t * u t + exp (φ t) * v))) t := by
  convert (hp.const_sub lam).mul ((hφ.exp.mul hu).pow 2) using 1
  simp only [Pi.pow_apply,Pi.mul_apply]
  push_cast
  ring

/-- Pointwise Carleman inequality after retaining the signed flux derivative. -/
theorem carleman_square (e u v p q lam : ℝ) :
    q * (e*u)^2 + (-q * (e*u)^2 + (lam-p)*(2*(e*u)*(e*p*u+e*v))) ≤
      (e*(v+lam*u))^2 := by
  nlinarith only [sq_nonneg (e*p*u+e*v), sq_nonneg ((lam-p)*e*u)]

/-- Time Carleman estimate for a scalar heat mode with zero endpoint data. -/
theorem carleman_mode {a b : ℝ} (hab : a ≤ b) (lam : ℝ)
    {φ p q u v : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc a b, HasDerivAt φ (p t) t)
    (hp : ∀ t ∈ Icc a b, HasDerivAt p (q t) t)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (v t) t)
    (hq : ContinuousOn q (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (ha : u a = 0) (hb : u b = 0) :
    (∫ t in a..b, q t * (exp (φ t) * u t)^2) ≤
      ∫ t in a..b, (exp (φ t) * (v t + lam*u t))^2 := by
  let J := fun t => (lam-p t)*(exp (φ t)*u t)^2
  let D := fun t => -(q t)*(exp (φ t)*u t)^2 +
    (lam-p t)*(2*(exp (φ t)*u t)*(exp (φ t)*p t*u t+exp (φ t)*v t))
  have ce : ContinuousOn (fun t => exp (φ t)) (Icc a b) :=
    fun t ht => (hφ t ht).exp.continuousAt.continuousWithinAt
  have cp : ContinuousOn p (Icc a b) := fun t ht => (hp t ht).continuousAt.continuousWithinAt
  have cu : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have ci : ContinuousOn D (Icc a b) :=
    (hq.neg.mul ((ce.mul cu).pow 2)).add ((continuousOn_const.sub cp).mul
      ((continuousOn_const.mul (ce.mul cu)).mul (((ce.mul cp).mul cu).add (ce.mul hv))))
  have di := ci.intervalIntegrable_of_Icc hab (μ := volume)
  have hi : (∫ t in a..b, D t) = 0 := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (f := J) (f' := D) (fun t ht => by
        rw [uIcc_of_le hab] at ht
        exact carleman_flux lam (hφ t ht) (hp t ht) (hu t ht)) di
    simpa [J,ha,hb] using he
  have il : IntervalIntegrable (fun t => q t * (exp (φ t) * u t)^2) volume a b := (hq.mul ((ce.mul cu).pow 2)).intervalIntegrable_of_Icc hab (μ := volume)
  have ir : IntervalIntegrable (fun t => (exp (φ t) * (v t + lam*u t))^2) volume a b := ((ce.mul (hv.add (continuousOn_const (c := lam) |>.mul cu))).pow 2).intervalIntegrable_of_Icc hab (μ := volume)
  rw [← add_zero (∫ t in a..b, q t * (exp (φ t) * u t)^2), ← hi,
    ← intervalIntegral.integral_add il di]
  exact intervalIntegral.integral_mono_on hab (il.add di) ir (fun t _ => carleman_square _ _ _ _ _ _)

/-- Quadratic phase with explicit gain for any real spectral rate. -/
theorem heat_mode_carleman {a b : ℝ} (hab : a ≤ b) (lam s : ℝ)
    {u v : ℝ → ℝ} (hu : ∀ t ∈ Icc a b, HasDerivAt u (v t) t)
    (hv : ContinuousOn v (Icc a b)) (ha : u a = 0) (hb : u b = 0) :
    (∫ t in a..b, (2*s) * (exp (s*t^2) * u t)^2) ≤
      ∫ t in a..b, (exp (s*t^2) * (v t + lam*u t))^2 := by
  apply carleman_mode hab lam (p := fun t => 2*s*t) _ _ hu continuousOn_const hv ha hb
  · intro t _
    convert ((hasDerivAt_id' t).pow 2).const_mul s using 1
    norm_num
    ring
  · intro t _
    simpa using (hasDerivAt_id' t).const_mul (2*s)

/-- A time Carleman estimate for any finite spectral truncation, independent of the cutoff. -/
theorem heat_carleman_sum {ι : Type*} (I : Finset ι) {a b : ℝ} (hab : a ≤ b)
    (lam : ι → ℝ) (s : ℝ) (u v : ι → ℝ → ℝ)
    (hu : ∀ i ∈ I, ∀ t ∈ Icc a b, HasDerivAt (u i) (v i t) t)
    (hv : ∀ i ∈ I, ContinuousOn (v i) (Icc a b))
    (ha : ∀ i ∈ I, u i a = 0) (hb : ∀ i ∈ I, u i b = 0) :
    (∑ i ∈ I, ∫ t in a..b, (2*s) * (exp (s*t^2) * u i t)^2) ≤
      ∑ i ∈ I, ∫ t in a..b, (exp (s*t^2) * (v i t + lam i*u i t))^2 :=
  Finset.sum_le_sum fun i hi => heat_mode_carleman hab (lam i) s (hu i hi) (hv i hi) (ha i hi) (hb i hi)

end PDEControl.Duality
