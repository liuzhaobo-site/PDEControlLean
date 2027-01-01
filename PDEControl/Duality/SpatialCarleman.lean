module
public import PDEControl.Duality.Carleman
public import PDEControl.NS.HeatConjugation

@[expose] public section
namespace PDEControl.Duality
open Real Set

/-- Spatial Carleman estimate for the factored operator (∂ + r)(∂ + l) on clamped tests. -/
theorem spatial_carleman {a b s : ℝ} (hab : a ≤ b) (hs : 0 ≤ s) (l r : ℝ)
    {u v w : ℝ → ℝ} (hu : ∀ x ∈ Icc a b, HasDerivAt u (v x) x)
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (w x) x) (hw : ContinuousOn w (Icc a b))
    (ha : u a = 0) (hb : u b = 0) (va : v a = 0) (vb : v b = 0) :
    (2*s)^2 * (∫ x in a..b, (exp (s*x^2) * u x)^2) ≤
      ∫ x in a..b, (exp (s*x^2) * (w x + l*v x + r*(v x + l*u x)))^2 := by
  have cv : ContinuousOn v (Icc a b) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have h := heat_mode_carleman hab l s hu cv ha hb
  have g := heat_mode_carleman hab r s (u := fun x => v x + l*u x)
    (v := fun x => w x + l*v x) (fun x hx => (hv x hx).add ((hu x hx).const_mul l))
    (hw.add (continuousOn_const.mul cv)) (by simp [ha,va]) (by simp [hb,vb])
  rw [intervalIntegral.integral_const_mul] at h g
  rw [sq (2*s), mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans g

/-- Weighted estimate for the one-dimensional Laplacian minus a nonnegative potential k². -/
theorem spatial_laplacian_carleman {a b s : ℝ} (hab : a ≤ b) (hs : 0 ≤ s) (k : ℝ)
    {u v w : ℝ → ℝ} (hu : ∀ x ∈ Icc a b, HasDerivAt u (v x) x)
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (w x) x) (hw : ContinuousOn w (Icc a b))
    (ha : u a = 0) (hb : u b = 0) (va : v a = 0) (vb : v b = 0) :
    (2*s)^2 * (∫ x in a..b, (exp (s*x^2) * u x)^2) ≤
      ∫ x in a..b, (exp (s*x^2) * (w x - k^2*u x))^2 := by
  simpa only [show ∀ x, w x + k*v x + -k*(v x + k*u x) = w x - k^2*u x from by intro x; ring] using
      spatial_carleman hab hs k (-k) hu hv hw ha hb va vb

end PDEControl.Duality
