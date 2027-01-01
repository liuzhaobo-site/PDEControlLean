module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace PDEControl.Duality
open Real Set MeasureTheory
variable {N : ℕ}

/-- Dirichlet eigenfunctions on (0,π), indexed from zero. -/
noncomputable def dirichletWave (i : Fin N) (x : ℝ) := sin ((i.val + 1 : ℝ)*x)

/-- Finite Dirichlet expansion in unnormalized sine functions. -/
noncomputable def sineBand (c : EuclideanSpace ℝ (Fin N)) (x : ℝ) :=
  ∑ i, c i * dirichletWave i x

/-- Orthogonality of the Dirichlet waves with their exact normalization. -/
theorem wave_orthogonal (i j : Fin N) :
    (∫ x in (0:ℝ)..π, dirichletWave i x * dirichletWave j x) =
      if i = j then π/2 else 0 := by
  let m : ℝ := i.val + 1
  let n : ℝ := j.val + 1
  have hz (k : ℝ) (hk : k ≠ 0) (hs : sin (k*π) = 0) :
      (∫ x in (0:ℝ)..π, cos (k*x)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left cos hk,integral_cos]
    simp [hs]
  have sm : sin (m*π) = 0 := by simpa [m] using sin_nat_mul_pi (i.val+1)
  have sn : sin (n*π) = 0 := by simpa [n] using sin_nat_mul_pi (j.val+1)
  have hp := hz (m+n) (by unfold m n; positivity) (by rw [add_mul,sin_add,sm,sn]; ring)
  have hc (k : ℝ) : IntervalIntegrable (fun x => cos (k*x)) volume 0 π :=
    by apply Continuous.intervalIntegrable; fun_prop
  have he : (fun x => 2 * (dirichletWave i x * dirichletWave j x)) =
      (fun x => cos ((m-n)*x) - cos ((m+n)*x)) := by
    funext x
    rw [sub_mul m n,add_mul m n,← mul_assoc]
    exact two_mul_sin_mul_sin _ _
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← intervalIntegral.integral_const_mul,he,intervalIntegral.integral_sub (hc _) (hc _),hp]
  split
  · rename_i h
    have e : m = n := by simp [m,n,h]
    simp [e]
    ring
  · rename_i h
    have e : m - n ≠ 0 := sub_ne_zero.mpr fun eq => h (Fin.ext (by
      unfold m n at eq
      exact_mod_cast add_right_cancel eq))
    rw [hz _ e (by rw [sub_mul,sin_sub,sm,sn]; ring)]
    ring

/-- Recover each Fourier coefficient by integration over the full interval. -/
theorem sine_moment (c : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    (∫ x in (0:ℝ)..π, sineBand c x * dirichletWave j x) = c j * (π/2) := by
  simp only [sineBand, Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · simp [intervalIntegral.integral_const_mul,wave_orthogonal]
  · intro i _
    apply Continuous.intervalIntegrable
    unfold dirichletWave
    fun_prop

/-- Observation on any open subinterval determines every Dirichlet coefficient. -/
theorem sine_unique {a b : ℝ} (hab : a < b) (c : EuclideanSpace ℝ (Fin N))
    (h : ∀ x ∈ Ioo a b, sineBand c x = 0) : c = 0 := by
  have ha : AnalyticOnNhd ℝ (sineBand c) univ := by
    intro x _
    apply Finset.analyticAt_fun_sum
    intro i _
    exact analyticAt_const.fun_mul (Real.analyticAt_sin.comp
      (analyticAt_const.fun_mul analyticAt_id))
  obtain ⟨x,hx⟩ := exists_between hab
  have he := ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
    (fun _ _ => analyticAt_const) isPreconnected_univ (mem_univ x)
    (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) h)
  have hz : sineBand c = fun _ => 0 := funext fun y => he (mem_univ y)
  ext i
  have e := sine_moment c i
  rw [hz] at e
  simpa [pi_ne_zero] using e.symm

end PDEControl.Duality
