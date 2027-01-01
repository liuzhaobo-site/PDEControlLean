/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

/-! Two complementary exponentials buy half a power of the pole.
The bound needs no lower bound for the gradient in the interior
as long as the phase drop itself is strictly positive there. -/
@[expose] public section
namespace PDEControl.NS.ObserveReversePoint
open Real
variable {q y κ M : ℝ}

theorem reverse_pair (hq : 0 ≤ q) (y : ℝ) :
    2*q*sqrt q ≤ q*exp (q*y)^2 + q^2*exp (-q*y)^2 := by
  have he : exp (q*y)*exp (-q*y) = 1 := by rw [← exp_add,neg_mul,add_neg_cancel,exp_zero]
  have hh := sq_nonneg (exp (q*y) - sqrt q * exp (-q*y))
  rw [sub_sq,mul_pow,sq_sqrt hq] at hh
  linarith only [mul_nonneg hq hh,congrArg (fun x => q * sqrt q * x) he]

theorem reverse_algebra {g F V U : ℝ}
    (hq : 0 ≤ q) (hy : 0 ≤ y) (hκ : 0 < κ) (hM : 0 ≤ M)
    (hg : κ ≤ g+y) (hf : 0 ≤ F) (hv : 0 ≤ V)
    (hu : U ≤ exp (-q*y)^2*(V + (q*M-q^2*g)*F)) :
    U + 2*κ*q*sqrt q*F ≤ V + (κ+M+1)*q*(exp (q*y)^2*F) := by
  have hp : 1 ≤ exp (q*y) := one_le_exp (mul_nonneg hq hy)
  have hn : exp (-q*y)^2 ≤ 1 := pow_le_one₀ (exp_pos _).le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) hy))
  have hp' : 1 ≤ exp (q*y)^2 := one_le_pow₀ hp
  have hx : q*y*exp (-q*y)^2 ≤ exp (q*y)^2 :=
    (mul_le_of_le_one_right (mul_nonneg hq hy) hn).trans
      ((le_add_of_nonneg_right zero_le_one).trans
        ((add_one_le_exp (q*y)).trans (le_self_pow₀ hp (by decide : 2 ≠ 0))))
  linarith only [hu,mul_le_of_le_one_left hv hn,
    mul_le_mul_of_nonneg_right (hn.trans hp') (by positivity : 0 ≤ q*M*F),
    mul_le_mul_of_nonneg_right hx (mul_nonneg hq hf),
    mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ exp (-q*y)^2*q^2*F),
    mul_le_mul_of_nonneg_right (reverse_pair hq y) (mul_nonneg hκ.le hf)]

end PDEControl.NS.ObserveReversePoint
