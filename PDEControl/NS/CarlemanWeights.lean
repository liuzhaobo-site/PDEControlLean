/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.NS.OseenParameters

/-! Weight comparison in lines 194–199. The powers are the two different
right hand powers in Fernández-Cara et al. (2004), (7). The estimates are
independent of the point, not of the parameters fixed in advance. -/
@[expose] public section
namespace PDEControl.NS.Oseen
noncomputable section
open Real Set PDEControl.NS.WeightedPole

def alpha (k m R l t y : ℝ) : ℝ :=
  (exp (5/4*k*m*R) - exp (k*(m*R+y))) / gap l t ^ 4

def xi (k m R l t y : ℝ) : ℝ := exp (k*(m*R+y)) / gap l t ^ 4

def cost (A c X l q : ℝ) (n : ℕ) := X^q * poleConstant (A-6*c) l n

theorem power_absorption {A c X l t : ℝ} (hm : 6*c < A)
    (hX : 0 < X) (hl : 0 < l) (ht : t ∈ Ioo 0 l)
    (q : ℝ) (n : ℕ) (hn : 4*q = n) :
    exp (-(A / (gap l t)^4)) * (X/(gap l t)^4)^q ≤
    cost A c X l q n * (theta c l t)^6 := by
  have hg := (gap_pos_iff hl).2 ht
  have hr : (X/(gap l t)^4)^q = X^q * (gap l t)⁻¹^n := by
    rw [Real.div_rpow hX.le (by positivity),← Real.rpow_natCast_mul hg.le 4 q,
      show (↑(4:ℕ) : ℝ) * q = n by simpa using hn, Real.rpow_natCast,inv_pow,div_eq_mul_inv]
  have hu : theta (6*c) l t = (theta c l t)^6 := by
    rw [theta_inside hl ht,theta_inside hl ht,← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hb := inv_pow_theta_absorb (sub_pos.mpr hm) hl (6*c) n t
  rw [show 6*c + (A-6*c) = A by ring,hu,theta_inside hl ht] at hb
  unfold cost
  rw [hr,mul_assoc, mul_left_comm, mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hb) (Real.rpow_nonneg hX.le _)

theorem lower_comparison {k m R l t y s : ℝ} (hk : 0 < k) (hy : 0 ≤ y)
    (hs : 0 < s) (hl : 0 < l) (ht : t ∈ Ioo 0 l) :
    theta (s*alphaMax k m R/4) l t ^ 8 ≤ exp (-2*s*alpha k m R l t y) := by
  have hg := (gap_pos_iff hl).2 ht
  have hb : alpha k m R l t y ≤ alphaMax k m R / gap l t ^ 4 := by
    unfold alpha alphaMax
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    linarith only [mul_nonneg hk.le hy]
  rw [theta_inside hl ht,← Real.exp_natCast_mul,Real.exp_le_exp]
  push_cast
  convert mul_le_mul_of_nonpos_left hb (show -2*s ≤ 0 by linarith) using 1
  ring

/-- The source and observation are dominated simultaneously using a
single positive exponent. The time variable here is the scaled one. -/
theorem compare_weights {k m R s l : ℝ} (hk : 0 < k) (hs : 0 < s) (hl : 0 < l)
    (hb : 0 < alphaMax k m R) (hr : 15/16 * alphaMax k m R < alphaMin k m R) :
    let a := alphaMin k m R
    let b := alphaMax k m R
    let c := s*b/4
    0 < c ∧ ∃ C > 0, ∀ t ∈ Ioo (0:ℝ) l,
      (∀ y ∈ Icc 0 R, theta c l t ^ 8 ≤ exp (-2*s*alpha k m R l t y)) ∧
      exp (-4*s*(a/gap l t^4)+2*s*(b/gap l t^4)) * xi k m R l t R ^ (15/2:ℝ) ≤
        C * (theta c l t)^6 ∧
      exp (-8*s*(a/gap l t^4)+6*s*(b/gap l t^4)) * xi k m R l t R ^ 16 ≤
        C * (theta c l t)^6 := by
  intro a b c
  obtain ⟨hc,h1,h2⟩ := margins hb hr hs
  let X := exp (k*(m*R+R))
  let U := cost (4*s*a-2*s*b) c X l (15/2) 30
  let V := cost (8*s*a-6*s*b) c X l 16 64
  let C := max 1 (max U V)
  refine ⟨hc,C,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro t ht
  refine ⟨fun y h => lower_comparison hk h.1 hs hl ht,?_,?_⟩
  · rw [show -4*s*(a/gap l t^4)+2*s*(b/gap l t^4) =
        -((4*s*a - 2*s*b)/gap l t^4) by ring]
    exact (power_absorption h1 (exp_pos _) hl ht (15/2) 30 (by norm_num)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left U V).trans (le_max_right 1 _)) (by positivity))
  · rw [show -8*s*(a/gap l t^4)+6*s*(b/gap l t^4) =
        -((8*s*a - 6*s*b)/gap l t^4) by ring]
    have hv := power_absorption h2 (show 0 < X from exp_pos _) hl ht 16 64 (by norm_num)
    rw [show (16:ℝ) = ↑(16:ℕ) by norm_num,Real.rpow_natCast] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right
      (show V ≤ C from (le_max_right U V).trans (le_max_right 1 _)) (by positivity))

end
end PDEControl.NS.Oseen
