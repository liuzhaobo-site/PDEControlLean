/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.NS.WeightedPoleBounds

/-! Manuscript lines 194–199. Parameter order and strict weight margins
for Fernández-Cara, Guerrero, Imanuvilov and Puel (2004), (5)–(7).
These lemmas make no use of a Carleman inequality. -/
@[expose] public section
namespace PDEControl.NS.Oseen
noncomputable section
open Real Set PDEControl.NS.WeightedPole

/-- The extrema of the numerator of α, with R = max η. -/
def alphaMax (k m R : ℝ) := exp (5/4*k*m*R) - exp (k*m*R)
def alphaMin (k m R : ℝ) := exp (5/4*k*m*R) - exp (k*(m*R+R))

theorem choose_frequency {m R : ℝ} (hm : 4 < m) (hR : 0 < R) (threshold : ℝ) :
    ∃ k > max threshold 0, 0 < alphaMax k m R ∧
      15/16 * alphaMax k m R < alphaMin k m R := by
  let δ := (m/4-1) * R
  have hd : 0 < δ := mul_pos (by linarith) hR
  obtain ⟨k,hk⟩ := exists_gt (max (max threshold 0) (log 16 / δ))
  obtain ⟨hk',hg⟩ := max_lt_iff.mp hk
  have hk0 := lt_of_le_of_lt (le_max_right _ _) hk'
  have hm0 : 0 < m := by linarith
  refine ⟨k,hk',sub_pos.mpr (exp_lt_exp.mpr ?_),?_⟩
  · linarith only [mul_pos (mul_pos hk0 hm0) hR]
  have he : 16 * exp (k*(m*R+R)) < exp (5/4*k*m*R) := by
    rw [← exp_log (show (0:ℝ) < 16 from by norm_num),← exp_add,exp_lt_exp]
    have hu := (div_lt_iff₀ hd).mp hg
    unfold δ at hu
    linarith only [hu]
  unfold alphaMax alphaMin
  linarith only [he,exp_pos (k*m*R)]

/-- The coefficient bounds M,N are fixed before l. This stronger
frequency threshold covers every coefficient below these bounds.
The time interval may be taken arbitrarily short. -/
theorem choose_parameters {m R ν L S M N T : ℝ} (hm : 4 < m) (hR : 0 < R)
    (hν : 0 < ν) (hL : 0 < L) (hS : 0 < S) (hM : 0 ≤ M) (_hN : 0 ≤ N) (hT : 0 < T) :
    ∃ k > L, 0 < alphaMax k m R ∧ 15/16 * alphaMax k m R < alphaMin k m R ∧
      ∃ l ∈ Ioo 0 T, k * (ν*l) * (1+M/ν)^2 ≤ 1 ∧
        (∀ u ∈ Icc 0 (M/ν), ∀ w ∈ Icc 0 N,
          L * (1+u+exp (L * (ν*l) * u^2)+w^2) ≤ k) ∧
        ∃ s > 0, S*((ν*l)^4+(ν*l)^8) ≤ s := by
  let H := L * (1+M/ν+exp 1+N^2)
  obtain ⟨k,hk,hmax,hmin⟩ := choose_frequency hm hR (max L H)
  have hkL := lt_of_le_of_lt ((le_max_left L H).trans (le_max_left _ 0)) hk
  have hkH := lt_of_le_of_lt ((le_max_right L H).trans (le_max_left _ 0)) hk
  have hk0 := hL.trans hkL
  let c := k * ν * (1+M/ν)^2
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨l,hl,hr⟩ := exists_between (lt_min hT (one_div_pos.mpr hc))
  have ht := (lt_min_iff.mp hr).1
  have he : k * (ν*l) * (1+M/ν)^2 ≤ 1 := by
    rw [show k * (ν*l) * (1+M/ν)^2 = l*c by unfold c; ring]
    exact ((lt_div_iff₀ hc).mp (lt_min_iff.mp hr).2).le
  refine ⟨k,hkL,hmax,hmin,l,⟨hl,ht⟩,he,?_,_,?_,le_rfl⟩
  · intro u hu w hw
    have hp : L * (ν*l) * u^2 ≤ 1 := by
      apply le_trans _ he
      have h' : u ≤ 1+M/ν := by linarith only [hu.2]
      have := hu.1
      gcongr
    apply le_trans _ hkH.le
    unfold H
    have := hw.1
    gcongr
    · exact hu.2
    · exact hw.2
  · positivity

theorem margins {a b s : ℝ} (hb : 0 < b) (h : 15/16*b < a) (hs : 0 < s) :
    0 < s*b/4 ∧ 6*(s*b/4) < 4*s*a - 2*s*b ∧ 6*(s*b/4) < 8*s*a - 6*s*b := by
  have h1 := mul_lt_mul_of_pos_left h hs
  exact ⟨by positivity,by linarith only [h1,mul_pos hs hb],by linarith only [h1]⟩

theorem viscosity_scale {ν : ℝ} (hν : 0 < ν) (c l t : ℝ) :
    gap (ν*l) (ν*t) = ν^2 * gap l t ∧
    theta c (ν*l) (ν*t) = theta (c/ν^8) l t := by
  have he : gap (ν*l) (ν*t) = ν^2 * gap l t := by unfold gap; ring
  refine ⟨he,?_⟩
  unfold theta poleWeight profile
  have hp : 0 < ν^2 * gap l t ↔ 0 < gap l t := mul_pos_iff_of_pos_left (by positivity)
  have hc : c / (ν^2 * gap l t)^4 = c/ν^8/(gap l t)^4 := by
    rw [mul_pow,← pow_mul, show (2*4:ℕ) = 8 by decide]
    simp [div_eq_mul_inv, mul_assoc, mul_comm]
  simp only [he, hp, hc, pow_zero]

end
end PDEControl.NS.Oseen
