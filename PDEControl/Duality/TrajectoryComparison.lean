module
public import PDEControl.Duality.HeatScalar
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PDEControl.NS.D47_GronwallAC
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open Set Real MeasureTheory Filter
open scoped NNReal
open PDEControl.NS.D47_GronwallAC
theorem spatial_gronwall {a x d : ℝ} {f g : ℝ → ℝ} (hx : a ≤ x)
    (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ t ∈ Icc a x, 0 ≤ g t)
    (hb : ∀ t ∈ Icc a x, f t ≤ d + ∫ y in a..t, f y * g y) :
    f x ≤ d * exp (∫ t in a..x, g t) := by
  let Y (t : ℝ) := d + ∫ s in a..t, f s * g s
  have hc := hf.mul hg
  have ac : AbsolutelyContinuousOnInterval Y a x := by
    have hI := (hc.intervalIntegrable a x).absolutelyContinuousOnInterval_intervalIntegral
      (c := a) (by simp)
    exact ((LipschitzWith.const d).comp_absolutelyContinuousOnInterval hI).add hI
  have cmp : ∀ᵐ t ∂volume, t ∈ Icc a x → deriv Y t ≤ g t * Y t + 0 := by
    refine Eventually.of_forall fun t ht => ?_
    have ht' : HasDerivAt Y (f t * g t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add d
    rw [ht'.deriv, add_zero, mul_comm]
    exact mul_le_mul_of_nonneg_left (hb t ht) (hn t ht)
  have h := d3_gronwall_AC hx Y g (fun _ => 0) ac (hg.intervalIntegrable _ _)
    intervalIntegrable_const (Eventually.of_forall hn) (by simp) cmp
  apply (hb x ⟨hx,le_rfl⟩).trans
  simpa [Y,mul_comm d] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b t : ℝ} {u v : ℝ → E} {K : ℝ≥0}

-- Compare scalar and vector difference quotients, even at a zero of the path.
private theorem normComparison {D : ℝ → E} {r : ℝ → ℝ}
    (hab : a ≤ b) (hu : AbsolutelyContinuousOnInterval u a b)
    (hr : IntervalIntegrable r volume a b)
    (hd : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt u (D s) s ∧
      0 ≤ r s ∧ ‖D s‖ ≤ K * ‖u s‖ + r s) :
    ‖u b‖ ≤ exp ((b-a) * (K:ℝ)) * (‖u a‖ + ∫ s in a..b, r s) := by
  let N (s : ℝ) := ‖u s‖
  have ac : AbsolutelyContinuousOnInterval N a b :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hu
  rw [ae_restrict_iff' measurableSet_Icc] at hd
  have cmp : ∀ᵐ s ∂volume, s ∈ Icc a b → deriv N s ≤ K * N s + r s := by
    filter_upwards [ac.ae_differentiableAt, hd] with s hs h hs'
    obtain ⟨du,_,bound⟩ := h hs'
    have dn := (hs (by rwa [uIcc_of_le hab])).hasDerivAt
    refine le_trans (le_trans (le_abs_self _) ?_) bound
    apply le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope.mp dn).norm
      (hasDerivAt_iff_tendsto_slope.mp du).norm
    refine Eventually.of_forall fun y => ?_
    change ‖slope N s y‖ ≤ ‖slope u s y‖
    rw [slope_def_module,slope_def_module,norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (norm_nonneg _)
  have h := d3_gronwall_AC hab N (fun _ => K) r ac intervalIntegrable_const hr
    (by simp) (hd.mono fun s h hs => (h hs).2.1) cmp
  simpa [N,smul_eq_mul] using h

theorem trial_increment {r : ℝ → ℝ} {d : ℝ → E}
    (hab : a ≤ b) (hu : AbsolutelyContinuousOnInterval u a b)
    (hr : IntervalIntegrable r volume a b)
    (hd : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt u (d s) s ∧ ‖d s‖ ≤ r s) :
    ‖u b‖ ≤ ‖u a‖ + ∫ s in a..b, r s := by
  have cmp := normComparison (K := 0) (D := d) hab hu hr (hd.mono fun s h =>
    ⟨h.1,(norm_nonneg _).trans h.2,by simpa using h.2⟩)
  simpa using cmp

theorem trial_gronwall {f g : ℝ → E → E}
    (ht : t ∈ Icc a b)
    (hu : AbsolutelyContinuousOnInterval u a b) (hv : AbsolutelyContinuousOnInterval v a b)
    (hf : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt u (f s (u s)) s)
    (hg : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt v (g s (v s)) s)
    (hl : ∀ᵐ s ∂volume.restrict (Icc a b), LipschitzWith K (f s))
    (hi : IntegrableOn (fun s => ‖f s (v s) - g s (v s)‖) (Icc a b)) :
    ‖u t - v t‖ ≤ (‖u a - v a‖ + ∫ s in Icc a b, ‖f s (v s) - g s (v s)‖) *
      exp ((b-a) * (K:ℝ)) := by
  let err (s : ℝ) := ‖f s (v s) - g s (v s)‖
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have sub' : uIcc a t ⊆ uIcc a b := by
    rwa [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
  have hi' : IntervalIntegrable err volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hi.mono_set sub)
  have cmp := normComparison (K := K) (D := fun s => f s (u s) - g s (v s))
    ht.1 ((hu.mono sub').sub (hv.mono sub')) hi' (by
      apply ae_restrict_of_ae_restrict_of_subset sub
      filter_upwards [hf,hg,hl] with s h₁ h₂ h₃
      exact ⟨h₁.sub h₂,norm_nonneg _,(norm_sub_le_norm_sub_add_norm_sub _ (f s (v s)) _).trans
        (add_le_add_left (h₃.norm_sub_le _ _) _)⟩)
  rw [intervalIntegral.integral_of_le ht.1, mul_comm] at cmp
  refine cmp.trans (mul_le_mul (add_le_add_right ?_ _) (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (sub_le_sub ht.2 le_rfl) K.coe_nonneg))
    (exp_pos _).le (add_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)))
  exact setIntegral_mono_set hi (ae_of_all _ fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ h => sub (Ioc_subset_Icc_self h))

end PDEControl.Duality
