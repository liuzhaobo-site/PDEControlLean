/- Modified by PDEControlLean. Includes adapted material. See NOTICE.md for attribution and changes. -/
module
public import PDEControl.Duality.Generator
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PDEControl.Duality
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Extend an orbit by clamping time to the prescribed interval. -/
def ShiftFamily.orbitExtension {T : ℝ} (R : ShiftFamily H) (hT : 0 ≤ T)
    (f : H) (τ : ℝ) := R.homogeneous (projIcc 0 T hT τ) f

/-- Continuity of the extended orbit. -/
theorem ShiftFamily.orbitExtension_cont {T : ℝ} (R : ShiftFamily H)
    (hT : 0 ≤ T) (f : H) : Continuous (R.orbitExtension hT f) :=
  (continuousOn_iff_continuous_domRestrict.mp (R.homogeneous_continuous hT f)).comp continuous_projIcc

omit [CompleteSpace H] in
/-- Recover the orbit on the time interval. -/
theorem ShiftFamily.orbitExtension_eq {T : ℝ} (R : ShiftFamily H) (hT : 0 ≤ T)
    (f : H) {τ : ℝ} (hτ : τ ∈ Icc 0 T) : R.orbitExtension hT f τ = R.homogeneous τ f := by
  simp [orbitExtension,projIcc_of_mem hT hτ]

/-- Fixed interval Duhamel convolution for a separable source. -/
def ShiftFamily.forcedOrbit {T : ℝ} (R : ShiftFamily H) (hT : 0 ≤ T)
    (a : ℝ → ℝ) (f : H) (t : ℝ) :=
  ∫ τ in (0:ℝ)..T, a (t-τ) • R.orbitExtension hT f τ

/-- Differentiate the convolution through its scalar time profile. -/
theorem ShiftFamily.forcedOrbit_deriv {T : ℝ} (R : ShiftFamily H) (hT : 0 ≤ T)
    (a : ℝ → ℝ) (ha' : Differentiable ℝ a) (hd : Continuous (deriv a))
    (f : H) (t : ℝ) :
    HasDerivAt (R.forcedOrbit hT a f) (R.forcedOrbit hT (deriv a) f t) t := by
  have ha := ha'.continuous
  let y := R.orbitExtension hT f
  let F := fun s τ => a (s-τ) • y τ
  let D := fun s τ => deriv a (s-τ) • y τ
  have hy : Continuous y := R.orbitExtension_cont hT f
  have hF (s : ℝ) : Continuous (F s) := (ha.comp (continuous_const.sub continuous_id)).smul hy
  have hD : Continuous (Function.uncurry D) :=
    (hd.comp (continuous_fst.sub continuous_snd)).smul (hy.comp continuous_snd)
  have ht : Icc (t-1) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (s := Icc (t-1) (t+1) ×ˢ uIcc 0 T) hD.continuousOn
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (bound := fun _ => C) ht (.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).intervalIntegrable 0 T)
    ((hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (.of_forall fun τ hτ s hs => hC (s,τ) ⟨hs,uIoc_subset_uIcc hτ⟩) intervalIntegrable_const ?_).2
  apply Eventually.of_forall
  intro τ _ s _
  have da := ((ha' (s-τ)).hasDerivAt.comp s ((hasDerivAt_id s).sub_const τ)).smul_const (y τ)
  simpa [F,D] using da

omit [CompleteSpace H] in
/-- Causal input yields zero initial state. -/
theorem ShiftFamily.forcedOrbit_initial {T : ℝ} (R : ShiftFamily H) (hT : 0 ≤ T)
    (a : ℝ → ℝ) (hz : ∀ s ≤ 0, a s = 0) (f : H) : R.forcedOrbit hT a f 0 = 0 := by
  unfold forcedOrbit
  calc
    _ = ∫ _ in (0:ℝ)..T, (0 : H) := intervalIntegral.integral_congr ?_
    _ = 0 := by simp
  intro τ hτ
  change a (0-τ) • R.orbitExtension hT f τ = 0
  rw [hz _ (sub_nonpos.mpr (uIcc_of_le hT ▸ hτ).1), zero_smul]

/-- Duhamel trajectory belongs to the generator domain and solves the forced equation. -/
theorem ShiftFamily.forcedOrbit_graph {T : ℝ} (R : ShiftFamily H) (hT : 0 ≤ T)
    (a : ℝ → ℝ) (ha : Differentiable ℝ a) (hd' : Continuous (deriv a))
    (hz : ∀ s ≤ 0, a s = 0) (f : H) {t : ℝ} (ht : t ∈ Icc 0 T) :
    R.forcedOrbit hT a f t = R.G (a t • f - R.forcedOrbit hT (deriv a) f t) := by
  let F := R.orbitExtension hT f
  let G := R.orbitExtension hT (R.G f)
  let w := fun u => a (t-u)
  let d := fun u => deriv a (t-u)
  have hF : Continuous F := R.orbitExtension_cont hT f
  have hG : Continuous G := R.orbitExtension_cont hT _
  have hw : Continuous w := ha.continuous.comp (continuous_const.sub continuous_id)
  have hd : Continuous d := hd'.comp (continuous_const.sub continuous_id)
  have hg (u : ℝ) (hu : u ∈ Icc 0 T) : G u = R.G (F u) := by
    unfold G F
    rw [R.orbitExtension_eq hT _ hu,R.orbitExtension_eq hT _ hu,R.homogeneous_commute hu.1]
  have dG (u : ℝ) (hu : u ∈ Ioo 0 T) : HasDerivAt G (-F u) u := by
    have H := R.homogeneous_derivative hT (Ioo_subset_Icc_self hu) f
    unfold F
    rw [R.orbitExtension_eq hT _ (Ioo_subset_Icc_self hu)]
    exact (H.congr_of_mem (fun v hv => R.orbitExtension_eq hT _ hv) (Ioo_subset_Icc_self hu)).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)
  have dw (u : ℝ) : HasDerivAt w (-(d u)) u := by
    have H := (ha (t-u)).hasDerivAt.comp u ((hasDerivAt_id u).const_sub t)
    simpa [w,d,Function.comp_def] using H
  have dp (u : ℝ) (hu : u ∈ Ioo 0 T) : HasDerivAt (fun v => w v • G v)
      (-(w u • F u) - d u • G u) u := by
    convert (dw u).smul (dG u hu) using 1
    simp [sub_eq_add_neg]
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT (hw.smul hG).continuousOn dp
    (((hw.smul hF).neg.sub (hd.smul hG)).intervalIntegrable 0 T)
  have he : w T = 0 := hz _ (sub_nonpos.mpr ht.2)
  have h₀ : G 0 = R.G f := (R.orbitExtension_eq hT _ ⟨le_rfl,hT⟩).trans (R.homogeneous_zero _)
  change _ = w T • G T-w 0 • G 0 at E
  rw [he,zero_smul,show w 0 = a t by simp [w],h₀,zero_sub,
    intervalIntegral.integral_sub (f := fun u => -(w u • F u)) (g := fun u => d u • G u)
      ((hw.smul hF).neg.intervalIntegrable _ _) ((hd.smul hG).intervalIntegrable _ _),
    intervalIntegral.integral_neg] at E
  have reg : (∫ u in (0:ℝ)..T, d u • G u) = R.G (∫ u in (0:ℝ)..T, d u • F u) := by
    calc
      _ = ∫ u in (0:ℝ)..T, R.G (d u • F u) := intervalIntegral.integral_congr (by
        intro u hu; change d u • G u = R.G (d u • F u); rw [map_smul,hg u (uIcc_of_le hT ▸ hu)])
      _ = _ := R.G.intervalIntegral_comp_comm ((hd.smul hF).intervalIntegrable 0 T)
  rw [map_sub,map_smul]
  change (∫ u in (0:ℝ)..T, w u • F u) = a t • R.G f - R.G (∫ u in (0:ℝ)..T, d u • F u)
  rw [← reg]
  linear_combination (norm := abel) -E

end PDEControl.Duality
