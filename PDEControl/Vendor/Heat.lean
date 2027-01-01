/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Leiva, Walid Zouhair, Mozhgan
   entekhabi Entekhabi, Euro Lucena Delgado, "Approximate controllability of semi-linear heat
   equation with Non-instantaneous impulses, memory and delay", arXiv:2008.02094,
   https://arxiv.org/abs/2008.02094. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PDEControl.Vendor.SineCosineSeries
public import PDEControl.Vendor.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public section

noncomputable section

namespace Papers.arxiv_2008_02094

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace NNReal Real Topology

/-! ### State space and identification with the 1D open box -/

/-- The state Hilbert space $\mathcal{X} = L^2(0, \pi)$ of the 1D Dirichlet heat equation. -/
abbrev HeatState : Type :=
  Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi))

/-! ### Orthonormal Dirichlet sine basis on $L^2(0, \pi)$ -/

private def sineModeFn (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.sin (((n + 1 : ℕ) : ℝ) * x)

private lemma memLp_sineModeFn (n : ℕ) :
    MemLp (sineModeFn n) 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
  have hc : Continuous (sineModeFn n) := by
    unfold sineModeFn
    fun_prop
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  exact ((hc.pow 2).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self

private def sineModeLp (n : ℕ) : HeatState :=
  (memLp_sineModeFn n).toLp (sineModeFn n)

private lemma orthonormal_sineModeLp : Orthonormal ℝ sineModeLp := by
  refine orthonormal_iff_ite.2 fun m n ↦ ?_
  rw [L2.inner_def]
  have hae :
      (fun x ↦ ⟪sineModeLp m x, sineModeLp n x⟫_ℝ) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)]
      fun x ↦ (2 / Real.pi) *
        (Real.sin (((m : ℝ) + 1) * x) * Real.sin (((n : ℝ) + 1) * x)) := by
    filter_upwards [(memLp_sineModeFn m).coeFn_toLp, (memLp_sineModeFn n).coeFn_toLp]
      with x hm hn
    change ⟪(memLp_sineModeFn m).toLp (sineModeFn m) x,
      (memLp_sineModeFn n).toLp (sineModeFn n) x⟫_ℝ = _
    rw [hm, hn, RCLike.inner_apply, conj_trivial]
    calc sineModeFn n x * sineModeFn m x
        = (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) *
            (Real.sin (((m : ℝ) + 1) * x) * Real.sin (((n : ℝ) + 1) * x)) := by
          simp only [sineModeFn, Nat.cast_add, Nat.cast_one]
          ring
      _ = (2 / Real.pi) *
            (Real.sin (((m : ℝ) + 1) * x) * Real.sin (((n : ℝ) + 1) * x)) := by
          rw [Real.mul_self_sqrt (by positivity)]
  rw [integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_const_mul]
  exact TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ m n

private lemma orthogonal_span_sineModeLp_eq_bot :
    (Submodule.span ℝ (Set.range sineModeLp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  apply Lp.ext
  have hf_int : IntegrableOn f (Set.Ioc 0 Real.pi) MeasureTheory.volume :=
    ((Lp.memLp f).integrable one_le_two).mono_measure
      MeasureTheory.restrict_Ioo_eq_restrict_Ioc.symm.le
  have hzero : ∀ k : ℕ, 0 < k →
      ∫ x in (0 : ℝ)..Real.pi, f x * Real.sin (k * Real.pi * (x - 0) / (Real.pi - 0)) = 0 := by
    intro k hk
    have hinner : ⟪sineModeLp (k - 1), f⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨k - 1, rfl⟩)
    have hae :
        (fun x ↦ ⟪sineModeLp (k - 1) x, f x⟫_ℝ) =ᵐ[
          MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)]
        fun x ↦ Real.sqrt (2 / Real.pi) *
          (f x * Real.sin (k * Real.pi * (x - 0) / (Real.pi - 0))) := by
      filter_upwards [(memLp_sineModeFn (k - 1)).coeFn_toLp] with x hx
      change ⟪(memLp_sineModeFn (k - 1)).toLp (sineModeFn (k - 1)) x, f x⟫_ℝ = _
      rw [hx, RCLike.inner_apply, conj_trivial, sineModeFn]
      have hk_nat : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have harg : (k : ℝ) * Real.pi * (x - 0) / (Real.pi - 0) = (k : ℝ) * x := by
        rw [sub_zero, sub_zero, mul_right_comm, mul_div_cancel_right₀ _ Real.pi_ne_zero]
      rw [hk_nat, harg]
      ring
    rw [L2.inner_def, integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_const_mul,
      mul_eq_zero] at hinner
    exact hinner.resolve_left (Real.sqrt_pos.2 (by positivity)).ne'
  have hf_ae := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hf_int hzero
  have hf_ae' :
      (⇑f : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)] 0 :=
    hf_ae.filter_mono
      (le_of_eq (congrArg MeasureTheory.ae MeasureTheory.restrict_Ioo_eq_restrict_Ioc))
  exact hf_ae'.trans (Lp.coeFn_zero ℝ 2 _).symm

/-- The $L^2(0, \pi)$-normalized Dirichlet sine Hilbert basis
$\phi_n(\xi) = \sqrt{2/\pi} \sin((n+1)\xi)$ for $n \in \mathbb{N}$. -/
def sineBasis : HilbertBasis ℕ ℝ HeatState :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_sineModeLp orthogonal_span_sineModeLp_eq_bot

/-- Almost-everywhere formula for the $n$-th Dirichlet sine basis vector:
$\phi_n(x) = \sqrt{2/\pi} \sin((n+1)x)$ on $(0, \pi)$. -/
theorem sineBasis_ae_eq (n : ℕ) :
    ⇑(sineBasis n) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)]
      fun x ↦ Real.sqrt (2 / Real.pi) * Real.sin (((n + 1 : ℕ) : ℝ) * x) := by
  have hcoe : sineBasis n = sineModeLp n :=
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot
      orthonormal_sineModeLp orthogonal_span_sineModeLp_eq_bot) n
  rw [hcoe]
  exact (memLp_sineModeFn n).coeFn_toLp
/-- A valid interior control region $\theta \subseteq [0, \pi]$: nonempty and open in the
subspace topology of $[0, \pi]$. -/
@[expose] def IsControlRegion (θ : Set ℝ) : Prop :=
  θ ⊆ Set.Icc 0 Real.pi ∧ θ.Nonempty ∧
    IsOpen ((Subtype.val : Set.Icc (0 : ℝ) Real.pi → ℝ) ⁻¹' θ)

/-- Definitional characterization of `IsControlRegion`. -/
theorem isControlRegion_def (θ : Set ℝ) :
    IsControlRegion θ ↔
      θ ⊆ Set.Icc 0 Real.pi ∧ θ.Nonempty ∧
        IsOpen ((Subtype.val : Set.Icc (0 : ℝ) Real.pi → ℝ) ⁻¹' θ) := Iff.rfl

/-- Every control region $\theta \subseteq [0, \pi]$ is a measurable subset of $\mathbb{R}$. -/
theorem IsControlRegion.measurableSet {θ : Set ℝ} (hθ : IsControlRegion θ) : MeasurableSet θ := by
  rcases isOpen_induced_iff.mp hθ.2.2 with ⟨U, hU, hpre⟩
  have hU_eq : θ = U ∩ Set.Icc 0 Real.pi := by
    ext x
    constructor
    · intro hx
      have hxIcc : x ∈ Set.Icc 0 Real.pi := hθ.1 hx
      have hx' : (⟨x, hxIcc⟩ : Set.Icc (0 : ℝ) Real.pi) ∈ Subtype.val ⁻¹' U := by
        rw [hpre]; exact hx
      exact ⟨hx', hxIcc⟩
    · rintro ⟨hxU, hxIcc⟩
      have hx' : (⟨x, hxIcc⟩ : Set.Icc (0 : ℝ) Real.pi) ∈ Subtype.val ⁻¹' θ := by
        rw [← hpre]; exact hxU
      exact hx'
  rw [hU_eq]
  exact hU.measurableSet.inter measurableSet_Icc

/-- The distributed interior control operator $B_\theta : L^2(0, \pi) \to_L L^2(0, \pi)$ acting
by pointwise multiplication with $\mathbf{1}_\theta$. -/
def controlOp (θ : Set ℝ) (hθ : MeasurableSet θ) : HeatState →L[ℝ] HeatState :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).indicator hθ.nullMeasurableSet).toLp (θ.indicator f)
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        filter_upwards
          [((Lp.memLp (f + g)).indicator hθ.nullMeasurableSet).coeFn_toLp,
            Lp.coeFn_add ((Lp.memLp f).indicator hθ.nullMeasurableSet |>.toLp (θ.indicator f))
              ((Lp.memLp g).indicator hθ.nullMeasurableSet |>.toLp (θ.indicator g)),
            ((Lp.memLp f).indicator hθ.nullMeasurableSet).coeFn_toLp,
            ((Lp.memLp g).indicator hθ.nullMeasurableSet).coeFn_toLp,
            Lp.coeFn_add f g] with x hfg hsum hf hg hadd
        rw [hfg, hsum, Pi.add_apply, hf, hg]
        by_cases hx : x ∈ θ
        · simp only [Set.indicator_of_mem hx, hadd, Pi.add_apply]
        · simp only [Set.indicator_of_notMem hx, add_zero]
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        filter_upwards
          [((Lp.memLp (c • f)).indicator hθ.nullMeasurableSet).coeFn_toLp,
            Lp.coeFn_smul c ((Lp.memLp f).indicator hθ.nullMeasurableSet |>.toLp (θ.indicator f)),
            ((Lp.memLp f).indicator hθ.nullMeasurableSet).coeFn_toLp,
            Lp.coeFn_smul c f] with x hcf hsmul hf hsf
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf]
        by_cases hx : x ∈ θ
        · simp only [Set.indicator_of_mem hx, hsf, Pi.smul_apply]
        · simp only [Set.indicator_of_notMem hx, smul_zero] }
    1
    (fun f ↦ by
      rw [one_mul]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [((Lp.memLp f).indicator hθ.nullMeasurableSet).coeFn_toLp] with x hx
      change ‖((Lp.memLp f).indicator hθ.nullMeasurableSet).toLp (θ.indicator f) x‖ ≤ ‖f x‖
      rw [hx]
      by_cases hxθ : x ∈ θ <;> simp [hxθ])

/-- Almost-everywhere action of `controlOp θ hθ` as multiplication by $\mathbf{1}_\theta$. -/
theorem controlOp_ae_eq (θ : Set ℝ) (hθ : MeasurableSet θ) (f : HeatState) :
    ⇑(controlOp θ hθ f) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)]
      θ.indicator f :=
  ((Lp.memLp f).indicator hθ.nullMeasurableSet).coeFn_toLp

/-- Operator norm bound $\|B_\theta\| \le 1$. -/
theorem norm_controlOp_le (θ : Set ℝ) (hθ : MeasurableSet θ) : ‖controlOp θ hθ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Self-adjointness $B_\theta^* = B_\theta$ of the interior control operator on $L^2(0, \pi)$. -/
theorem controlOp_adjoint (θ : Set ℝ) (hθ : MeasurableSet θ) :
    (controlOp θ hθ).adjoint = controlOp θ hθ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [controlOp_ae_eq θ hθ f, controlOp_ae_eq θ hθ g] with x hf hg
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
  by_cases hx : x ∈ θ <;> simp [hx]

/-- Every Dirichlet sine basis vector has nonzero image under $B_\theta$ whenever $\theta$ is a
valid control region. -/
theorem controlOp_sineBasis_ne_zero {θ : Set ℝ} (hθ : IsControlRegion θ) (n : ℕ) :
    controlOp θ hθ.measurableSet (sineBasis n) ≠ 0 := by
  rcases isOpen_induced_iff.mp hθ.2.2 with ⟨U, hU, hpre⟩
  have hU_eq : θ = U ∩ Set.Icc 0 Real.pi := by
    ext x
    constructor
    · intro hx
      have hxIcc : x ∈ Set.Icc 0 Real.pi := hθ.1 hx
      have hx' : (⟨x, hxIcc⟩ : Set.Icc (0 : ℝ) Real.pi) ∈ Subtype.val ⁻¹' U := by
        rw [hpre]; exact hx
      exact ⟨hx', hxIcc⟩
    · rintro ⟨hxU, hxIcc⟩
      have hx' : (⟨x, hxIcc⟩ : Set.Icc (0 : ℝ) Real.pi) ∈ Subtype.val ⁻¹' θ := by
        rw [← hpre]; exact hxU
      exact hx'
  obtain ⟨x₀, hx₀⟩ := hθ.2.1
  have hx₀U : x₀ ∈ U := (hU_eq ▸ hx₀).1
  have hx₀Icc : x₀ ∈ Set.Icc 0 Real.pi := hθ.1 hx₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  have hnonempty_Ioo : (U ∩ Set.Ioo 0 Real.pi).Nonempty := by
    by_cases hx₀0 : x₀ = 0
    · refine ⟨min (r / 2) (Real.pi / 2), hr_sub ?_, ?_⟩
      · rw [Metric.mem_ball, hx₀0, Real.dist_eq, sub_zero,
          abs_of_pos (lt_min (half_pos hr_pos) (half_pos Real.pi_pos))]
        exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
      · exact ⟨lt_min (half_pos hr_pos) (half_pos Real.pi_pos),
          (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)⟩
    · by_cases hx₀pi : x₀ = Real.pi
      · refine ⟨Real.pi - min (r / 2) (Real.pi / 2), hr_sub ?_, ?_⟩
        · rw [Metric.mem_ball, hx₀pi, Real.dist_eq, sub_sub_cancel_left, abs_neg,
            abs_of_pos (lt_min (half_pos hr_pos) (half_pos Real.pi_pos))]
          exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
        · exact ⟨sub_pos.mpr ((min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)),
            sub_lt_self _ (lt_min (half_pos hr_pos) (half_pos Real.pi_pos))⟩
      · exact ⟨x₀, hx₀U, lt_of_le_of_ne hx₀Icc.1 (Ne.symm hx₀0), lt_of_le_of_ne hx₀Icc.2 hx₀pi⟩
  obtain ⟨y₀, hy₀U, hy₀Ioo⟩ := hnonempty_Ioo
  have hopen : IsOpen (U ∩ Set.Ioo 0 Real.pi) := hU.inter isOpen_Ioo
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen y₀ ⟨hy₀U, hy₀Ioo⟩
  let a : ℝ := y₀ - δ / 2
  let b : ℝ := y₀ + δ / 2
  have hab : a < b := by dsimp [a, b]; linarith
  have hIoo_sub : Set.Ioo a b ⊆ U ∩ Set.Ioo 0 Real.pi := fun y hy ↦ hδ_sub <| by
    dsimp only [a, b] at hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have hIoo_sub_θ : Set.Ioo a b ⊆ θ := fun y hy ↦ by
    have := hIoo_sub hy
    rw [hU_eq]
    exact ⟨this.1, Set.Ioo_subset_Icc_self this.2⟩
  have hIoo_sub_0pi : Set.Ioo a b ⊆ Set.Ioo 0 Real.pi := fun y hy ↦ (hIoo_sub hy).2
  let g : ℝ → ℝ := fun x ↦ (Real.sqrt (2 / Real.pi) * Real.sin (((n + 1 : ℕ) : ℝ) * x)) ^ 2
  have hg_cont : Continuous g := by fun_prop
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ sq_nonneg _
  have hpos_pt : ∃ z ∈ Set.Ioo a b, 0 < g z := by
    by_contra hnone
    push Not at hnone
    have hsin0 : ∀ z ∈ Set.Ioo a b, Real.sin (((n + 1 : ℕ) : ℝ) * z) = 0 := fun z hz ↦ by
      have hgz0 : g z = 0 := le_antisymm (hnone z hz) (hg_nonneg z)
      have hmul0 : Real.sqrt (2 / Real.pi) * Real.sin (((n + 1 : ℕ) : ℝ) * z) = 0 :=
        sq_eq_zero_iff.mp hgz0
      exact (mul_eq_zero.mp hmul0).resolve_left
        (Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)).ne'
    have hderiv0 : ∀ z ∈ Set.Ioo a b,
        deriv (fun t : ℝ ↦ Real.sin (((n + 1 : ℕ) : ℝ) * t)) z = 0 := fun z hz ↦ by
      have h_eq : (fun t : ℝ ↦ Real.sin (((n + 1 : ℕ) : ℝ) * t)) =ᶠ[𝓝 z] fun _ ↦ 0 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hz) hsin0
      rw [h_eq.deriv_eq, deriv_const]
    have hcos0 := hderiv0 y₀ ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have hder : HasDerivAt (fun t : ℝ ↦ Real.sin (((n + 1 : ℕ) : ℝ) * t))
        (Real.cos (((n + 1 : ℕ) : ℝ) * y₀) * ((n + 1 : ℕ) : ℝ)) y₀ := by
      simpa using ((hasDerivAt_id y₀).const_mul ((n + 1 : ℕ) : ℝ)).sin
    rw [hder.deriv, mul_eq_zero] at hcos0
    have hcos_eq0 : Real.cos (((n + 1 : ℕ) : ℝ) * y₀) = 0 :=
      hcos0.resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hsin_eq0 : Real.sin (((n + 1 : ℕ) : ℝ) * y₀) = 0 :=
      hsin0 y₀ ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have h1 := Real.sin_sq_add_cos_sq (((n + 1 : ℕ) : ℝ) * y₀)
    rw [hsin_eq0, hcos_eq0] at h1
    norm_num at h1
  obtain ⟨z, hz, hgz_pos⟩ := hpos_pt
  have hint_pos : 0 < ∫ x in Set.Ioo a b, g x := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
    exact intervalIntegral.integral_pos hab hg_cont.continuousOn
      (fun x _ ↦ hg_nonneg x) ⟨z, Set.Ioo_subset_Icc_self hz, hgz_pos⟩
  intro hzero
  have hint_zero : ∫ x in Set.Ioo a b, g x = 0 := by
    have h_ae : (fun x ↦ g x) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] fun _ ↦ 0 := by
      have hcoe0 : ⇑(0 : HeatState) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)]
          fun _ ↦ 0 := Lp.coeFn_zero ℝ 2 _
      have hae_ctrl :=
        ae_restrict_of_ae_restrict_of_subset hIoo_sub_0pi
          (controlOp_ae_eq θ hθ.measurableSet (sineBasis n))
      have hae_sin := ae_restrict_of_ae_restrict_of_subset hIoo_sub_0pi (sineBasis_ae_eq n)
      have hae_z := ae_restrict_of_ae_restrict_of_subset hIoo_sub_0pi hcoe0
      filter_upwards [hae_ctrl, hae_sin, hae_z, ae_restrict_mem measurableSet_Ioo]
        with x hc hs hz' hxab
      rw [hzero, hz', Set.indicator_of_mem (hIoo_sub_θ hxab), hs] at hc
      dsimp only [g]
      rw [← hc]
      norm_num
    rw [integral_congr_ae h_ae, integral_zero]
  exact hint_pos.ne' hint_zero

end Papers.arxiv_2008_02094

end
