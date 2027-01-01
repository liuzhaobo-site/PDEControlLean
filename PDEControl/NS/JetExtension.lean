/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.RCLike.Extend
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PDEControl.NS.JetExtension

-- ============================================================

-- ============================================================

theorem exists_factor_extension
    {V E : Type*}
    [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : V →ₗ[ℝ] E)
    (L : V →ₗ[ℝ] ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ v, ‖L v‖ ≤ C * ‖A v‖) :
    ∃ G : E →L[ℝ] ℝ,
      ‖G‖ ≤ C ∧ ∀ v, G (A v) = L v := by

  have hker : A.ker ≤ L.ker := by
    intro v hv
    have hAv : A v = 0 := LinearMap.mem_ker.mp hv
    have hv' := h v
    rw [hAv, norm_zero, mul_zero] at hv'
    exact LinearMap.mem_ker.mpr
      (norm_eq_zero.mp
        (le_antisymm hv' (norm_nonneg _)))

  let T : A.range →ₗ[ℝ] ℝ :=
    (A.ker.liftQ L hker).comp
      A.quotKerEquivRange.symm.toLinearMap

  have hT (v : V) (hv : A v ∈ A.range) :
      T ⟨A v, hv⟩ = L v := by
    change A.ker.liftQ L hker
      (A.quotKerEquivRange.symm ⟨A v, hv⟩) = L v
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl

  have hTb : ∀ z : A.range, ‖T z‖ ≤ C * ‖z‖ := by
    rintro ⟨z, hz⟩
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hz
    rw [hT]
    exact h v

  let Tc : A.range →L[ℝ] ℝ :=
    T.mkContinuous C hTb

  have hTc : ‖Tc‖ ≤ C :=
    Tc.opNorm_le_bound hC hTb

  obtain ⟨G, hG, hGn⟩ :=
    exists_extension_norm_eq A.range Tc

  refine ⟨G, hGn.le.trans hTc, ?_⟩
  intro v
  let z : A.range := ⟨A v, ⟨v, rfl⟩⟩
  exact (hG z).trans (hT v z.property)

-- ============================================================

-- ============================================================

section PiDual

variable {ι E : Type*}
variable [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def coordinateFunctional
    (G : (ι → E) →L[ℝ] ℝ)
    (i : ι) : E →L[ℝ] ℝ :=
  (G.toLinearMap.comp
    (LinearMap.single ℝ (fun _ : ι => E) i)).mkContinuous
    ‖G‖ (by
      intro x
      change ‖G (Pi.single i x)‖ ≤ ‖G‖ * ‖x‖
      simpa only [Pi.norm_single] using
        G.le_opNorm (Pi.single i x))

@[simp]
theorem coordinateFunctional_apply
    (G : (ι → E) →L[ℝ] ℝ)
    (i : ι) (x : E) :
    coordinateFunctional G i x = G (Pi.single i x) :=
  rfl

theorem coordinateFunctional_norm_le
    (G : (ι → E) →L[ℝ] ℝ)
    (i : ι) :
    ‖coordinateFunctional G i‖ ≤ ‖G‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg G)
  intro x
  rw [coordinateFunctional_apply]
  simpa only [Pi.norm_single] using
    G.le_opNorm (Pi.single i x)

theorem coordinate_sum
    (G : (ι → E) →L[ℝ] ℝ)
    (z : ι → E) :
    G z = ∑ i, coordinateFunctional G i (z i) := by
  have hz : (∑ i, Pi.single i (z i)) = z := by
    ext i
    simp
  calc
    G z = G (∑ i, Pi.single i (z i)) :=
      congrArg (fun x => G x) hz.symm
    _ = ∑ i, G (Pi.single i (z i)) := by
      rw [map_sum]
    _ = ∑ i, coordinateFunctional G i (z i) := by
      simp only [coordinateFunctional_apply]

-- ============================================================

-- ============================================================

theorem exists_unit_approx
    (F : E →L[ℝ] ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ ‖F‖ - ε < F x := by
  by_contra! h

  have hM : 0 ≤ ‖F‖ - ε := by
    simpa using h (0 : E) (by simp)

  have hn : ‖F‖ ≤ ‖F‖ - ε := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hM
    intro x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have hneg := h (-x) (by simp [hx])
      rw [map_neg] at hneg
      linarith
    · exact h x hx.le

  linarith

-- ============================================================

--
-- ∑ i, ‖coordinateFunctional G i‖ ≤ ‖G‖.
-- ============================================================

theorem coordinate_sum_norm_le
    (G : (ι → E) →L[ℝ] ℝ) :
    (∑ i, ‖coordinateFunctional G i‖) ≤ ‖G‖ := by
  classical
  by_contra! h

  let D := coordinateFunctional G
  let N : ℝ := Fintype.card ι
  let δ : ℝ := (∑ i, ‖D i‖) - ‖G‖
  let ε : ℝ := δ / (N + 1)

  have hδ : 0 < δ := sub_pos.mpr h
  have hN : 0 ≤ N := by
    dsimp [N]
    positivity

  have hden : 0 < N + 1 := by linarith
  have hε : 0 < ε := div_pos hδ hden

  choose x hx happrox using
    (fun i : ι => exists_unit_approx (D i) hε)

  have hxnorm : ‖x‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 hx

  have hupper : (∑ i, D i (x i)) ≤ ‖G‖ := by
    change (∑ i, coordinateFunctional G i (x i)) ≤ ‖G‖
    rw [← coordinate_sum]
    exact (le_abs_self (G x)).trans
      (by simpa only [Real.norm_eq_abs] using
        G.unit_le_opNorm x hxnorm)

  have hlower :
      (∑ i, (‖D i‖ - ε)) ≤ ∑ i, D i (x i) :=
    Finset.sum_le_sum (fun i _ => (happrox i).le)

  have hsum :
      (∑ i, ‖D i‖) - N * ε ≤ ‖G‖ := by
    have hh := hlower.trans hupper
    simpa [Finset.sum_sub_distrib, N, nsmul_eq_mul] using hh

  have hεeq : (N + 1) * ε = δ := by
    dsimp only [ε]
    field_simp [ne_of_gt hden]

  change 0 < (∑ i, ‖D i‖) - ‖G‖ at hδ
  change (N + 1) * ε = (∑ i, ‖D i‖) - ‖G‖ at hεeq

  linarith only [hsum, hεeq, hε]

end PiDual

-- ============================================================

-- ============================================================

section RealJets

variable {K V ι : Type*}
variable [TopologicalSpace K] [CompactSpace K]
variable [AddCommGroup V] [Module ℝ V]
variable [Fintype ι]

theorem jet_hahn_banach
    (L : V →ₗ[ℝ] ℝ)
    (J : ι → V →ₗ[ℝ] C(K, ℝ))
    (C : ℝ) (hC : 0 ≤ C)
    (h :
      ∀ (v : V) (B : ℝ), 0 ≤ B →
        (∀ i x, |J i v x| ≤ B) →
        |L v| ≤ C * B) :
    ∃ Li : ι → C(K, ℝ) →L[ℝ] ℝ,
      (∀ v, L v = ∑ i, Li i (J i v)) ∧
      (∑ i, ‖Li i‖) ≤ C ∧
      (∀ i, ‖Li i‖ ≤ C) := by
  classical

  let A : V →ₗ[ℝ] (ι → C(K, ℝ)) :=
    LinearMap.pi J

  have hA : ∀ v, ‖L v‖ ≤ C * ‖A v‖ := by
    intro v
    rw [Real.norm_eq_abs]
    apply h v ‖A v‖ (norm_nonneg _)
    intro i x
    calc
      |J i v x| = ‖J i v x‖ :=
        (Real.norm_eq_abs _).symm
      _ ≤ ‖J i v‖ :=
        ContinuousMap.norm_coe_le_norm (J i v) x
      _ ≤ ‖A v‖ :=
        norm_le_pi_norm (A v) i

  obtain ⟨G, hGn, hG⟩ :=
    exists_factor_extension A L C hC hA

  refine ⟨coordinateFunctional G, ?_, ?_, ?_⟩
  · intro v
    calc
      L v = G (A v) := (hG v).symm
      _ = ∑ i, coordinateFunctional G i (A v i) :=
        coordinate_sum G (A v)
      _ = ∑ i, coordinateFunctional G i (J i v) :=
        rfl
  · exact (coordinate_sum_norm_le G).trans hGn
  · intro i
    exact (coordinateFunctional_norm_le G i).trans hGn

end RealJets

-- ============================================================

-- ============================================================

section Complexification

variable {K : Type*}
variable [TopologicalSpace K] [CompactSpace K]

def realPartLM : C(K, ℂ) →ₗ[ℝ] C(K, ℝ) where
  toFun f :=
    ⟨fun x => (f x).re,
      Complex.continuous_re.comp f.continuous⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro x
    exact Complex.reCLM.map_add (f x) (g x)
  map_smul' r f := by
    apply ContinuousMap.ext
    intro x
    exact Complex.reCLM.map_smul r (f x)

def realPart : C(K, ℂ) →L[ℝ] C(K, ℝ) :=
  realPartLM.mkContinuous 1 (by
    intro f
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg f)).2
    intro x
    change ‖(f x).re‖ ≤ ‖f‖
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm (f x)).trans
      (ContinuousMap.norm_coe_le_norm f x))

@[simp]
theorem realPart_apply (f : C(K, ℂ)) (x : K) :
    realPart f x = (f x).re :=
  rfl

theorem realPart_norm_le (f : C(K, ℂ)) :
    ‖realPart f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).2
  intro x
  rw [realPart_apply, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm (f x)).trans
    (ContinuousMap.norm_coe_le_norm f x)

def realEmbed (f : C(K, ℝ)) : C(K, ℂ) :=
  ⟨fun x => (f x : ℂ),
    Complex.ofRealCLM.continuous.comp f.continuous⟩

omit [CompactSpace K] in
@[simp]
theorem realEmbed_apply (f : C(K, ℝ)) (x : K) :
    realEmbed f x = (f x : ℂ) :=
  rfl

@[simp]
theorem realPart_embed (f : C(K, ℝ)) :
    realPart (realEmbed f) = f := by
  apply ContinuousMap.ext
  intro x
  simp

@[simp]
theorem realPart_I_embed (f : C(K, ℝ)) :
    realPart (Complex.I • realEmbed f) = 0 := by
  apply ContinuousMap.ext
  intro x
  change (Complex.I * (f x : ℂ)).re = 0
  simp [Complex.mul_re]

@[simp]
theorem realEmbed_norm (f : C(K, ℝ)) :
    ‖realEmbed f‖ = ‖f‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg f)).2
    intro x
    simpa only [realEmbed_apply, Complex.norm_real] using
      ContinuousMap.norm_coe_le_norm f x
  · have h := realPart_norm_le (realEmbed f)
    simpa only [realPart_embed] using h

-- ============================================================

-- ============================================================

def complexify
    (L : C(K, ℝ) →L[ℝ] ℝ) :
    C(K, ℂ) →L[ℂ] ℂ :=
  StrongDual.extendRCLike (𝕜 := ℂ) (L.comp realPart)

@[simp]
theorem complexify_real
    (L : C(K, ℝ) →L[ℝ] ℝ)
    (f : C(K, ℝ)) :
    complexify L (realEmbed f) = (L f : ℂ) := by
  unfold complexify
  rw [StrongDual.extendRCLike_apply]
  change (L (realPart (realEmbed f)) : ℂ) -
    Complex.I *
      (L (realPart (Complex.I • realEmbed f)) : ℂ) =
        (L f : ℂ)
  simp

theorem complexify_norm
    (L : C(K, ℝ) →L[ℝ] ℝ) :
    ‖complexify L‖ = ‖L‖ := by
  apply le_antisymm
  · rw [complexify, StrongDual.norm_extendRCLike]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
    intro f
    change ‖L (realPart f)‖ ≤ ‖L‖ * ‖f‖
    exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left
        (realPart_norm_le f) (norm_nonneg L))
  · apply L.opNorm_le_bound (norm_nonneg _)
    intro f
    have h := (complexify L).le_opNorm (realEmbed f)
    simpa only [complexify_real, realEmbed_norm,
      Complex.norm_real] using h

end Complexification

-- ============================================================

-- ============================================================

theorem jet_hahn_banach_complex
    {K V ι : Type*}
    [TopologicalSpace K] [CompactSpace K]
    [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (L : V →ₗ[ℝ] ℝ)
    (J : ι → V →ₗ[ℝ] C(K, ℝ))
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (v : V) (B : ℝ), 0 ≤ B →
      (∀ i x, |J i v x| ≤ B) → |L v| ≤ C * B) :
    ∃ (Li : ι → C(K, ℝ) →L[ℝ] ℝ)
      (Mi : ι → C(K, ℂ) →L[ℂ] ℂ),
      (∀ v, L v = ∑ i, Li i (J i v)) ∧
      (∀ i f, Mi i (realEmbed f) = (Li i f : ℂ)) ∧
      (∀ i, ‖Mi i‖ = ‖Li i‖) ∧
      (∑ i, ‖Mi i‖) ≤ C ∧
      (∀ i, ‖Mi i‖ ≤ C) := by
  obtain ⟨Li, hLi, hsum, hnorm⟩ :=
    jet_hahn_banach L J C hC h
  refine ⟨Li, fun i => complexify (Li i), hLi,
    ?_, ?_, ?_, ?_⟩
  · intro i f
    exact complexify_real (Li i) f
  · intro i
    exact complexify_norm (Li i)
  · simpa only [complexify_norm] using hsum
  · intro i
    simpa only [complexify_norm] using hnorm i

end PDEControl.NS.JetExtension
end
