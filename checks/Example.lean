import PDEControl

open PDEControl.Duality
variable {E H U : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

example (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) (C : ℝ) (hC : 0 ≤ C) :
    (∀ φ, ‖A φ‖ ≤ C * ‖B φ‖) ↔
      ∀ z : H, ∃ g : U, ‖g‖ ≤ C * ‖z‖ ∧
        ∀ φ, inner ℝ g (B φ) = -inner ℝ z (A φ) :=
  observability_iff_control A B C hC

example (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ φ, ‖A φ‖ ≤ C * ‖B φ‖) :
    ∃ L : H →L[ℝ] U, ‖L‖ ≤ C ∧ (∀ z φ, inner ℝ (L z) (B φ) = -inner ℝ z (A φ)) ∧
      ∀ z, L z ∈ (LinearMap.range B).topologicalClosure :=
  linear_observation A B hC h

-- One prescribed initial datum.
example (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ φ, ‖A φ‖ ≤ C * ‖B φ‖) (z : H) :
    ∃ g : U, ‖g‖ ≤ C * ‖z‖ ∧ ∀ φ, inner ℝ g (B φ) = -inner ℝ z (A φ) :=
  observability_implies_control A B C hC h z

-- A concrete check of both the sign and the constant for identical maps.
example (B : E →ₗ[ℝ] U) (z : U) :
    ∃ g : U, ‖g‖ ≤ 1 * ‖z‖ ∧ ∀ φ, inner ℝ g (B φ) = -inner ℝ z (B φ) :=
  observability_implies_control B B 1 zero_le_one (by intro φ; simp) z

-- A scalar test functional, including the case of a noninjective test map.
example (F : E →ₗ[ℝ] ℝ) (B : E →ₗ[ℝ] U) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ φ, |F φ| ≤ C * ‖B φ‖) :
    ∃ z : U, z ∈ closure (Set.range B) ∧ ‖z‖ ≤ C ∧ ∀ φ, F φ = inner ℝ z (B φ) :=
  test_dual F B hc h

section TerminalExamples
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [CompleteSpace H]

example (S : H →L[ℝ] X) (K : U →L[ℝ] X) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ φ, ‖S.adjoint φ‖ ≤ C * ‖K.adjoint φ‖) (z : H) :
    ∃ u, ‖u‖ ≤ C * ‖z‖ ∧ S z + K u = 0 :=
  (null_control_iff_observability S K hc).mpr h z

example (K : U →L[ℝ] X) (h : Function.Injective K.adjoint) :
    K.range.topologicalClosure = ⊤ :=
  (approximate_iff_observation_injective K).mpr h

-- The zero free evolution admits the zero control even for a noninjective K.
example (K : U →L[ℝ] X) :
    ∃ L : H →L[ℝ] U, ‖L‖ ≤ 0 ∧ ∀ z, (0 : H →L[ℝ] X) z + K (L z) = 0 := by
  obtain ⟨L, hl, he, _⟩ := linear_null_control (0 : H →L[ℝ] X) K
    (le_refl (0 : ℝ)) (by intro φ; simp)
  exact ⟨L, hl, he⟩

example (S : H →L[ℝ] X) (K : U →L[ℝ] X) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ φ, ‖S.adjoint φ‖ ≤ C * ‖K.adjoint φ‖) (z : H) :
    ∃ u, S z + K u = 0 ∧ ∀ v, S z + K v = 0 → ‖u‖ ≤ ‖v‖ := by
  obtain ⟨L, _, hm⟩ := unique_minimal_null_control S K hc h
  exact ⟨L z, (hm z).1, fun v hv => ((hm z).2 v hv).1⟩
end TerminalExamples

example (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ ↦ (Real.sqrt (t - s))⁻¹) MeasureTheory.volume 0 t :=
  MeasureTheory.intervalIntegrable_inv_sqrt_sub ht

example {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    t ^ 2 * Real.exp (-a * t) ≤ ((2 : ℝ) / (a * Real.exp 1)) ^ 2 := by
  simpa using Real.pow_mul_exp_neg_mul_le 2 ha ht

example {C b : ℝ} (hc : 0 < C) (hb : 0 < b) :
    0 < FixedPoint.parametricContractionRadius C b :=
  FixedPoint.parametricContractionRadius_pos hc hb

example {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f 1) :
    ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ x,
      |UnitAddTorus.realPeriodicMollify ε f x - f x| < δ :=
  UnitAddTorus.tendsto_realPeriodicMollify_uniform hc hp

section
open Set PDEControl.NS.WeightedPole PDEControl.NS.SupportLaplace PDEControl.KdV.Estimates PDEControl.KdV.Endpoint
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]

example {c l q : ℝ} (hc : 0 < c) (hl : 0 < l) (hq : 0 < q)
    (m : ℕ) {t : ℝ} (ht : t ∉ Ioo 0 l) :
    iteratedDeriv m (fun r => theta c l r ^ q) t = 0 :=
  theta_rpow_flat hc hl hq m ht

example
    (f : ℝ → ℂ) (hf : Continuous f)
    (C h : ℝ) (m : ℕ)
    (hg : ∀ s : ℝ, 0 ≤ s →
      ‖f s‖ ≤ C * (1 + s)^m * Real.exp (h * s)) :
    AnalyticOnNhd ℂ (laplace f) {z : ℂ | h < z.re} :=
  laplace_analytic f hf C h m hg

example {L : ℝ} (hL : 0 < L) {z g : ℝ → ℝ}
    (hz : ∀ x ∈ Icc 0 L, HasDerivAt z (g x) x) (hg : ContinuousOn g (Icc 0 L))
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    |z x| ≤ (Real.sqrt L/L+2*Real.sqrt L)*spatialH1 L z g :=
  sobolev_interval hL hz hg hx

example {reach : X → V → X → Prop}
    {η r c : ℝ} (hη : 0 < η) (hr : 0 < r) (hc : 0 < c) (ψ : X)
    (hb : ∀ ρ, 0 < ρ → ρ < r → ∀ u : V, ‖u‖ < η →
      ∀ z, reach (ρ • ψ) u z → c * ρ ≤ ‖z‖) : ¬ LocallyNull reach :=
  not_locallyNull_of_ray hη hr hc ψ hb

end

section
open scoped RealInnerProductSpace
variable {Y W : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

example (A : Y →L[ℝ] Y) (ha : ∀ x, 0 ≤ ⟪A x,x⟫) (x : Y) {s t : ℝ} (ht : 0 ≤ t) :
    ‖evolution A (t+s) x‖ ≤ ‖evolution A s x‖ := by
  rw [evolution_add]
  exact evolution_contraction A ha ht _

example (K : W →L[ℝ] Y) (Q : W →L[ℝ] W →L[ℝ] Y)
    (h : ∀ φ, ‖φ‖ ≤ ‖K.adjoint φ‖) (hs : ‖Q‖ ≤ 1/4)
    (z : Y) (hz : ‖z‖ ≤ 1/2) :
    ∃ u : W, ‖u‖ ≤ 1 ∧ K u + Q u u = z :=
  quadratic_reachability K Q (C := 1) zero_le_one (by simpa using h)
    zero_le_one (by simpa using hs) z (by simpa using hz)
end

section
variable {Y W : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

example (R : ShiftFamily Y) (v : Y) :
    HasDerivWithinAt (fun t => R.homogeneous t (R.G v)) (-v) (Set.Icc (0:ℝ) 1) 0 :=
  (R.generator_iff _ _).mp rfl

example (K : W →L[ℝ] Y) {C : ℝ} (hc : 0 < C) (h : ∀ x, ‖x‖ ≤ C * ‖K.adjoint x‖)
    (z : Y) : K (humControl K z) = z ∧ ‖humControl K z‖ ≤ C * ‖z‖ :=
  ⟨hum_reaches K hc h z, ((humControl K).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (hum_cost K hc h) (norm_nonneg _))⟩
end

section
open MeasureTheory
variable {Y W : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

example (R : ShiftFamily Y) {T : ℝ} (ht : 0 ≤ T) (B : W →L[ℝ] Y) (u : Inputs W T) :
    ‖R.response ht (fun s => B (u s)) 0 T‖ ≤ ‖B‖ * ‖u‖ := by
  rw [← R.actuator_apply ht B u]
  exact ((R.actuator ht B).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (R.actuator_norm ht B) (norm_nonneg _))

example (R : ShiftFamily Y) {T : ℝ} (ht : 0 ≤ T) (x : Y) (f : Inputs Y T) :
    ContinuousOn (R.mild ht x f) (Set.Icc 0 T) :=
  R.mild_continuous ht x (input_integrable ht f)
end

section
open MeasureTheory
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

example (R : ShiftFamily Y) (x : Y) :
    R.mild zero_le_one x (R.distributed 1 x) 1 = 0 := by
  rw [R.distributed_path zero_le_one x (Set.right_mem_Icc.mpr zero_le_one)]
  simp

example (n : ℕ) {A r : ℝ} (hr : 2*A*4^n ≤ r) :
    A*2^n ≤ (1/2^(n+1))*r :=
  heat_dyadic_gap zero_lt_one n (by simpa using hr)
end

-- The middle third of (0,π) is a proper actuator region.
open MeasureTheory Set Real Papers.arxiv_2008_02094 in
example (T : ℝ) (hT : 0 < T) (x : HeatState) :
    ∃ f : ℝ → HeatState, MemLp f 2 (volume.restrict (Ioc 0 T)) ∧
      (∀ t, ∀ᵐ z ∂volume.restrict (Ioo 0 π), z ∉ Ioo (π/3) (2*π/3) → f t z = 0) ∧
      ContinuousOn (heatPath x f) (Icc 0 T) ∧ heatPath x f 0 = x ∧ heatPath x f T = 0 :=
  interior_heat_null hT isOpen_Ioo (nonempty_Ioo.mpr (by linarith [pi_pos]))
    (Ioo_subset_Ioo (by linarith [pi_pos]) (by linarith [pi_pos])) x

-- Even the standalone weak predicate rules out nonintegrable sources.
example {T : ℝ} {x : Papers.arxiv_2008_02094.HeatState}
    {f y : ℝ → Papers.arxiv_2008_02094.HeatState} (h : RodWeak T x f y) :
    MeasureTheory.IntegrableOn f (Set.Ioc 0 T) MeasureTheory.volume := h.1

section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace

-- Weighted tracking gives the adjoint cancellation identity at the terminal time.
example {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [CompleteSpace H] {a b : ℝ} (hab : a < b) (S : H →L[ℝ] X) (K : U →L[ℝ] X)
    (z : H) (u : U) (w : ℝ → X) (ρ : ℝ → ℝ) (he : w b = S z + K u)
    (hc : ContinuousWithinAt w (Icc a b) b) (hr : Tendsto ρ (𝓝[<] b) atTop)
    (hm : MemLp (fun t => ρ t • w t) ⊤ (volume.restrict (Icc a b))) :
    ∀ φ, ⟪u, K.adjoint φ⟫ = -⟪z, S.adjoint φ⟫ := by
  apply (terminal_zero_iff S K z u).mp
  rw [← he]
  exact terminal_zero_of_weighted_memLp hab hc hr hm
end

section
open MeasureTheory
open scoped MeasureTheory
-- The deterministic terminal map sends indistinguishable input means to identical state means.
example {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
    [CompleteSpace H] (K : U →L[ℝ] H) {X Y : Ω → U}
    (hx : Integrable X μ) (hy : Integrable Y μ) (h : μ[X | m] =ᵐ[μ] μ[Y | m]) :
    μ[K ∘ X | m] =ᵐ[μ] μ[K ∘ Y | m] :=
  conditional_observation K hx hy h

example {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
    [CompleteSpace H] (K : U →L[ℝ] H) (X : Ω → U) (Z : Ω → H) :
    conditionalPairing μ m (K ∘ X) Z = conditionalPairing μ m X (K.adjoint ∘ Z) :=
  conditional_adjoint m μ K X Z
end

section
open PDEControl.KdV Set MeasureTheory
variable {L : ℝ}

example (hL : 0 < L) {u f : IntervalL2 L} (h : WeakDirichletLaplace u f) :
    ∃ g : IntervalL2 L, HasIntervalWeakDeriv L u g ∧ HasIntervalWeakDeriv L g (-f : IntervalL2 L) := by
  obtain ⟨g,_,hg⟩ := (weak_laplacian_iff_second_derivative hL).mp h
  exact ⟨g,hg⟩

example [CompleteSpace H] (K : IntervalL2 L →L[ℝ] H) (h : Function.Injective K.adjoint)
    (y : H) {ε : ℝ} (he : 0 < ε) :
    ∃ u ∈ smoothSubspace L, dist y (K u) < ε := by
  obtain ⟨_,⟨u,hu,rfl⟩,hd⟩ := ((smooth_approximate_iff K).mpr h).exists_dist_lt y he
  exact ⟨u,hu,hd⟩

example {D : Set (ℝ × ℝ)} {V u f : ℝ × ℝ → ℝ} (a b : ℝ)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 (u * V))
    (he : ∀ z ∈ D, f z = fderiv ℝ u z (0,1) + fderiv ℝ (u*V) z (1,0)) :
    WeakTransport volume D V ((timeCutoff a b ∘ Prod.snd) * u)
      (fun z => timeCutoff a b z.2 * f z + u z * deriv (timeCutoff a b) z.2) :=
  transport_cutoff (transport_of_flux hu hv he) a b

example {D : Set (ℝ × ℝ)} {V u f : ℝ × ℝ → ℝ} (h : TransportDensity D V u f) :
    WeakTransport volume D V u f := (transport_density_iff.mp h).2

example {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
    [IsProbabilityMeasure μ] (hm : m ≤ m₀) {X Y : Ω → H}
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    conditionalEnergy μ m (X+Y) =ᵐ[μ] conditionalEnergy μ m X + conditionalEnergy μ m Y ↔
      conditionalPairing μ m X Y =ᵐ[μ] 0 :=
  probability_pythagoras_iff hm hx hy
end
