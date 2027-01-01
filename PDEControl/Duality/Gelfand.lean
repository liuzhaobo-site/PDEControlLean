module
public import PDEControl.Duality.StokesEhrling
public import PDEControl.Duality.DualEvolution
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open NoSlip.NS NoSlip.Form PDEControl.KdV MeasureTheory Set
open scoped RealInnerProductSpace
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An injective bounded inclusion with dense range in the real pivot space. -/
structure GelfandTriple (V H : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  J : V →L[ℝ] H
  injective : Function.Injective J
  dense : DenseRange J

/-- The pivot embedding sends h to the functional v ↦ ⟪h,Jv⟫. -/
def pivot (G : GelfandTriple V H) : H →L[ℝ] StrongDual ℝ V := G.J.gelfandDual

/-- Evaluate the pivot embedding on a test vector. -/
theorem pivot_apply (G : GelfandTriple V H) (h : H) (v : V) :
    pivot G h v = ⟪h,G.J v⟫ := G.J.gelfandDual_apply h v

/-- The pivot embedding has the same operator norm as the inclusion. -/
theorem pivot_norm (G : GelfandTriple V H) : ‖pivot G‖ = ‖G.J‖ := G.J.norm_gelfandDual

/-- Density of the energy space makes the pivot embedding injective. -/
theorem pivot_injective (G : GelfandTriple V H) :
    Function.Injective (pivot G) := G.J.gelfandDual_injective G.dense

/-- Injectivity of the composite into the energy dual. -/
theorem pivot_comp_injective (G : GelfandTriple V H) :
    Function.Injective ((pivot G).comp G.J) := G.J.gelfandDual_comp_injective_iff.mpr G.injective

/-- A Gårding estimate yields coercivity after shifting the form by the pivot pairing. -/
theorem pivot_shift_coercive (G : GelfandTriple V H) {A : V →L[ℝ] StrongDual ℝ V}
    {α β : ℝ} (ha : 0 < α) (h : ∀ x, α * ‖x‖ ^ 2 - β * ‖G.J x‖ ^ 2 ≤ A x x) :
    IsCoercive (A + β • (pivot G).comp G.J) :=
  G.J.isCoercive_add_smul_gelfandDual_comp ha h

/-- Energy class data with a distributional time derivative tested against every spatial vector.
No continuous representative is required as input. -/
def EnergyEvolution (G : GelfandTriple V H) (T : ℝ) (u : ℝ → V)
    (d : ℝ → StrongDual ℝ V) : Prop :=
  MemLp u 2 (intervalMeasure T) ∧ MemLp d 2 (intervalMeasure T) ∧
  ∀ v : V, HasIntervalWeakDeriv T (fun t => ⟪G.J (u t), G.J v⟫) (fun t => d t v)

/-- A continuous representative in the pivot space satisfies the existing weak dual evolution. -/
theorem pivot_weak_evolution {G : GelfandTriple V H} {T : ℝ} {u : ℝ → V}
    {d : ℝ → StrongDual ℝ V} (h : EnergyEvolution G T u d)
    {w : ℝ → H} (hw : ContinuousOn w (Icc 0 T))
    (he : (fun t => G.J (u t)) =ᵐ[intervalMeasure T] w) :
    WeakEvolution T (fun t => pivot G (w t)) d := by
  refine ⟨(pivot G).continuous.comp_continuousOn hw, h.2.1, fun v => ?_⟩
  intro φ
  rw [← h.2.2 v φ]
  apply integral_congr_ae
  filter_upwards [he] with t ht
  rw [pivot_apply, ht]

variable {n : ℕ} [NeZero n] {D : Set (Space n)}

/-- The Stokes energy space embeds densely into the solenoidal state space. -/
def stokes_triple (hd : Regular D) : GelfandTriple (Energy D) (State D) :=
  ⟨inclusion hd, inclusion_injective hd, inclusion_dense hd⟩

/-- Rellich compactness of the Stokes triple on a regular domain. -/
theorem stokes_triple_compact (hd : Regular D) :
    IsCompactOperator (stokes_triple hd).J := compact_inclusion hd

end PDEControl.Duality
