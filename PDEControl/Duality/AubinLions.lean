module
public import PDEControl.Duality.VectorTests
public import TauCeti.Analysis.Sobolev.AubinLions.Basic

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open PDEControl.KdV MeasureTheory Set Filter NoSlip.NS NoSlip.Form
open scoped Topology NNReal ENNReal
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} {G : GelfandTriple V H} {u : ℕ → ℝ → V}
  {d : ℕ → ℝ → StrongDual ℝ V} {M N : ℝ≥0}

/-- Aubin–Lions for a compact energy inclusion. Uniform L² bounds for the states
in V and the distributional derivatives in V* give strong convergence in the pivot L² space. -/
theorem aubin_lions (hc : IsCompactOperator G.J)
    (h : ∀ n, EnergyEvolution G T (u n) (d n))
    (hu : ∀ n, eLpNorm (u n) 2 (intervalMeasure T) ≤ M)
    (hd : ∀ n, eLpNorm (d n) 2 (intervalMeasure T) ≤ N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ → H, MemLp g 2 (intervalMeasure T) ∧
      Tendsto (fun n => eLpNorm (fun t => G.J (u (φ n) t) - g t) 2 (intervalMeasure T))
        atTop (𝓝 0) :=
  hc.exists_subseq_tendsto_eLpNorm_of_hasWeakLineDerivOn (pivot_injective G)
    (a := 0) (b := T) (u := u) (u' := d) (p := 2) (r := 2) one_le_two (by norm_num)
    hu (fun n => energy_vector_tests (h n)) hd

/-- Strong subsequential convergence as a limit in Mathlib's Bochner L² space. -/
theorem aubin_lions_L2 (hc : IsCompactOperator G.J)
    (h : ∀ n, EnergyEvolution G T (u n) (d n))
    (hu : ∀ n, eLpNorm (u n) 2 (intervalMeasure T) ≤ M)
    (hd : ∀ n, eLpNorm (d n) 2 (intervalMeasure T) ≤ N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Lp H 2 (intervalMeasure T),
      Tendsto (fun n => G.J.compLp ((h (φ n)).1.toLp (u (φ n)))) atTop (𝓝 g) := by
  obtain ⟨φ,hφ,g,hg,hl⟩ := aubin_lions hc h hu hd
  refine ⟨φ,hφ,hg.toLp g,?_⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  refine hl.congr fun n => eLpNorm_congr_ae ?_
  exact (((G.J.coeFn_compLp' ((h (φ n)).1.toLp _)).trans
    ((h (φ n)).1.coeFn_toLp.fun_comp G.J)).sub hg.coeFn_toLp).symm

/-- Strong L² compactness on the Stokes pivot space from energy and dual derivative bounds. -/
theorem stokes_aubin_lions {k : ℕ} [NeZero k] {D : Set (Space k)} (hr : Regular D)
    {v : ℕ → ℝ → Energy D} {f : ℕ → ℝ → StrongDual ℝ (Energy D)}
    (h : ∀ n, EnergyEvolution (stokes_triple hr) T (v n) (f n))
    (hv : ∀ n, eLpNorm (v n) 2 (intervalMeasure T) ≤ M)
    (hf : ∀ n, eLpNorm (f n) 2 (intervalMeasure T) ≤ N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Lp (State D) 2 (intervalMeasure T),
      Tendsto (fun n => (inclusion hr).compLp ((h (φ n)).1.toLp (v (φ n)))) atTop (𝓝 g) :=
  aubin_lions_L2 (stokes_triple_compact hr) h hv hf

end PDEControl.Duality
