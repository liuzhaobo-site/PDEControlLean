/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! §8.2, Lemmas 19–21. Finite-codimension argument for the three rigid
moments, over either the real or the complex field. Unlike a statement
using finrank alone, the result explicitly proves finite dimensionality.
No completeness or continuity assumption on the test source space is needed. -/
@[expose] public section
namespace PDEControl.NS.TraceRank
noncomputable section
open Module
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F]

/-- The restricted trace space in the ambient topology (H¹ in the application). -/
def traceKernel {n : ℕ} (P : E →ₗ[𝕜] F) (M : E →ₗ[𝕜] (Fin n → 𝕜)) : Submodule 𝕜 F :=
  (M.ker.map P).topologicalClosure

theorem trace_codimension {n : ℕ} (P : E →ₗ[𝕜] F) (M : E →ₗ[𝕜] (Fin n → 𝕜)) :
    traceKernel P M ≤ P.range.topologicalClosure ∧
    FiniteDimensional 𝕜 ↥(P.range.topologicalClosure.map (traceKernel P M).mkQ) ∧
    finrank 𝕜 ↥(P.range.topologicalClosure.map (traceKernel P M).mkQ) ≤ n := by
  let K := traceKernel P M
  have hK : IsClosed (K : Set F) := (M.ker.map P).isClosed_topologicalClosure
  have h₀ : M.ker ≤ (K.mkQ.comp P).ker := by
    intro x hx
    change K.mkQ (P x) = 0
    exact (Submodule.Quotient.mk_eq_zero K).mpr
      ((M.ker.map P).le_topologicalClosure ⟨x,hx,rfl⟩)
  let L := M.ker.liftQ (K.mkQ.comp P) h₀
  let : FiniteDimensional 𝕜 (E ⧸ M.ker) := M.quotKerEquivRange.symm.finiteDimensional
  have hle : P.range.topologicalClosure.map K.mkQ ≤ L.range := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply P.range.topologicalClosure_minimal
    · rintro _ ⟨x,rfl⟩
      exact ⟨M.ker.mkQ x,rfl⟩
    · exact L.range.isClosed_of_finiteDimensional.preimage K.continuous_mkQ
  refine ⟨?_,FiniteDimensional.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective hle),?_⟩
  · apply (M.ker.map P).topologicalClosure_minimal _
      P.range.isClosed_topologicalClosure
    rintro _ ⟨x,_,rfl⟩
    exact P.range.le_topologicalClosure ⟨x,rfl⟩
  · calc
      _ ≤ finrank 𝕜 L.range := Submodule.finrank_mono hle
      _ ≤ finrank 𝕜 (E ⧸ M.ker) := L.finrank_range_le
      _ = finrank 𝕜 M.range := M.quotKerEquivRange.finrank_eq
      _ ≤ finrank 𝕜 (Fin n → 𝕜) := M.range.finrank_le
      _ = n := by simp

/-- Four independent gradients in the unrestricted closure yield a nonzero
combination in the zero-rigid-moment closure, including in a fixed eigenspace. -/
theorem four_trace_combination (P : E →ₗ[𝕜] F) (M : E →ₗ[𝕜] (Fin 3 → 𝕜))
    (v : Fin 4 → F) (hv : ∀ i, v i ∈ P.range.topologicalClosure)
    (hi : LinearIndependent 𝕜 v) :
    ∃ a : Fin 4 → 𝕜, (∑ i, a i • v i) ≠ 0 ∧ (∑ i, a i • v i) ∈ traceKernel P M := by
  let K := traceKernel P M
  let R := P.range.topologicalClosure.map K.mkQ
  obtain ⟨_,hfin,hrank⟩ := trace_codimension P M
  let : FiniteDimensional 𝕜 R := hfin
  let w : Fin 4 → R := fun i => ⟨K.mkQ (v i), v i, hv i, rfl⟩
  have hdep : ¬LinearIndependent 𝕜 w := by
    intro hw
    have h : Fintype.card (Fin 4) ≤ 3 := hw.fintype_card_le_finrank.trans hrank
    exact (by decide : ¬Fintype.card (Fin 4) ≤ 3) h
  obtain ⟨a,ha,i,hai⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨a,fun hz => hai ((Fintype.linearIndependent_iff.mp hi) a hz i),?_⟩
  suffices K.mkQ (∑ i, a i • v i) = 0 from
    (Submodule.Quotient.mk_eq_zero K).mp this
  have hc := congrArg R.subtype ha
  rw [map_sum,map_zero] at hc
  simp only [map_smul] at hc
  rw [map_sum]
  simp only [map_smul]
  exact hc

end
end PDEControl.NS.TraceRank
