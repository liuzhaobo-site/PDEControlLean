/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Bases

@[expose] public section

open Set Filter TopologicalSpace
open scoped Topology

namespace PDEControl.NS.DenseTests

/-- Choose indices of a sequence dense in the closure of the actual
range. Neither injectivity of X nor countability of the index type
is needed. The sequence is first chosen in the range subtype. -/
theorem c15_exists_dense_test_sequence
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [Nonempty ι] (X : ι → E) :
    ∃ test : ℕ → ι,
      ∀ z ∈ closure (Set.range X), ∀ ε : ℝ, 0 < ε →
        ∃ n : ℕ, ‖z - X (test n)‖ < ε := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let _ : Nonempty (Set.range X) := ⟨⟨X i₀, ⟨i₀, rfl⟩⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (Set.range X)
  have hpre : ∀ n : ℕ, ∃ i : ι, X i = (u n : E) :=
    fun n => (u n).property
  let test : ℕ → ι := fun n => Classical.choose (hpre n)
  have htest (n : ℕ) : X (test n) = (u n : E) :=
    Classical.choose_spec (hpre n)
  have hsub : Set.range X ⊆ closure (Set.range (fun n => X (test n))) := by
    intro z hz
    have h := Metric.mem_closure_range_iff.mp (hu ⟨z, hz⟩)
    apply Metric.mem_closure_range_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := h ε hε
    refine ⟨n, ?_⟩

    rw [htest n]
    exact hn
  have hcl : closure (Set.range X) ⊆
      closure (Set.range (fun n => X (test n))) :=
    closure_minimal hsub isClosed_closure
  refine ⟨test, ?_⟩
  intro z hz ε hε
  obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp (hcl hz) ε hε
  exact ⟨n, by simpa only [dist_eq_norm] using hn⟩

end PDEControl.NS.DenseTests
