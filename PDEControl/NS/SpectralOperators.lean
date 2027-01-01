/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr

public import PDEControl.NS.HilbertCut

@[expose] public section

open Set Filter
open scoped Topology BigOperators InnerProductSpace

namespace PDEControl.NS.Cutoff

noncomputable section

set_option maxHeartbeats 2000000

section SpectralOperators

variable {ι κ H V : Type*}

variable [DecidableEq κ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def highCut
    (b : HilbertBasis κ ℝ H)
    (s : Finset κ) :
    H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H -
    finiteCut b (fun k => b k) s

def weightedLowCut
    (b : HilbertBasis κ ℝ H)
    (v : κ → V)
    (s : Finset κ)
    (ε : ℝ) :
    H →L[ℝ] V :=
  ε • finiteCut b v s

theorem highCut_norm_sq
    (b : HilbertBasis κ ℝ H)
    (eig : κ → ℝ)
    (s : Finset κ)
    (ε : ℝ)
    (hs : ∀ k, k ∈ s ↔ ε^2 * eig k ≤ 1)
    (x : H) :
    ‖highCut b s x‖^2 =
      ∑' k, highWeight ε (eig k) * spectralEnergy b x k := by

  simpa [highCut] using
    finiteCut_high_weight_formula b eig s ε hs x

theorem weightedLowCut_norm_sq
    (b : HilbertBasis κ ℝ H)
    (v : κ → V)
    (eig : κ → ℝ)
    (s : Finset κ)
    (ε : ℝ)
    (hε : 0 ≤ ε)
    (hs : ∀ k, k ∈ s ↔ ε^2 * eig k ≤ 1)
    (hv : ∀ k j,
      inner ℝ (v k) (v j) =
        if k = j then eig k else 0)
    (x : H) :
    ‖weightedLowCut b v s ε x‖^2 =
      ∑' k, lowWeight ε (eig k) * spectralEnergy b x k := by

  simpa [weightedLowCut] using
    finiteCut_low_weight_formula b v eig s ε hε hs hv x

theorem highCut_contraction
    (b : HilbertBasis κ ℝ H)
    (eig : κ → ℝ)
    (s : Finset κ)
    (ε : ℝ)
    (hs : ∀ k, k ∈ s ↔ ε^2 * eig k ≤ 1)
    (x : H) :
    ‖highCut b s x‖ ≤ ‖x‖ := by

  apply real_le_of_sq_le (norm_nonneg _) (norm_nonneg _)
  rw [highCut_norm_sq b eig s ε hs,
    ← spectralEnergy_tsum b x]

  apply weighted_energy_tsum_le
    (spectralEnergy b x)
    (fun k => highWeight ε (eig k))
    (spectralEnergy_summable b x)

  · intro k
    exact sq_nonneg _
  · intro k
    exact (highWeight_bounds ε (eig k)).1
  · intro k
    exact (highWeight_bounds ε (eig k)).2

theorem weightedLowCut_contraction
    (b : HilbertBasis κ ℝ H)
    (v : κ → V)
    (eig : κ → ℝ)
    (s : Finset κ)
    (ε : ℝ)
    (hε : 0 ≤ ε)
    (heig : ∀ k, 0 ≤ eig k)
    (hs : ∀ k, k ∈ s ↔ ε^2 * eig k ≤ 1)
    (hv : ∀ k j,
      inner ℝ (v k) (v j) =
        if k = j then eig k else 0)
    (x : H) :
    ‖weightedLowCut b v s ε x‖ ≤ ‖x‖ := by

  apply real_le_of_sq_le (norm_nonneg _) (norm_nonneg _)
  rw [weightedLowCut_norm_sq b v eig s ε hε hs hv,
    ← spectralEnergy_tsum b x]

  apply weighted_energy_tsum_le
    (spectralEnergy b x)
    (fun k => lowWeight ε (eig k))
    (spectralEnergy_summable b x)

  · intro k
    exact sq_nonneg _
  · intro k
    exact (lowWeight_bounds ε (eig k) (heig k)).1
  · intro k
    exact (lowWeight_bounds ε (eig k) (heig k)).2

theorem lowCut_unweighted_bound
    (b : HilbertBasis κ ℝ H)
    (v : κ → V)
    (eig : κ → ℝ)
    (s : Finset κ)
    (ε : ℝ)
    (hε : 0 < ε)
    (heig : ∀ k, 0 ≤ eig k)
    (hs : ∀ k, k ∈ s ↔ ε^2 * eig k ≤ 1)
    (hv : ∀ k j,
      inner ℝ (v k) (v j) =
        if k = j then eig k else 0)
    (x : H) :
    ‖finiteCut b v s x‖ ≤ ‖x‖ / ε := by

  have hh :=
    weightedLowCut_contraction
      b v eig s ε hε.le heig hs hv x

  change ‖ε • finiteCut b v s x‖ ≤ ‖x‖ at hh

  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε] at hh

  apply (le_div_iff₀ hε).mpr

  simpa only [mul_comm] using hh

theorem highCut_strong_zero
    (l : Filter ι)
    (b : HilbertBasis κ ℝ H)
    (eig : κ → ℝ)
    (ε : ι → ℝ)
    (s : ι → Finset κ)
    (hε : Tendsto ε l (𝓝 0))
    (hs : ∀ i k, k ∈ s i ↔ (ε i)^2 * eig k ≤ 1)
    (x : H) :
    Tendsto (fun i => highCut b (s i) x) l (𝓝 0) := by

  apply tendsto_zero_of_norm_sq_zero

  have hh :=
    infinite_high_energy_zero
      l ε eig (spectralEnergy b x)
      hε (spectralEnergy_summable b x)
      (fun k => sq_nonneg _)

  have heq :
      (fun i => ‖highCut b (s i) x‖^2) =
        (fun i => ∑' k,
          highWeight (ε i) (eig k) * spectralEnergy b x k) := by
    funext i
    exact highCut_norm_sq b eig (s i) (ε i) (hs i) x

  rw [heq]
  exact hh

theorem weightedLowCut_strong_zero
    (l : Filter ι)
    (b : HilbertBasis κ ℝ H)
    (v : κ → V)
    (eig : κ → ℝ)
    (ε : ι → ℝ)
    (s : ι → Finset κ)
    (hε0 : ∀ i, 0 ≤ ε i)
    (hε : Tendsto ε l (𝓝 0))
    (heig : ∀ k, 0 ≤ eig k)
    (hs : ∀ i k, k ∈ s i ↔ (ε i)^2 * eig k ≤ 1)
    (hv : ∀ k j,
      inner ℝ (v k) (v j) =
        if k = j then eig k else 0)
    (x : H) :
    Tendsto
      (fun i => weightedLowCut b v (s i) (ε i) x)
      l (𝓝 0) := by

  apply tendsto_zero_of_norm_sq_zero

  have hh :=
    infinite_low_energy_zero
      l ε eig (spectralEnergy b x)
      hε heig (spectralEnergy_summable b x)
      (fun k => sq_nonneg _)

  have heq :
      (fun i => ‖weightedLowCut b v (s i) (ε i) x‖^2) =
        (fun i => ∑' k,
          lowWeight (ε i) (eig k) * spectralEnergy b x k) := by
    funext i
    exact weightedLowCut_norm_sq
      b v eig (s i) (ε i) (hε0 i) (hs i) hv x

  rw [heq]
  exact hh

end SpectralOperators

end

end PDEControl.NS.Cutoff
