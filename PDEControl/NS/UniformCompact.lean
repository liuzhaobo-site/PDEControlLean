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

@[expose] public section

open Set Filter
open scoped Topology BigOperators InnerProductSpace

namespace PDEControl.NS.Cutoff

noncomputable section

set_option maxHeartbeats 2000000

/-! ## C21. 稠密集上的强收敛推出紧集一致收敛 -/

section CompactConvergence

variable {ι E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/--
一致有界性只要求沿给定 filter 最终成立。

证明使用稠密集中的有限覆盖中心，
不需要假定算子族已经在整个空间上强收敛。
-/
theorem uniform_zero_on_compact_of_dense
    (l : Filter ι)
    (T : ι → E →L[ℝ] F)
    (D K : Set E)
    (M : ℝ)
    (hM : 0 ≤ M)
    (hD : Dense D)
    (hK : IsCompact K)
    (hbound : ∀ᶠ i in l, ∀ x : E,
      ‖T i x‖ ≤ M * ‖x‖)
    (hstrong : ∀ x ∈ D,
      Tendsto (fun i => T i x) l (𝓝 0)) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ i in l, ∀ x ∈ K, ‖T i x‖ < η := by
  classical
  intro η hη

  let r : ℝ := η / (2 * (M + 1))

  have hr : 0 < r := by
    dsimp [r]
    positivity

  have hrEq : (M + 1) * r = η / 2 := by
    dsimp [r]
    field_simp [show M + 1 ≠ 0 by linarith]

  have hMr : M * r ≤ η / 2 := by
    calc
      M * r ≤ (M + 1) * r :=
        mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ = η / 2 := hrEq

  let U : D → Set E := fun d => Metric.ball (d : E) r

  have hUopen : ∀ d : D, IsOpen (U d) := by
    intro d
    exact Metric.isOpen_ball

  have hcover : K ⊆ ⋃ d : D, U d := by
    intro x hx
    obtain ⟨y, hyball, hyD⟩ :=
      (Metric.dense_iff.mp hD) x r hr

    apply Set.mem_iUnion.mpr
    refine ⟨⟨y, hyD⟩, ?_⟩

    change dist x y < r
    change dist y x < r at hyball
    rwa [dist_comm]

  obtain ⟨s, hs⟩ :=
    hK.elim_finite_subcover U hUopen hcover

  have hcenter (d : D) :
      ∀ᶠ i in l, ‖T i (d : E)‖ < η / 2 := by
    have hh :=
      Metric.tendsto_nhds.mp
        (hstrong (d : E) d.property)
        (η / 2) (by positivity)
    simpa only [dist_eq_norm, sub_zero] using hh

  have hfinite :
      ∀ᶠ i in l, ∀ d ∈ s, ‖T i (d : E)‖ < η / 2 := by
    rw [eventually_all_finset]
    intro d hd
    exact hcenter d

  filter_upwards [hbound, hfinite] with i hiBound hiFinite

  intro x hx

  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp (hs hx)
  obtain ⟨hds, hxd⟩ := Set.mem_iUnion.mp hd

  have hdist : ‖x - (d : E)‖ < r := by
    change dist x (d : E) < r at hxd
    simpa only [dist_eq_norm] using hxd

  have herror :
      ‖T i (x - (d : E))‖ ≤ η / 2 := by
    calc
      ‖T i (x - (d : E))‖
          ≤ M * ‖x - (d : E)‖ :=
        hiBound _
      _ ≤ M * r :=
        mul_le_mul_of_nonneg_left hdist.le hM
      _ ≤ η / 2 := hMr

  calc
    ‖T i x‖ =
        ‖T i (x - (d : E)) + T i (d : E)‖ := by
      rw [← map_add, sub_add_cancel]
    _ ≤ ‖T i (x - (d : E))‖ + ‖T i (d : E)‖ :=
      norm_add_le _ _
    _ < η := by
      linarith only [herror, hiFinite d hds]

/-- 直接使用算子范数一致有界的版本。 -/
theorem uniform_zero_on_compact_of_opNorm
    (l : Filter ι)
    (T : ι → E →L[ℝ] F)
    (D K : Set E)
    (M : ℝ)
    (hM : 0 ≤ M)
    (hD : Dense D)
    (hK : IsCompact K)
    (hbound : ∀ᶠ i in l, ‖T i‖ ≤ M)
    (hstrong : ∀ x ∈ D,
      Tendsto (fun i => T i x) l (𝓝 0)) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ i in l, ∀ x ∈ K, ‖T i x‖ < η := by
  apply uniform_zero_on_compact_of_dense
    l T D K M hM hD hK
  · filter_upwards [hbound] with i hi
    intro x
    exact ((T i).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg x))
  · exact hstrong

/-- 特别地，稠密集上的强收敛可以延拓到整个空间。 -/
theorem strong_zero_of_dense
    (l : Filter ι)
    (T : ι → E →L[ℝ] F)
    (D : Set E)
    (M : ℝ)
    (hM : 0 ≤ M)
    (hD : Dense D)
    (hbound : ∀ᶠ i in l, ‖T i‖ ≤ M)
    (hstrong : ∀ x ∈ D,
      Tendsto (fun i => T i x) l (𝓝 0)) :
    ∀ x : E, Tendsto (fun i => T i x) l (𝓝 0) := by
  intro x
  apply Metric.tendsto_nhds.mpr
  intro η hη

  have hh :=
    uniform_zero_on_compact_of_opNorm
      l T D ({x} : Set E) M hM hD
      isCompact_singleton hbound hstrong η hη

  filter_upwards [hh] with i hi

  have hx := hi x (by simp)

  simpa only [dist_eq_norm, sub_zero] using hx

end CompactConvergence

end

end PDEControl.NS.Cutoff
