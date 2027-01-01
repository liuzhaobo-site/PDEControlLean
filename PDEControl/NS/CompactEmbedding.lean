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

public import PDEControl.NS.UniformCompact

@[expose] public section

open Set Filter
open scoped Topology BigOperators InnerProductSpace

namespace PDEControl.NS.Cutoff

noncomputable section

set_option maxHeartbeats 2000000

/-! ## C22. 相对紧单位球与不同目标空间上的联合估计 -/

section CompactEmbedding

variable {ι X H F G : Type*}

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/--
j 表示 H¹ 型空间向 H 的连续嵌入。

仅要求单位球像的闭包紧。
特别地，没有要求 j x 属于 Stokes form domain V。

A : H → F，B : H → G；
允许 F 与 G 完全不同。
-/
theorem compact_embedding_two_maps
    (l : Filter ι)
    (j : X →L[ℝ] H)
    (A : ι → H →L[ℝ] F)
    (B : ι → H →L[ℝ] G)
    (D : Set H)
    (MA MB : ℝ)
    (hMA : 0 ≤ MA)
    (hMB : 0 ≤ MB)
    (hD : Dense D)
    (hcompact :
      IsCompact (closure (j '' Metric.closedBall (0 : X) 1)))
    (hA_bound : ∀ᶠ i in l, ∀ x : H,
      ‖A i x‖ ≤ MA * ‖x‖)
    (hB_bound : ∀ᶠ i in l, ∀ x : H,
      ‖B i x‖ ≤ MB * ‖x‖)
    (hA_strong : ∀ x ∈ D,
      Tendsto (fun i => A i x) l (𝓝 0))
    (hB_strong : ∀ x ∈ D,
      Tendsto (fun i => B i x) l (𝓝 0)) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ i in l, ∀ c : X,
        ‖A i (j c)‖ + ‖B i (j c)‖ ≤ η * ‖c‖ := by

  intro η hη

  let K : Set H :=
    closure (j '' Metric.closedBall (0 : X) 1)

  have hK : IsCompact K := hcompact

  have hA :=
    uniform_zero_on_compact_of_dense
      l A D K MA hMA hD hK
      hA_bound hA_strong (η / 2) (by positivity)

  have hB :=
    uniform_zero_on_compact_of_dense
      l B D K MB hMB hD hK
      hB_bound hB_strong (η / 2) (by positivity)

  filter_upwards [hA, hB] with i hiA hiB

  intro c
  by_cases hc : c = 0

  · subst c
    simp

  · have hcpos : 0 < ‖c‖ :=
      norm_pos_iff.mpr hc

    let d : X := ‖c‖⁻¹ • c

    have hd : ‖d‖ = 1 := by
      dsimp [d]
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hcpos),
        inv_mul_cancel₀ (ne_of_gt hcpos)]

    have hdc : ‖c‖ • d = c := by
      dsimp [d]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hcpos),
        one_smul]

    have hdball : d ∈ Metric.closedBall (0 : X) 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, hd]

    have hdK : j d ∈ K :=
      subset_closure ⟨d, hdball, rfl⟩

    have hsmall :
        ‖A i (j d)‖ + ‖B i (j d)‖ ≤ η := by
      linarith only [hiA (j d) hdK, hiB (j d) hdK]

    have hscaleA :
        ‖A i (j c)‖ = ‖c‖ * ‖A i (j d)‖ := by
      calc
        ‖A i (j c)‖ =
            ‖A i (j (‖c‖ • d))‖ := by rw [hdc]
        _ = ‖c‖ * ‖A i (j d)‖ := by
          rw [map_smul, map_smul, norm_smul,
            Real.norm_eq_abs, abs_of_nonneg (norm_nonneg c)]

    have hscaleB :
        ‖B i (j c)‖ = ‖c‖ * ‖B i (j d)‖ := by
      calc
        ‖B i (j c)‖ =
            ‖B i (j (‖c‖ • d))‖ := by rw [hdc]
        _ = ‖c‖ * ‖B i (j d)‖ := by
          rw [map_smul, map_smul, norm_smul,
            Real.norm_eq_abs, abs_of_nonneg (norm_nonneg c)]

    calc
      ‖A i (j c)‖ + ‖B i (j c)‖
          = ‖c‖ *
            (‖A i (j d)‖ + ‖B i (j d)‖) := by
        rw [hscaleA, hscaleB]
        ring
      _ ≤ ‖c‖ * η :=
        mul_le_mul_of_nonneg_left hsmall (norm_nonneg c)
      _ = η * ‖c‖ := mul_comm _ _

/--
将上面的齐次估计转化为真正的算子范数收敛。

因此可以选取
ω(i) = ‖A(i) ∘ j‖ + ‖B(i) ∘ j‖，
而非仅仅声称存在某个 o(1)。
-/
theorem compact_embedding_opNorm_zero
    (l : Filter ι)
    (j : X →L[ℝ] H)
    (A : ι → H →L[ℝ] F)
    (B : ι → H →L[ℝ] G)
    (D : Set H)
    (MA MB : ℝ)
    (hMA : 0 ≤ MA)
    (hMB : 0 ≤ MB)
    (hD : Dense D)
    (hcompact :
      IsCompact (closure (j '' Metric.closedBall (0 : X) 1)))
    (hA_bound : ∀ᶠ i in l, ∀ x : H,
      ‖A i x‖ ≤ MA * ‖x‖)
    (hB_bound : ∀ᶠ i in l, ∀ x : H,
      ‖B i x‖ ≤ MB * ‖x‖)
    (hA_strong : ∀ x ∈ D,
      Tendsto (fun i => A i x) l (𝓝 0))
    (hB_strong : ∀ x ∈ D,
      Tendsto (fun i => B i x) l (𝓝 0)) :
    Tendsto
      (fun i => ‖(A i).comp j‖ + ‖(B i).comp j‖)
      l (𝓝 0) := by

  apply Metric.tendsto_nhds.mpr
  intro η hη

  have hh :=
    compact_embedding_two_maps
      l j A B D MA MB hMA hMB hD hcompact
      hA_bound hB_bound hA_strong hB_strong
      (η / 4) (by positivity)

  filter_upwards [hh] with i hi

  have hA : ‖(A i).comp j‖ ≤ η / 4 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro c
    change ‖A i (j c)‖ ≤ η / 4 * ‖c‖
    linarith only [hi c, norm_nonneg (B i (j c))]

  have hB : ‖(B i).comp j‖ ≤ η / 4 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro c
    change ‖B i (j c)‖ ≤ η / 4 * ‖c‖
    linarith only [hi c, norm_nonneg (A i (j c))]

  rw [dist_eq_norm, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg
      (add_nonneg (norm_nonneg _) (norm_nonneg _))]

  linarith only [hA, hB, hη]

/-- 显式余项系数对每个向量的全局估计。 -/
theorem compactcut_explicit_modulus
    (j : X →L[ℝ] H)
    (A : H →L[ℝ] F)
    (B : H →L[ℝ] G)
    (c : X) :
    ‖A (j c)‖ + ‖B (j c)‖ ≤
      (‖A.comp j‖ + ‖B.comp j‖) * ‖c‖ := by

  have hA := (A.comp j).le_opNorm c
  have hB := (B.comp j).le_opNorm c

  change ‖A (j c)‖ ≤ ‖A.comp j‖ * ‖c‖ at hA
  change ‖B (j c)‖ ≤ ‖B.comp j‖ * ‖c‖ at hB

  rw [add_mul]
  exact add_le_add hA hB

end CompactEmbedding

end

end PDEControl.NS.Cutoff
