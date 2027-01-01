/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.NS.Trajectory
public import PDEControl.Domain.NS.WeakNormal
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

/-! TeX 57–67. Both graph conditions are closed in L² × (L²)^d. We
first pair vector integrals against arbitrary constant vectors and then
test L² convergence against fixed, actual L² fields. -/
namespace NoSlip.NS
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
variable {d : ℕ} {D : Set (Space d)}
    {v u : Field D} {q r : Grad D} {T : (Space d → ℝ) → Prop}

def Weight (g : Space d → ℝ) : Prop := Continuous g ∧ HasCompactSupport g

theorem ScalarTest.partialWeight {φ : Space d → ℝ} (hφ : ScalarTest φ) (i : Fin d) :
    Weight (fun x => fderiv ℝ φ x (axis i)) := by
  refine ⟨(hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const, ?_⟩
  exact (hφ.2.fderiv ℝ).comp_left
    (g := fun A : Space d →L[ℝ] ℝ => A (axis i)) (by simp)

theorem field_locally_integrable (v : Field D) :
    LocallyIntegrable (fun x => v x) (volume.restrict D) :=
  (Lp.memLp v).locallyIntegrable (by norm_num)

theorem Weight.integrable {g : Space d → ℝ} (hg : Weight g) (v : Field D) :
    Integrable (fun x => g x • v x) (volume.restrict D) :=
  (field_locally_integrable v).integrable_smul_left_of_hasCompactSupport hg.1 hg.2

theorem Weight.memLp {g : Space d → ℝ} (hg : Weight g) (w : Space d) (D : Set (Space d)) :
    MemLp (fun x => g x • w) 2 (volume.restrict D) :=
  (hg.1.smul continuous_const).memLp_of_hasCompactSupport hg.2.smul_right

def probe {g : Space d → ℝ} (hg : Weight g) (w : Space d) (D : Set (Space d)) : Field D :=
  (hg.memLp w D).toLp _

theorem probe_inner {g : Space d → ℝ} (hg : Weight g) (w : Space d) (v : Field D) :
    ⟪probe hg w D,v⟫ = ⟪w, ∫ x in D, g x • v x⟫ := by
  rw [L2.inner_def, ← integral_inner (hg.integrable v)]
  apply integral_congr_ae
  filter_upwards [(hg.memLp w D).coeFn_toLp] with x hx
  simp only [probe, hx, real_inner_smul_left, real_inner_smul_right]

theorem jacobian_iff_probe : WeakJacobian v q T ↔
    ∀ φ, ∀ hφ : ScalarTest φ, T φ → ∀ (i : Fin d) (w : Space d),
      ⟪probe (hφ.partialWeight i) w D, v⟫ =
      -⟪probe (show Weight φ from ⟨hφ.1.continuous,hφ.2⟩) w D, q i⟫ := by
  constructor
  · intro h φ hφ hs i w
    rw [probe_inner, probe_inner, h φ hφ hs i, inner_neg_right]
  · intro h φ hφ hs i
    apply ext_inner_left ℝ
    intro w
    simpa only [probe_inner, inner_neg_right] using h φ hφ hs i w

theorem weak_jacobian_graph_closed (D : Set (Space d)) (T : (Space d → ℝ) → Prop) :
    IsClosed {p : Field D × Grad D | WeakJacobian p.1 p.2 T} := by
  apply isClosed_of_closure_subset
  intro p hp
  apply jacobian_iff_probe.mpr
  intro φ hφ hs i w
  let A := probe (hφ.partialWeight i) w D
  let B := probe (show Weight φ from ⟨hφ.1.continuous,hφ.2⟩) w D
  have hc : IsClosed {z : Field D × Grad D | ⟪A,z.1⟫ = -⟪B,z.2 i⟫} :=
    isClosed_eq (continuous_const.inner continuous_fst)
      (continuous_const.inner ((continuous_apply i).comp continuous_snd)).neg
  exact closure_minimal (fun z hz => jacobian_iff_probe.mp hz φ hφ hs i w) hc hp

theorem WeakJacobian.limit {α : Type*} {l : Filter α} [l.NeBot]
    {a : α → Field D} {b : α → Grad D}
    (ha : Tendsto a l (𝓝 v)) (hb : Tendsto b l (𝓝 q))
    (h : ∀ᶠ j in l, WeakJacobian (a j) (b j) T) : WeakJacobian v q T :=
  (weak_jacobian_graph_closed D T).mem_of_tendsto (ha.prodMk_nhds hb) h

theorem sobolev_closed (D : Set (Space d)) :
    IsClosed {p : Field D × Grad D | Sobolev p.1 p.2} :=
  weak_jacobian_graph_closed D _

theorem dirichlet_closed (D : Set (Space d)) :
    IsClosed {p : Field D × Grad D | Dirichlet p.1 p.2} :=
  weak_jacobian_graph_closed D _

theorem WeakJacobian.add (h : WeakJacobian v q T) (g : WeakJacobian u r T) :
    WeakJacobian (v+u) (q+r) T := by
  apply jacobian_iff_probe.mpr
  intro φ hφ hs i w
  rw [Pi.add_apply, inner_add_right, inner_add_right, jacobian_iff_probe.mp h φ hφ hs i w,
    jacobian_iff_probe.mp g φ hφ hs i w, neg_add]

theorem WeakJacobian.smul (h : WeakJacobian v q T) (c : ℝ) :
    WeakJacobian (c • v) (c • q) T := by
  apply jacobian_iff_probe.mpr
  intro φ hφ hs i w
  rw [Pi.smul_apply, real_inner_smul_right, real_inner_smul_right,
    jacobian_iff_probe.mp h φ hφ hs i w, mul_neg]

theorem WeakJacobian.sub (h : WeakJacobian v q T) (g : WeakJacobian u r T) :
    WeakJacobian (v-u) (q-r) T := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add (g.smul (-1))

end
end NoSlip.NS
