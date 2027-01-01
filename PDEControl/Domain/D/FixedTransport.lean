/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.TransportFamily
public import PDEControl.Domain.D.BoundedLp

@[expose] public section

/-! First keep a continuous ambient field fixed. We only need boundedness
on one compact set containing every inverse image of the domain. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS Set Filter MeasureTheory
open scoped Topology
variable {d : ℕ} {D : Set (Space d)} {G : Space d → Space d}
variable {M : ℕ → Motion D G} {A : MatrixField d} {c : ℝ}

theorem mem_restricted (hd : Regular D) {f : Space d → Space d} (hf : Continuous f) :
    MemLp f 2 (volume.restrict D) := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hd.bounded.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hd.bounded.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
  exact hC x (subset_closure hx)

theorem Family.transport_mem (h : Family M A c) (hd : Regular D)
    {f : Space d → Space d} (hf : Continuous f) (n : ℕ) :
    MemLp (transport (M n) A f) 2 (volume.restrict D) :=
  mem_restricted hd (h.transport_continuous hf n)

theorem Family.fixed_limit (h : Family M A c) (hd : Regular D)
    (hg : Continuous G) (hc : HasCompactSupport G)
    (ht : Tendsto (fun n => (M n).t) atTop (𝓝 0))
    {f : Space d → Space d} (hf : Continuous f) :
    Tendsto (fun n => (h.transport_mem hd hf n).toLp _) atTop
      (𝓝 (c • (mem_restricted hd hf).toLp f)) := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hd.bounded.measure_lt_top.ne
  have hK := hd.bounded.isCompact_closure.union hc.isCompact
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually_bound hd hc ht)
  apply (tendsto_add_atTop_iff_nat N).mp
  apply bounded_target (by norm_num) (fun n => h.transport_mem hd hf (n+N)) _ (2*C)
  · intro n
    filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with y hy
    let m := M (n+N)
    let x := m.e.symm y
    have hx : m.e x ∈ D := by simpa [x] using hy
    have hb : ‖A m.t x‖ ≤ 2 := hN _ (Nat.le_add_left _ _) x hx
    exact ((A m.t x).le_opNorm (f x)).trans (mul_le_mul hb
      (hC x (m.inverse_region hx)) (norm_nonneg _) (by norm_num))
  · filter_upwards [Lp.coeFn_smul c ((mem_restricted hd hf).toLp f),
      (mem_restricted hd hf).coeFn_toLp] with y hy he
    rw [hy,Pi.smul_apply,he]
    exact (h.point_limit hg hc ht hf y).comp (tendsto_add_atTop_nat N)

end
end NoSlip.Push
