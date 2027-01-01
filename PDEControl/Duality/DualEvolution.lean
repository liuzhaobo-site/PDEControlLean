module
public import PDEControl.Duality.IntervalSobolev
public import PDEControl.Duality.HeatTime

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open Papers.arxiv_2008_02094 MeasureTheory Set Filter PDEControl.KdV
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {T : ℝ} {y d : ℝ → V →L[ℝ] ℝ}

/-- Distributional evolution in a real dual space tested against all spatial vectors. -/
def WeakEvolution (T : ℝ) (y d : ℝ → V →L[ℝ] ℝ) :=
  ContinuousOn y (Icc 0 T) ∧ MemLp d 2 (intervalMeasure T) ∧
  ∀ v, HasIntervalWeakDeriv T (fun t => y t v) (fun t => d t v)

/-- Pairing a square integrable dual forcing with a fixed vector preserves integrability. -/
theorem dual_pair_mem (hd : MemLp d 2 (intervalMeasure T)) (v : V) :
    MemLp (fun t => d t v) 2 (intervalMeasure T) :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp_memLp' hd

/-- Distributional evolution is equivalent to an identity in the dual space at every time. -/
theorem weak_evolution_iff (ht : 0 < T) (hy : ContinuousOn y (Icc 0 T))
    (hd : MemLp d 2 (intervalMeasure T)) :
    WeakEvolution T y d ↔ ∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0:ℝ)..t, d s := by
  have hi : IntegrableOn d (Ioc 0 T) := by
    rw [IntegrableOn,← restrict_Ioo_eq_restrict_Ioc]
    exact hd.integrable one_le_two
  have hc (v : V) : ContinuousOn (fun t => y t v) (Icc 0 T) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hy
  have he (v : V) {t : ℝ} (hm : t ∈ Icc 0 T) :
      (∫ s in (0:ℝ)..t, d s) v = ∫ s in (0:ℝ)..t, d s v := by
    rw [intervalIntegral.integral_of_le hm.1,intervalIntegral.integral_of_le hm.1]
    exact ContinuousLinearMap.integral_apply (hi.mono_set (Ioc_subset_Ioc_right hm.2)) v
  constructor
  · intro h t hm
    ext v
    have ha := (interval_h1_iff ht (hc v) (dual_pair_mem hd v)).mp
      ⟨continuousOn_interval_memLp (hc v),dual_pair_mem hd v,h.2.2 v⟩
    change y t v = y 0 v + (∫ s in (0:ℝ)..t, d s) v
    rw [he v hm,rod_increment ht.le ha hm]
    ring
  · intro h
    refine ⟨hy,hd,fun v => ?_⟩
    suffices ha : RodAC T (fun t => y t v) (fun t => d t v) from
      ((interval_h1_iff ht (hc v) (dual_pair_mem hd v)).mpr ha).2.2
    apply rod_ac_congr ht.le (rod_primitive (y 0 v)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mpr
        ((dual_pair_mem hd v).integrable one_le_two)))
    intro t hm
    change y 0 v + (∫ s in (0:ℝ)..t, d s v) = y t v
    rw [h t hm,← he v hm]
    rfl

/-- Uniqueness in the continuous dual for prescribed forcing and initial state. -/
theorem weak_evolution_unique (ht : 0 < T) {z : ℝ → V →L[ℝ] ℝ}
    (hy : WeakEvolution T y d) (hz : WeakEvolution T z d) (h : y 0 = z 0) :
    EqOn y z (Icc 0 T) := by
  intro t hm
  rw [(weak_evolution_iff ht hy.1 hy.2.1).mp hy t hm,
    (weak_evolution_iff ht hz.1 hz.2.1).mp hz t hm,h]

/-- A Dirichlet heat solution satisfies the distributional evolution equation in H⁻¹. -/
theorem rod_weak_evolution (ht : 0 < T) {f u : ℝ → HeatState} {x : HeatState}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) (hu : RodWeak T x f u) :
    ∃ g : ℝ → HeatState, MemLp g 2 (volume.restrict (Ioc 0 T)) ∧
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), RodGradient (u s) (g s)) ∧
      WeakEvolution T (fun t => rodEmbed (u t)) (fun t => rodEmbed (f t) - rodFlux (g t)) := by
  obtain ⟨g,hg,he,hm,ha⟩ := rod_time_derivative ht.le hf hu
  rw [← restrict_Ioo_eq_restrict_Ioc] at hm
  have hc := rodEmbed.continuous.comp_continuousOn hu.2.1
  refine ⟨g,hg,he,hc,hm,fun v => ?_⟩
  exact ((interval_h1_iff ht ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hc)
    (dual_pair_mem hm v)).mpr (ha v)).2.2

end PDEControl.Duality
