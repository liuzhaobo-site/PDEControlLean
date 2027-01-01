module
public import PDEControl.Duality.HeatBalance
public import PDEControl.Duality.HeatEnergy
public import PDEControl.Duality.HeatCost

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Set Real Filter Papers.arxiv_2008_02094 PDEControl.NS.Cutoff
open scoped Topology RealInnerProductSpace
variable {T : ℝ} {x : HeatState} {y f g : ℝ → HeatState}

/-- Equivalence of the spectral mild solution and the integrated Dirichlet weak solution. -/
theorem heat_weak_iff (ht : 0 ≤ T) (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    RodWeak T x f y ↔ EqOn y (heatPath x f) (Icc 0 T) := by
  constructor
  · rintro ⟨_,hc,h0,g,hg,hy,h⟩
    refine (rod_modes ht hf).mpr ⟨h0,fun n => ?_⟩
    have hu : ContinuousOn (fun t => heatRate n * ⟪sineBasis n,y t⟫) (Icc 0 T) :=
      continuousOn_const.mul (continuousOn_const.inner hc)
    have hi := (rod_source hf (sineBasis n)).sub
      (hu.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    apply rod_ac_congr ht (rod_primitive ⟪sineBasis n,x⟫
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hi))
    intro t hm
    exact ((rod_modal_balance hf hg hy n hm).mp (h _ _ (rod_wave n) t hm)).symm
  · intro he
    have hc := (heat_path_continuous ht x ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (hf.integrable one_le_two))).congr he
    obtain ⟨h0,hm⟩ := (rod_modes ht hf).mp he
    let F := fun n t => rodFreq n * ⟪sineBasis n,y t⟫
    have hF (n : ℕ) : ContinuousOn (F n) (Ioc 0 T) :=
      continuousOn_const.mul (continuousOn_const.inner (hc.mono Ioc_subset_Icc_self))
    have hi (n : ℕ) : IntegrableOn (fun t => F n t ^ 2) (Ioc 0 T) := by
      have h : ContinuousOn (F n) (Icc 0 T) :=
        continuousOn_const.mul (continuousOn_const.inner hc)
      exact (h.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    obtain ⟨ha,hb⟩ := rod_tonelli (F := fun n t => F n t ^ 2)
      (fun _ _ => sq_nonneg _) hi (rod_energy ht hf he)
    have hg : MemLp (fun t => rodSeries (y t)) 2 (volume.restrict (Ioc 0 T)) := by
      have hme : AEStronglyMeasurable (fun t => rodSeries (y t)) (volume.restrict (Ioc 0 T)) :=
        AEStronglyMeasurable.tsum (f := fun n t => F n t • rodCos n)
          (fun n => ((hF n).smul continuousOn_const).aestronglyMeasurable measurableSet_Ioc)
      apply (memLp_two_iff_integrable_sq_norm hme).mpr
      apply hb.congr
      filter_upwards [ha] with t ht'
      exact (rod_series ht').2.2.symm
    have hy : ∀ᵐ t ∂volume.restrict (Ioc 0 T), RodGradient (y t) (rodSeries (y t)) :=
      ha.mono fun _ hs => (rod_series hs).2.1
    refine ⟨hf.integrable one_le_two,hc,h0,_,hg,hy,fun v w hv t ht' => rod_density _ _ (fun n => ?_) v w hv⟩
    apply (rod_modal_balance hf hg hy n ht').mpr
    rw [rod_increment ht (hm n) ht',h0]
    ring

/-- The same localized control drives every weak solution to zero at linear cost. -/
theorem interior_heat_weak_cost (ht : 0 < T) {ω : Set ℝ} (hω : IsOpen ω) (hne : ω.Nonempty)
    (hsub : ω ⊆ Ioo 0 π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : HeatState, ∃ f : ℝ → HeatState,
      ∃ hf : MemLp f 2 (volume.restrict (Ioc 0 T)), ‖hf.toLp f‖ ≤ C * ‖x‖ ∧
      (∀ t, ∀ᵐ z ∂volume.restrict (Ioo 0 π), z ∉ ω → f t z = 0) ∧
      RodWeak T x f (heatPath x f) ∧ ∀ y, RodWeak T x f y → y T = 0 := by
  obtain ⟨C,hC,h⟩ := interior_heat_cost ht hω hne hsub
  refine ⟨C,hC,fun x => ?_⟩
  obtain ⟨f,hf,hb,hl,_,_,hz⟩ := h x
  exact ⟨f,hf,hb,hl,(heat_weak_iff ht.le hf).mpr (fun _ _ => rfl),
    fun y hy => (((heat_weak_iff ht.le hf).mp hy) (right_mem_Icc.mpr ht.le)).trans hz⟩

end PDEControl.Duality
