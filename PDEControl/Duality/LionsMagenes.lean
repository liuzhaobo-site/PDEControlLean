module
public import PDEControl.Duality.VectorTests
public import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open PDEControl.KdV MeasureTheory Set NoSlip.NS NoSlip.Form
open scoped RealInnerProductSpace
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}
  {G : GelfandTriple V H} {u : ℝ → V} {d : ℝ → StrongDual ℝ V}

/-- The energy increment holds between any two closed interval times for any
continuous pivot representative of the energy class. -/
theorem lions_magenes_energy (h : EnergyEvolution G T u d)
    {w : ℝ → H} (hw : ContinuousOn w (Icc 0 T))
    (he : (fun t => G.J (u t)) =ᵐ[intervalMeasure T] w)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖w t‖ ^ 2 - ‖w s‖ ^ 2 = 2 * ∫ r in s..t, d r (u r) :=
  (energy_vector_tests h).norm_sq_sub_norm_sq_eq_of_gelfandDual h.1 h.2.1 hw he hs ht

/-- Integration by parts for two energy class trajectories, including endpoint times. -/
theorem lions_magenes_pair (h : EnergyEvolution G T u d)
    {z : ℝ → V} {e : ℝ → StrongDual ℝ V} (k : EnergyEvolution G T z e)
    {w q : ℝ → H} (hw : ContinuousOn w (Icc 0 T)) (hq : ContinuousOn q (Icc 0 T))
    (he : (fun t => G.J (u t)) =ᵐ[intervalMeasure T] w)
    (hz : (fun t => G.J (z t)) =ᵐ[intervalMeasure T] q)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ⟪w t, q t⟫ - ⟪w s, q s⟫ = ∫ r in s..t, (d r (z r) + e r (u r)) :=
  (energy_vector_tests h).inner_sub_inner_eq_integral_of_gelfandDual (energy_vector_tests k)
    h.1 h.2.1 k.1 k.2.1 hw hq he hz hs ht

/-- Uniform bound by the mean square pivot norm and the integral of absolute dual work. -/
theorem lions_magenes_bound (h : EnergyEvolution G T u d) (hT : 0 < T)
    {w : ℝ → H} (hw : ContinuousOn w (Icc 0 T))
    (he : (fun t => G.J (u t)) =ᵐ[intervalMeasure T] w) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖w t‖ ^ 2 ≤ (⨍ s in Ioo 0 T, ‖G.J (u s)‖ ^ 2) + 2 * ∫ s in Ioo 0 T, |d s (u s)| :=
  (energy_vector_tests h).norm_sq_le_of_gelfandDual hT h.1 h.2.1 hw he ht

/-- The Lions–Magenes representative is unique on the closed interval for positive time. -/
theorem pivot_representative_unique {Y : Type*} [MetricSpace Y] (hT : 0 < T) {w z : ℝ → Y}
    (hw : ContinuousOn w (Icc 0 T)) (hz : ContinuousOn z (Icc 0 T))
    (he : w =ᵐ[intervalMeasure T] z) : EqOn w z (Icc 0 T) := by
  apply Measure.eqOn_Icc_of_ae_eq volume hT.ne _ hw hz
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact he

/-- Lions–Magenes with simultaneous pivot continuity, dual evolution and energy balance.
The hypotheses only involve L² data and scalar distributional tests. -/
theorem lions_magenes [CompleteSpace H] (h : EnergyEvolution G T u d) :
    ∃ w : ℝ → H, ContinuousOn w (Icc 0 T) ∧
      (fun t => G.J (u t)) =ᵐ[intervalMeasure T] w ∧
      WeakEvolution T (fun t => pivot G (w t)) d ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        ‖w t‖ ^ 2 - ‖w s‖ ^ 2 = 2 * ∫ r in s..t, d r (u r) := by
  obtain ⟨w,hw,he⟩ :=
    (energy_vector_tests h).exists_continuousOn_ae_eq_of_gelfandDual h.1 h.2.1
  exact ⟨w, hw, he, pivot_weak_evolution h hw he, fun _ hs _ ht =>
    lions_magenes_energy h hw he hs ht⟩

/-- The continuous representative satisfies the dual Bochner primitive identity at every time. -/
theorem pivot_primitive [CompleteSpace H] (hT : 0 < T) (h : EnergyEvolution G T u d) :
    ∃ w : ℝ → H, ContinuousOn w (Icc 0 T) ∧
      (fun t => G.J (u t)) =ᵐ[intervalMeasure T] w ∧
      ∀ t ∈ Icc 0 T, pivot G (w t) = pivot G (w 0) + ∫ r in (0:ℝ)..t, d r := by
  obtain ⟨w,hw,he,hy,_⟩ := lions_magenes h
  exact ⟨w,hw,he,(weak_evolution_iff hT hy.1 hy.2.1).mp hy⟩

/-- The Stokes energy class has a continuous solenoidal representative and a work identity. -/
theorem stokes_lions_magenes {n : ℕ} [NeZero n] {D : Set (Space n)} (hd : Regular D)
    {v : ℝ → Energy D} {f : ℝ → StrongDual ℝ (Energy D)}
    (h : EnergyEvolution (stokes_triple hd) T v f) :
    ∃ w : ℝ → State D, ContinuousOn w (Icc 0 T) ∧
      (fun t => inclusion hd (v t)) =ᵐ[intervalMeasure T] w ∧
      ∀ t ∈ Icc 0 T, ‖w t‖ ^ 2 - ‖w 0‖ ^ 2 = 2 * ∫ r in (0:ℝ)..t, f r (v r) := by
  let _ := energy_complete hd
  obtain ⟨w,hw,he,_,hi⟩ := lions_magenes h
  exact ⟨w,hw,he,fun t ht => hi 0 (left_mem_Icc.mpr (ht.1.trans ht.2)) t ht⟩

end PDEControl.Duality
