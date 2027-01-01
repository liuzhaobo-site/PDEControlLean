/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D255_Amplitude
public import Mathlib.MeasureTheory.Measure.Restrict

@[expose] public section

namespace PDEControl.NS.Energy

open Set MeasureTheory Filter
set_option autoImplicit false

/-- The full-interval bound localizes to every nontrivial ordered
    subinterval, without changing the good-time predicate. -/
theorem d13_local_amplitude_64
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {a b M : ℝ} (u : ℝ → H)
    (hw : d13WeakContinuousOn u (Icc a b))
    (hM : ∀ x ∈ Icc a b, ‖u x‖ ≤ M)
    (F G : ℝ → ℝ) (P : ℝ → Prop)
    (hF : IntegrableOn F (Ioc a b) volume)
    (hG : IntegrableOn G (Ioc a b) volume)
    (hF2 : IntegrableOn (fun x => F x ^ 2) (Ioc a b) volume)
    (hG2 : IntegrableOn (fun x => G x ^ 2) (Ioc a b) volume)
    (hFn : ∀ x, 0 ≤ F x) (hGn : ∀ x, 0 ≤ G x)
    (hP : ∀ᵐ x ∂(volume.restrict (Ioc a b)), P x)
    (htest : d13TestEstimate a b u F G P)
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    ‖u t-u s‖ ^ 2 ≤ 64*(∫ x in Ioc s t, F x ^ 2+G x ^ 2) := by
  rcases lt_or_eq_of_le hst with hst' | heq
  · have hcc : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
    have hoc : Ioc s t ⊆ Ioc a b := Ioc_subset_Ioc has htb
    have hw' : d13WeakContinuousOn u (Icc s t) :=
      fun L => (hw L).mono hcc
    have hM' : ∀ x ∈ Icc s t, ‖u x‖ ≤ M :=
      fun x hx => hM x (hcc hx)
    have hP' : ∀ᵐ x ∂(volume.restrict (Ioc s t)), P x :=
      ae_restrict_of_ae_restrict_of_subset hoc hP
    have htest' : d13TestEstimate s t u F G P := by
      intro r x y hr hx hy hp hxy
      exact htest r x y (hcc hr) (hcc hx) (hcc hy) hp hxy
    exact d13_hilbert_amplitude_64 hst' u hw' hM' F G P
      (hF.mono_set hoc) (hG.mono_set hoc)
      (hF2.mono_set hoc) (hG2.mono_set hoc)
      hFn hGn hP' htest'
      s ⟨le_rfl, hst⟩ t ⟨hst, le_rfl⟩
  · subst t
    simp

end PDEControl.NS.Energy
