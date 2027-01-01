/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.EnergyBasis

@[expose] public section

/-! Spectral square root as an unbounded graph on H.
Both directions of the form-domain identity are proved. -/
namespace NoSlip.Form
noncomputable section
open NoSlip.NS Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
variable {d : ℕ} {D : Set (Space d)}

namespace Spectrum
variable (s : Spectrum D)

/-- The coefficient graph specifies both the domain and the output. -/
def Root (u g : State D) : Prop :=
  ∀ i, ⟪s.basis i,g⟫ = Real.sqrt (s.rate i) * ⟪s.basis i,u⟫

theorem root_unique {u g h : State D} (hg : s.Root u g) (hh : s.Root u h) : g = h :=
  eq_of_coeff s.basis fun i => (hg i).trans (hh i).symm

theorem root_sum {u g : State D} (h : s.Root u g) :
    HasSum (fun i => s.rate i * ⟪s.basis i,u⟫^2) (‖g‖^2) := by
  have he (i : s.Index) : ⟪s.basis i,g⟫^2 = s.rate i * ⟪s.basis i,u⟫^2 := by
    rw [h,mul_pow,Real.sq_sqrt (s.positive i).le]
  simpa only [he] using parseval s.basis g

theorem root_exists {u : State D} (h : Summable fun i => s.rate i * ⟪s.basis i,u⟫^2) :
    ∃ g, s.Root u g := by
  apply realize s.basis (a := fun i => Real.sqrt (s.rate i) * ⟪s.basis i,u⟫)
  apply h.congr
  intro i
  rw [mul_pow,Real.sq_sqrt (s.positive i).le]

variable [NeZero d] (hd : Regular D)
include hd

theorem energy_to_root (x : Energy D) :
    ∃ g : State D, s.Root (inclusion hd x) g ∧ ‖g‖^2 = ‖x‖^2 := by
  have hp := parseval (s.energyBasis hd) x
  obtain ⟨g,hg⟩ := realize s.basis hp.summable
  refine ⟨g,fun i => (hg i).trans (s.energy_coeff hd i x),?_⟩
  have he := parseval s.basis g
  simp only [hg] at he
  exact he.unique hp

theorem root_to_energy {u g : State D} (h : s.Root u g) :
    ∃ x : Energy D, inclusion hd x = u := by
  obtain ⟨x,hx⟩ := realize (s.energyBasis hd) (parseval s.basis g).summable
  refine ⟨x,eq_of_coeff s.basis fun i => ?_⟩
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr (s.positive i)).ne'
  rw [← s.energy_coeff,hx,h]

theorem energy_graph (u : State D) (e : ℝ) :
    V D u e ↔ ∃ g : State D, s.Root u g ∧ ‖g‖^2 = e := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨g,hg,he⟩ := s.energy_to_root hd (lift u hq)
    rw [inclusion_lift] at hg
    rw [norm_energy,deriv_lift] at he
    exact ⟨g,hg,he⟩
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨x,hx⟩ := s.root_to_energy hd hg
    obtain ⟨w,hw,he⟩ := s.energy_to_root hd x
    rw [hx] at hw
    have hwg := s.root_unique hw hg
    rw [hwg,norm_energy] at he
    exact ⟨_,hx ▸ inclusion_graph hd x,he.symm⟩

theorem energy_series (u : State D) (e : ℝ) :
    V D u e ↔ HasSum (fun i => s.rate i * ⟪s.basis i,u⟫^2) e := by
  rw [s.energy_graph hd]
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact s.root_sum hg
  · intro he
    obtain ⟨g,hg⟩ := s.root_exists he.summable
    exact ⟨g,hg,(s.root_sum hg).unique he⟩

end Spectrum

end
end NoSlip.Form
