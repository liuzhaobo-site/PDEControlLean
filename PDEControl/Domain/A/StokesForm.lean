/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.StokesInverse
public import PDEControl.Domain.A.Rellich
public import PDEControl.Domain.A.StokesBasis

@[expose] public section

/-! The compact operator is the solution operator for the actual
no-slip variational problem. Its eigenvectors solve the Stokes graph. -/
namespace NoSlip.Form
noncomputable section
open NoSlip.NS Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
variable {d : ℕ} {D : Set (Space d)}

structure Spectrum (D : Set (Space d)) where
  Index : Type
  countable : Countable Index
  basis : HilbertBasis Index ℝ (State D)
  rate : Index → ℝ
  positive : ∀ i, 0 < rate i
  eigen : ∀ i, Stokes (basis i) (rate i • basis i)
  finite : ∀ R : ℝ, {i | rate i ≤ R}.Finite

variable [NeZero d]

theorem inverse_compact (hd : Regular D) : IsCompactOperator (inverse hd) :=
  (compact_inclusion hd).comp_clm (solve hd)

theorem Spectrum.resolvent (s : Spectrum D) (hd : Regular D) (i : s.Index) :
    inverse hd (s.basis i) = (s.rate i)⁻¹ • s.basis i := by
  have he := (stokes_iff hd _ _).mp (s.eigen i)
  rw [map_smul] at he
  exact (eq_inv_smul_iff₀ (s.positive i).ne').mpr he

theorem spectrum_exists (hd : Regular D) : Nonempty (Spectrum D) := by
  obtain ⟨ι,hi,b,r,hp,he,hf⟩ := Analysis.A.compact_positive_basis (inverse hd)
    (inverse_compact hd) (inverse_injective hd) (inverse_symmetric hd) (inverse_nonneg hd)
  refine ⟨⟨ι,hi,b,r,hp,?_,hf⟩⟩
  intro i
  apply (stokes_iff hd _ _).mpr
  rw [map_smul,he,smul_inv_smul₀ (hp i).ne']

end
end NoSlip.Form

namespace NoSlip.Analysis.A
open NoSlip.NS NoSlip.Form Set
open scoped RealInnerProductSpace
variable {d : ℕ} [NeZero d] {D : Set (Space d)}

theorem coercive_compact_inverse (hd : Regular D) :
    (∃ K : ℝ, 0 < K ∧ ∀ (v : State D) (q : Grad D), Dirichlet v.val q →
      ‖v‖^2 ≤ K^2 * diss q) ∧
    IsCompactOperator (inclusion hd) ∧
    (∃ T : State D →L[ℝ] State D, (∀ u f, Stokes u f ↔ T f = u) ∧
      IsCompactOperator T ∧ Function.Injective T ∧ T.IsSymmetric ∧ ∀ f, 0 ≤ ⟪T f,f⟫) ∧
    Nonempty (Spectrum D) :=
  ⟨poincare hd,compact_inclusion hd,⟨inverse hd,stokes_iff hd,inverse_compact hd,
    inverse_injective hd,inverse_symmetric hd,inverse_nonneg hd⟩,spectrum_exists hd⟩

end NoSlip.Analysis.A
