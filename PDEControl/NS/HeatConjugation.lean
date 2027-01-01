/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-!
A16 / TeX 194--199.  Exact scalar heat-operator conjugation.

All derivatives below are actual Fréchet derivatives on
`ℝ × NS.Space d`.  The spatial gradient is the Euclidean vector of the
Fréchet derivatives in the directions `(0, axis i)`, and the Laplacian
is the sum of the corresponding second directional Fréchet derivatives.
No formal differential symbols or Carleman hypotheses are introduced.
-/

noncomputable section

@[expose] public section
namespace PDEControl.NS.HeatConjugation

open Set
open scoped ContDiff RealInnerProductSpace BigOperators

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
def axis (i : Fin d) : Space d := EuclideanSpace.single i 1

abbrev ST (d : ℕ) := ℝ × Space d

/-- The actual directional Fréchet derivative on space-time. -/
def along (F : ST d → ℝ) (v : ST d) (q : ST d) : ℝ :=
  fderiv ℝ F q v

/-- The actual second directional Fréchet derivative. -/
def along2 (F : ST d → ℝ) (v : ST d) (q : ST d) : ℝ :=
  fderiv ℝ (along F v) q v

/-- Unit time direction in the product space-time. -/
def timeDirection : ST d := (1, 0)

/-- The `i`th spatial coordinate direction in space-time. -/
def spaceDirection (i : Fin d) : ST d := (0, axis i)

/-- Actual time derivative. -/
def timeDerivative (F : ST d → ℝ) (q : ST d) : ℝ :=
  along F timeDirection q

/-- Actual spatial gradient, represented in `NS.Space d`. -/
def spatialGradient (F : ST d → ℝ) (q : ST d) : Space d :=
  WithLp.toLp 2 (fun i : Fin d => along F (spaceDirection i) q)

/-- Actual spatial Laplacian, the sum of diagonal second Fréchet
derivatives in the coordinate directions. -/
def spatialLaplacian (F : ST d → ℝ) (q : ST d) : ℝ :=
  ∑ i : Fin d, along2 F (spaceDirection i) q

/-- The scalar heat operator `∂ₜ + ν Δ` on space-time functions. -/
def heatOperator (ν : ℝ) (F : ST d → ℝ) (q : ST d) : ℝ :=
  timeDerivative F q + ν * spatialLaplacian F q

/-- The true exponential weight `exp(s φ)`. -/
def exponentialWeight (s : ℝ) (φ : ST d → ℝ) (q : ST d) : ℝ :=
  Real.exp (s * φ q)

/-- The actual weighted unknown `exp(s φ) w`. -/
def weightedUnknown (s : ℝ) (φ w : ST d → ℝ) : ST d → ℝ :=
  fun q => exponentialWeight s φ q * w q

/-- A smooth function has a smooth directional derivative. -/
theorem along_contDiff
    (F : ST d → ℝ) (v : ST d)
    (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (along F v) := by
  exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

/-- First directional derivative of a sum. -/
theorem along_add
    (F G : ST d → ℝ) (v q : ST d)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    along (fun z => F z + G z) v q =
      along F v q + along G v q := by
  have hF' : HasFDerivAt F (fderiv ℝ F q) q :=
    (hF.differentiable (by simp) q).hasFDerivAt
  have hG' : HasFDerivAt G (fderiv ℝ G q) q :=
    (hG.differentiable (by simp) q).hasFDerivAt
  have h := hF'.add hG'
  have hv := congrArg (fun L : ST d →L[ℝ] ℝ => L v) h.fderiv
  exact hv

/-- First directional derivative of a product. -/
theorem along_mul
    (F G : ST d → ℝ) (v q : ST d)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    along (fun z => F z * G z) v q =
      along F v q * G q + F q * along G v q := by
  have hF' : HasFDerivAt F (fderiv ℝ F q) q :=
    (hF.differentiable (by simp) q).hasFDerivAt
  have hG' : HasFDerivAt G (fderiv ℝ G q) q :=
    (hG.differentiable (by simp) q).hasFDerivAt
  have h := hF'.mul hG'
  have hv := congrArg (fun L : ST d →L[ℝ] ℝ => L v) h.fderiv
  simpa [along, _root_.add_apply, smul_apply, smul_eq_mul, mul_comm, add_comm] using! hv

/-- Pulling a constant scalar through a directional Fréchet derivative. -/
theorem along_const_mul
    (c : ℝ) (F : ST d → ℝ) (v q : ST d)
    (hF : ContDiff ℝ ∞ F) :
    along (fun z => c * F z) v q = c * along F v q := by
  have hF' : HasFDerivAt F (fderiv ℝ F q) q :=
    (hF.differentiable (by simp) q).hasFDerivAt
  have hc := hF'.const_mul c
  have hv := congrArg (fun L : ST d →L[ℝ] ℝ => L v) hc.fderiv
  simpa [along, smul_apply, smul_eq_mul] using hv

/-- Second directional product rule, derived by differentiating the
first directional product rule. -/
theorem along2_mul
    (F G : ST d → ℝ) (v q : ST d)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    along2 (fun z => F z * G z) v q =
      along2 F v q * G q +
        2 * along F v q * along G v q +
        F q * along2 G v q := by
  have hA : ContDiff ℝ ∞ (along F v) := along_contDiff F v hF
  have hB : ContDiff ℝ ∞ (along G v) := along_contDiff G v hG
  have hEq :
      along (fun z => F z * G z) v =
        fun z => along F v z * G z + F z * along G v z := by
    funext z
    exact along_mul F G v z hF hG
  have hdiff := congrArg (fun H : ST d → ℝ => along H v q) hEq
  have hleft : ContDiff ℝ ∞ (fun z => along F v z * G z) :=
    hA.mul hG
  have hright : ContDiff ℝ ∞ (fun z => F z * along G v z) :=
    hF.mul hB
  have hadd := along_add
    (fun z => along F v z * G z)
    (fun z => F z * along G v z) v q hleft hright
  have h₁ := along_mul (along F v) G v q hA hG
  have h₂ := along_mul F (along G v) v q hF hB
  rw [hadd, h₁, h₂] at hdiff
  change along (along _ v) v q = along (along F v) v q * G q +
    2 * along F v q * along G v q + F q * along (along G v) v q
  rw [hdiff]
  ring

/-- Smoothness of the exponential weight. -/
theorem exponentialWeight_contDiff
    (s : ℝ) (φ : ST d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (exponentialWeight s φ) := by
  have harg : ContDiff ℝ ∞ (fun q : ST d => s * φ q) := by
    exact contDiff_const.mul hφ
  exact Real.contDiff_exp.comp harg

/-- First directional derivative of the true exponential weight. -/
theorem along_exponentialWeight
    (s : ℝ) (φ : ST d → ℝ) (v q : ST d)
    (hφ : ContDiff ℝ ∞ φ) :
    along (exponentialWeight s φ) v q =
      s * exponentialWeight s φ q * along φ v q := by
  have hφ' : HasFDerivAt φ (fderiv ℝ φ q) q :=
    (hφ.differentiable (by simp) q).hasFDerivAt
  have hscale := hφ'.const_mul s
  have hv := congrArg (fun L : ST d →L[ℝ] ℝ => L v) hscale.exp.fderiv
  simpa [exponentialWeight, along, smul_apply, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using! hv

/-- Second directional derivative of the true exponential weight. -/
theorem along2_exponentialWeight
    (s : ℝ) (φ : ST d → ℝ) (v q : ST d)
    (hφ : ContDiff ℝ ∞ φ) :
    along2 (exponentialWeight s φ) v q =
      exponentialWeight s φ q *
        (s * along2 φ v q + s ^ 2 * (along φ v q) ^ 2) := by
  have hW : ContDiff ℝ ∞ (exponentialWeight s φ) :=
    exponentialWeight_contDiff s φ hφ
  have hDφ : ContDiff ℝ ∞ (along φ v) :=
    along_contDiff φ v hφ
  have hscaled : ContDiff ℝ ∞
      (fun z : ST d => s * exponentialWeight s φ z) :=
    contDiff_const.mul hW
  have hEq :
      along (exponentialWeight s φ) v =
        fun z => s * exponentialWeight s φ z * along φ v z := by
    funext z
    exact along_exponentialWeight s φ v z hφ
  have hdiff := congrArg (fun H : ST d → ℝ => along H v q) hEq
  have hprod := along_mul
    (fun z => s * exponentialWeight s φ z)
    (along φ v) v q hscaled hDφ
  have hscale := along_const_mul s (exponentialWeight s φ) v q hW
  rw [hprod, hscale, along_exponentialWeight s φ v q hφ] at hdiff
  unfold along2 along at *
  rw [hdiff]
  ring

/-- First derivative of the conjugated unknown in an arbitrary
space-time direction. -/
theorem along_weightedUnknown
    (s : ℝ) (φ w : ST d → ℝ) (v q : ST d)
    (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w) :
    along (weightedUnknown s φ w) v q =
      exponentialWeight s φ q *
        (along w v q + s * along φ v q * w q) := by
  unfold weightedUnknown
  rw [along_mul
    (exponentialWeight s φ) w v q
    (exponentialWeight_contDiff s φ hφ) hw,
    along_exponentialWeight s φ v q hφ]
  ring

/-- Second derivative of the conjugated unknown in an arbitrary
space-time direction. -/
theorem along2_weightedUnknown
    (s : ℝ) (φ w : ST d → ℝ) (v q : ST d)
    (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w) :
    along2 (weightedUnknown s φ w) v q =
      exponentialWeight s φ q *
        (along2 w v q +
          2 * s * along φ v q * along w v q +
          s * along2 φ v q * w q +
          s ^ 2 * (along φ v q) ^ 2 * w q) := by
  unfold weightedUnknown
  rw [along2_mul
    (exponentialWeight s φ) w v q
    (exponentialWeight_contDiff s φ hφ) hw,
    along_exponentialWeight s φ v q hφ,
    along2_exponentialWeight s φ v q hφ]
  ring

/-- Inner product of the actual spatial gradients is the coordinate
sum of the products of their Fréchet derivatives. -/
theorem spatialGradient_inner
    (F G : ST d → ℝ) (q : ST d) :
    inner ℝ (spatialGradient F q) (spatialGradient G q) =
      ∑ i : Fin d,
        along F (spaceDirection i) q *
          along G (spaceDirection i) q := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [spatialGradient, dotProduct, Pi.star_apply, star_trivial,
    spaceDirection, mul_comm]

/-- The squared norm of the actual spatial gradient is the sum of the
squares of its coordinate Fréchet derivatives. -/
theorem spatialGradient_norm_sq
    (F : ST d → ℝ) (q : ST d) :
    ‖spatialGradient F q‖ ^ 2 =
      ∑ i : Fin d, (along F (spaceDirection i) q) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq (spatialGradient F q)]
  simp [spatialGradient, spaceDirection]

/-- The Laplacian of the weighted unknown, with all coordinate terms
collected into gradient inner products and squared gradient norms. -/
theorem spatialLaplacian_weightedUnknown
    (s : ℝ) (φ w : ST d → ℝ) (q : ST d)
    (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w) :
    spatialLaplacian (weightedUnknown s φ w) q =
      exponentialWeight s φ q *
        (spatialLaplacian w q +
          2 * s * inner ℝ (spatialGradient φ q) (spatialGradient w q) +
          s * spatialLaplacian φ q * w q +
          s ^ 2 * ‖spatialGradient φ q‖ ^ 2 * w q) := by
  have hsum :
      (∑ i : Fin d,
        (along2 w (spaceDirection i) q +
          2 * s * (along φ (spaceDirection i) q *
            along w (spaceDirection i) q) +
          s * (along2 φ (spaceDirection i) q * w q) +
          s ^ 2 * ((along φ (spaceDirection i) q) ^ 2 * w q))) =
        spatialLaplacian w q +
          2 * s * inner ℝ (spatialGradient φ q) (spatialGradient w q) +
          s * spatialLaplacian φ q * w q +
          s ^ 2 * ‖spatialGradient φ q‖ ^ 2 * w q := by
    calc
      _ = (∑ i : Fin d, along2 w (spaceDirection i) q) +
          2 * s * (∑ i : Fin d,
            along φ (spaceDirection i) q *
              along w (spaceDirection i) q) +
          s * (∑ i : Fin d, along2 φ (spaceDirection i) q * w q) +
          s ^ 2 * (∑ i : Fin d,
            (along φ (spaceDirection i) q) ^ 2 * w q) := by
              simp only [Finset.sum_add_distrib]
              rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = spatialLaplacian w q +
          2 * s * inner ℝ (spatialGradient φ q) (spatialGradient w q) +
          s * spatialLaplacian φ q * w q +
          s ^ 2 * ‖spatialGradient φ q‖ ^ 2 * w q := by
              simp only [spatialLaplacian, spatialGradient_inner,
                spatialGradient_norm_sq,← Finset.sum_mul]
              ring
  calc
    spatialLaplacian (weightedUnknown s φ w) q =
        ∑ i : Fin d,
          along2 (weightedUnknown s φ w) (spaceDirection i) q := rfl
    _ = ∑ i : Fin d,
          exponentialWeight s φ q *
            (along2 w (spaceDirection i) q +
              2 * s * (along φ (spaceDirection i) q *
                along w (spaceDirection i) q) +
              s * (along2 φ (spaceDirection i) q * w q) +
              s ^ 2 * ((along φ (spaceDirection i) q) ^ 2 * w q)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [along2_weightedUnknown s φ w (spaceDirection i) q hφ hw]
          ring
    _ = exponentialWeight s φ q *
          (spatialLaplacian w q +
            2 * s * inner ℝ (spatialGradient φ q) (spatialGradient w q) +
            s * spatialLaplacian φ q * w q +
            s ^ 2 * ‖spatialGradient φ q‖ ^ 2 * w q) := by
          rw [← Finset.mul_sum]
          rw [hsum]

/-- Exact cancellation of the two exponential weights. -/
theorem inverseWeight_mul_weight
    (s : ℝ) (φ : ST d → ℝ) (q : ST d) :
    Real.exp (-s * φ q) * exponentialWeight s φ q = 1 := by
  rw [exponentialWeight, ← Real.exp_add]
  simp

/-- The true scalar heat conjugation identity, with all derivatives
defined by Fréchet derivatives on the space-time product. -/
theorem heat_conjugation_identity
    (ν s : ℝ) (φ w : ST d → ℝ) (q : ST d)
    (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w) :
    Real.exp (-s * φ q) *
        heatOperator ν (weightedUnknown s φ w) q =
      timeDerivative w q +
        ν * spatialLaplacian w q +
        2 * ν * s *
          inner ℝ (spatialGradient φ q) (spatialGradient w q) +
        (s * timeDerivative φ q +
          ν * s * spatialLaplacian φ q +
          ν * s ^ 2 * ‖spatialGradient φ q‖ ^ 2) * w q := by
  change Real.exp (-s * φ q) *
      (along (weightedUnknown s φ w) timeDirection q +
        ν * spatialLaplacian (weightedUnknown s φ w) q) =
    along w timeDirection q +
      ν * spatialLaplacian w q +
      2 * ν * s *
        inner ℝ (spatialGradient φ q) (spatialGradient w q) +
      (s * along φ timeDirection q +
        ν * s * spatialLaplacian φ q +
        ν * s ^ 2 * ‖spatialGradient φ q‖ ^ 2) * w q
  rw [along_weightedUnknown s φ w timeDirection q hφ hw,
    spatialLaplacian_weightedUnknown s φ w q hφ hw]
  calc
    Real.exp (-s * φ q) *
        (exponentialWeight s φ q *
            (along w timeDirection q +
              s * along φ timeDirection q * w q) +
          ν * (exponentialWeight s φ q *
            (spatialLaplacian w q +
              2 * s * inner ℝ (spatialGradient φ q)
                (spatialGradient w q) +
              s * spatialLaplacian φ q * w q +
              s ^ 2 * ‖spatialGradient φ q‖ ^ 2 * w q))) =
        (Real.exp (-s * φ q) * exponentialWeight s φ q) *
          (along w timeDirection q +
            s * along φ timeDirection q * w q +
            ν * (spatialLaplacian w q +
              2 * s * inner ℝ (spatialGradient φ q)
                (spatialGradient w q) +
              s * spatialLaplacian φ q * w q +
              s ^ 2 * ‖spatialGradient φ q‖ ^ 2 * w q)) := by ring
    _ = along w timeDirection q +
          s * along φ timeDirection q * w q +
          ν * (spatialLaplacian w q +
            2 * s * inner ℝ (spatialGradient φ q)
              (spatialGradient w q) +
            s * spatialLaplacian φ q * w q +
            s ^ 2 * ‖spatialGradient φ q‖ ^ 2 * w q) := by
          rw [inverseWeight_mul_weight]
          ring
    _ = along w timeDirection q +
          ν * spatialLaplacian w q +
          2 * ν * s *
            inner ℝ (spatialGradient φ q) (spatialGradient w q) +
          (s * along φ timeDirection q +
            ν * s * spatialLaplacian φ q +
            ν * s ^ 2 * ‖spatialGradient φ q‖ ^ 2) * w q := by
          ring

end PDEControl.NS.HeatConjugation
