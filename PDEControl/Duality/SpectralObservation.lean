module
public import PDEControl.NS.SpectralOperators
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
namespace PDEControl.Duality
open PDEControl.NS.Cutoff Real
open scoped RealInnerProductSpace
variable {ι H Y : Type*} [DecidableEq ι] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A bounded reconstruction on a low frequency space gives its spectral inequality. -/
theorem spectral_of_reconstruction (B : H →L[ℝ] Y) (D : Y →L[ℝ] H) (x : H)
    (he : D (B x) = x) : ‖x‖ ≤ ‖D‖ * ‖B x‖ := by
  simpa only [he] using D.le_opNorm (B x)

/-- A finite family biorthogonal to the observed basis yields a spectral inequality with explicit cost. -/
theorem spectral_biorthogonal (b : HilbertBasis ι ℝ H) (I : Finset ι)
    (B : H →L[ℝ] Y) (d : ι → Y →L[ℝ] ℝ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, d i (B (b j)) = if i = j then 1 else 0) (x : H) :
    ‖finiteCut b (fun j => b j) I x‖ ≤
      (∑ i ∈ I, ‖d i‖) * ‖B (finiteCut b (fun j => b j) I x)‖ := by
  let z := finiteCut b (fun j => b j) I x
  have h (i : ι) (hi : i ∈ I) : d i (B z) = inner ℝ (b i) x := by
    unfold z
    rw [finiteCut_apply,map_sum,map_sum]
    simp only [map_smul,smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [hd i hi i hi]
    · intro j hj hji
      simp [hd i hi j hj,Ne.symm hji]
  change ‖z‖ ≤ _ * ‖B z‖
  rw [Finset.sum_mul]
  conv_lhs => unfold z; rw [finiteCut_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_smul,b.orthonormal.norm_eq_one i,mul_one,← h i hi]
  exact (d i).le_opNorm _

/-- A finite spectral cutoff is idempotent. -/
theorem spectral_projection (b : HilbertBasis ι ℝ H) (I : Finset ι) (x : H) :
    let P := finiteCut b (fun j => b j) I
    P (P x) = P x := by
  dsimp only
  rw [finiteCut_apply]
  conv_rhs => rw [finiteCut_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [finiteCut_coeff, ite_eq_left hi]

/-- Parseval transfers coefficient decay outside the observed band to a Hilbert tail estimate. -/
theorem spectral_tail (b : HilbertBasis ι ℝ H) (I : Finset ι) (x y : H)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∉ I, spectralEnergy b x i ≤ r * spectralEnergy b y i) :
    ‖x - finiteCut b (fun j => b j) I x‖^2 ≤ r * ‖y‖^2 := by
  rw [finiteCut_high_norm_sq,← spectralEnergy_tsum b y,← tsum_mul_left]
  have hs : Summable (fun i => if i ∈ I then 0 else spectralEnergy b x i) := by
    apply Summable.of_nonneg_of_le _ _ (spectralEnergy_summable b x)
    · intro i
      split <;> simp [spectralEnergy,sq_nonneg]
    · intro i
      split <;> simp [spectralEnergy,sq_nonneg]
  apply hs.tsum_le_tsum _ ((spectralEnergy_summable b y).mul_left r)
  intro i
  split
  · exact mul_nonneg hr (sq_nonneg _)
  · exact h i ‹_›

/-- Exponential high-mode dissipation from a diagonal heat evolution over one time window. -/
theorem heat_tail (b : HilbertBasis ι ℝ H) (I : Finset ι) (x y : H)
    (rate : ι → ℝ) {dt A : ℝ} (hg : ∀ i ∉ I, A ≤ dt * rate i)
    (he : ∀ i ∉ I, inner ℝ (b i) x = exp (-(dt*rate i)) * inner ℝ (b i) y) :
    ‖x - finiteCut b (fun j => b j) I x‖^2 ≤ exp (-2*A) * ‖y‖^2 := by
  apply spectral_tail b I x y (exp_pos _).le
  intro i hi
  unfold spectralEnergy
  rw [he i hi,mul_pow,sq (exp _),← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [hg i hi])) (sq_nonneg _)

end PDEControl.Duality
