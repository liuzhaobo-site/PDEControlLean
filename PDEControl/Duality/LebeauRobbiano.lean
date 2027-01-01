module
public import PDEControl.Duality.SpectralObservation
public import PDEControl.Duality.Terminal
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace PDEControl.Duality
open Filter Real PDEControl.NS.Cutoff
open scoped Topology
variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Transfer observation on a low frequency component to the whole state, retaining the tail. -/
theorem spectral_split (B : H →L[ℝ] Y) (hb : ‖B‖ ≤ 1) (x p : H)
    {L : ℝ} (hl : 1 ≤ L) (hp : ‖p‖ ≤ L * ‖B p‖) :
    ‖x‖^2 ≤ 8*L^2 * (‖B x‖^2 + ‖x-p‖^2) := by
  have he : ‖B x - B p‖ ≤ ‖x-p‖ := by
    rw [← map_sub]
    exact (B.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hb (norm_nonneg (x-p)))
  have h₁ : ‖B p‖ ≤ ‖B x‖ + ‖x-p‖ := by
    have h := norm_sub_le (B x) (B x-B p)
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add le_rfl he)
  have hl0 : 0 ≤ L := by linarith
  have h₂ : ‖x‖ ≤ L*‖B x‖ + 2*L*‖x-p‖ := by
    have h := norm_add_le (x-p) p
    rw [sub_add_cancel] at h
    nlinarith [mul_le_mul_of_nonneg_left h₁ hl0, mul_le_mul_of_nonneg_right hl (norm_nonneg (x-p))]
  apply (pow_le_pow_left₀ (norm_nonneg x) h₂ 2).trans
  nlinarith only [sq_nonneg (L*‖B x‖-2*L*‖x-p‖),sq_nonneg (L*‖B x‖)]

/-- One Lebeau–Robbiano step after compensating observation growth by high frequency decay. -/
theorem lr_step (B : H →L[ℝ] Y) (hb : ‖B‖ ≤ 1) (x p : H)
    {L R E : ℝ} (hl : 1 ≤ L) (hp : ‖p‖ ≤ L * ‖B p‖)
    (hc : 8*L^2 ≤ exp R) (hd : ‖x-p‖^2 ≤ exp (-2*R)*E) :
    exp (-R)*‖x‖^2 ≤ ‖B x‖^2 + exp (-(2*R))*E := by
  have h := (spectral_split B hb x p hl hp).trans
    (mul_le_mul_of_nonneg_right hc (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  apply (mul_le_mul_of_nonneg_left h (exp_pos (-R)).le).trans
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
  rw [neg_mul] at hd
  exact add_le_add le_rfl hd

/-- Finite telescoping with the unobserved remainder still visible. -/
theorem lr_telescope (w E O : ℕ → ℝ)
    (hs : ∀ n, w n * E n ≤ O n + w (n+1) * E (n+1)) (N : ℕ) :
    w 0 * E 0 ≤ (∑ n ∈ Finset.range N, O n) + w N * E N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,add_assoc]
    exact ih.trans (add_le_add le_rfl (hs N))

/-- A dyadic exponential weight removes a bounded high frequency remainder. -/
theorem lr_observation {A M C : ℝ} (ha : 0 < A) (E O : ℕ → ℝ)
    (hm : ∀ n, E n ≤ M) (hc : ∀ N, (∑ n ∈ Finset.range N, O n) ≤ C)
    (hs : ∀ n, exp (-(A*2^n)) * E n ≤ O n + exp (-(2*(A*2^n))) * E (n+1)) :
    E 0 ≤ exp A * C := by
  let w := fun n : ℕ => exp (-(A*2^n))
  have ht : Tendsto w atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop ha)
  have hstep (n : ℕ) : w n * E n ≤ O n + w (n+1) * E (n+1) := by
    unfold w
    rw [show A*2^(n+1) = 2*(A*2^n) by ring]
    exact hs n
  have he : w 0 * E 0 ≤ C + 0*M :=
    ge_of_tendsto (tendsto_const_nhds.add (ht.mul_const M)) (Eventually.of_forall fun n =>
      (lr_telescope w E O hstep n).trans
        (add_le_add (hc n) (mul_le_mul_of_nonneg_left (hm n) (exp_pos _).le)))
  simp only [w,pow_zero,mul_one,zero_mul,add_zero,exp_neg] at he
  exact (inv_mul_le_iff₀ (exp_pos A)).mp he


variable {ι : Type*} [DecidableEq ι]

/-- Dyadic Lebeau–Robbiano observability from spectral inequalities and diagonal heat decay. -/
theorem heat_observation (b : HilbertBasis ι ℝ H) (I : ℕ → Finset ι)
    (rate : ι → ℝ) (dt L : ℕ → ℝ) (B : ℕ → H →L[ℝ] Y)
    {A : ℝ} (ha : 0 < A) (hb : ∀ n, ‖B n‖ ≤ 1)
    (hl : ∀ n, 1 ≤ L n) (hc : ∀ n, 8*(L n)^2 ≤ exp (A*2^n))
    (hg : ∀ n, ∀ i ∉ I n, A*2^n ≤ dt n * rate i)
    (hs : ∀ n x, let p := finiteCut b (fun j => b j) (I n) x
                 ‖p‖ ≤ L n * ‖B n p‖)
    (x : ℕ → H) {M C : ℝ} (hm : ∀ n, ‖x n‖^2 ≤ M)
    (he : ∀ n, ∀ i ∉ I n, inner ℝ (b i) (x n) =
      exp (-(dt n * rate i)) * inner ℝ (b i) (x (n+1)))
    (ho : ∀ N, (∑ n ∈ Finset.range N, ‖B n (x n)‖^2) ≤ C) :
    ‖x 0‖^2 ≤ exp A * C := by
  refine lr_observation ha (fun n => ‖x n‖^2) _ hm ho ?_
  intro n
  exact lr_step (B n) (hb n) _ _ (hl n) (hs n (x n)) (hc n)
    (heat_tail b (I n) (x n) (x (n+1)) rate (hg n) (he n))

/-- An exponential spectral cost fits the dyadic weight when A dominates twice the growth rate plus log 8. -/
theorem heat_dyadic_cost {A c : ℝ} (hc : log 8 + 2*c ≤ A) (n : ℕ) :
    8*(exp (c*2^n))^2 ≤ exp (A*2^n) := by
  have ht : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hb : log 8 ≤ log 8 * 2^n := le_mul_of_one_le_right (log_nonneg (by norm_num)) ht
  calc
    _ = exp (log 8 + (c*2^n+c*2^n)) := by
      rw [exp_add,exp_log (by norm_num : (0:ℝ) < 8),exp_add,sq]
    _ ≤ _ := exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (2:ℝ)^n)])

/-- A dyadic time mesh and quadratic cutoff growth give the required high frequency exponent. -/
theorem heat_dyadic_gap {T A r : ℝ} (ht : 0 < T) (n : ℕ)
    (hr : (2*A/T)*4^n ≤ r) : A*2^n ≤ (T/2^(n+1))*r := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ T/2^(n+1)))
  rw [show (4:ℝ)^n = (2^n)^2 by rw [← pow_mul,mul_comm, pow_mul]; norm_num,pow_succ]
  apply le_of_eq
  field_simp

/-- Dyadic observation windows exhaust the specified horizon. -/
theorem heat_dyadic_time (T : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, T/2^(n+1)) = T - T/2^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,pow_succ]
    field_simp
    ring

section
variable {X U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [CompleteSpace H]

/-- Convert spectral bounds for adjoint trajectories into a linear minimum norm null controller. -/
theorem heat_null_control (S : X →L[ℝ] H) (K : U →L[ℝ] H)
    (b : HilbertBasis ι ℝ H) (I : ℕ → Finset ι)
    (rate : ι → ℝ) (dt L : ℕ → ℝ) (B : ℕ → H →L[ℝ] Y)
    {A : ℝ} (ha : 0 < A) (hb : ∀ n, ‖B n‖ ≤ 1)
    (hl : ∀ n, 1 ≤ L n) (hc : ∀ n, 8*(L n)^2 ≤ exp (A*2^n))
    (hg : ∀ n, ∀ i ∉ I n, A*2^n ≤ dt n * rate i)
    (hs : ∀ n x, let p := finiteCut b (fun j => b j) (I n) x
                 ‖p‖ ≤ L n * ‖B n p‖)
    (path : H → ℕ → H) (h0 : ∀ φ, ‖S.adjoint φ‖ ≤ ‖path φ 0‖)
    (hm : ∀ φ, ∃ M, ∀ n, ‖path φ n‖^2 ≤ M)
    (he : ∀ φ n, ∀ i ∉ I n, inner ℝ (b i) (path φ n) =
      exp (-(dt n * rate i)) * inner ℝ (b i) (path φ (n+1)))
    (ho : ∀ φ N, (∑ n ∈ Finset.range N, ‖B n (path φ n)‖^2) ≤ ‖K.adjoint φ‖^2) :
    ∃ F : X →L[ℝ] U, ‖F‖ ≤ exp (A/2) ∧ ∀ z, S z + K (F z) = 0 ∧
      ∀ v, S z + K v = 0 → ‖F z‖ ≤ ‖v‖ ∧ (‖v‖ = ‖F z‖ → v = F z) := by
  apply unique_minimal_null_control S K (exp_pos _).le
  intro φ
  obtain ⟨M,hM⟩ := hm φ
  apply (h0 φ).trans
  apply le_of_sq_le_sq _ (mul_nonneg (exp_pos _).le (norm_nonneg _))
  rw [mul_pow,sq (exp _),← exp_add,add_halves]
  exact heat_observation b I rate dt L B ha hb hl hc hg hs (path φ) hM (he φ) (ho φ)
end
end PDEControl.Duality
