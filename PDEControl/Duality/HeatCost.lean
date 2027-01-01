module
public import PDEControl.Duality.InteriorHeat

@[expose] public section
namespace PDEControl.Duality
open MeasureTheory Set Real Papers.arxiv_2008_02094
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Moment synthesis with an explicit bound in terms of the time duals and spatial visibility. -/
theorem vector_moments_cost {T : ℝ} (f q : ℕ → ℝ → ℝ) (v : ℕ → H) (a : ℕ → ℝ)
    (hf : ∀ n, Continuous (f n)) (hq : ∀ n, Continuous (q n))
    (hd : ∀ m n, (∫ t in Ioc 0 T, q n t * f m t) = if m = n then 1 else 0)
    (hs : Summable fun n => √(∫ t in Ioc 0 T, q n t ^ 2))
    {δ M : ℝ} (hp : 0 < δ) (hv : ∀ n, δ ≤ ‖v n‖) (ha : ∀ n, |a n| ≤ M) :
    ∃ u : Lp H 2 (volume.restrict (Ioc 0 T)),
      ‖u‖ ≤ (M/δ) * (∑' n, √(∫ t in Ioc 0 T, q n t ^ 2)) ∧
      ∀ m, (∫ t in Ioc 0 T, f m t * inner ℝ (v m) (u t)) = a m := by
  let V := fun m => (profile_memLp (T := T) (hf m) (v m)).toLp _
  let W := fun n => (‖v n‖^2)⁻¹ • (profile_memLp (T := T) (hq n) (v n)).toLp _
  have hpos (n : ℕ) := hp.trans_le (hv n)
  have hdual (m n : ℕ) : inner ℝ (V m) (W n) = if m = n then 1 else 0 := by
    unfold V W
    rw [real_inner_smul_right,L2.inner_def]
    have he : (∫ t in Ioc 0 T, inner ℝ (V m t)
        (((profile_memLp (T := T) (hq n) (v n)).toLp _) t)) =
        ∫ t in Ioc 0 T, q n t * f m t * inner ℝ (v m) (v n) := by
      apply integral_congr_ae
      filter_upwards [(profile_memLp (T := T) (hf m) (v m)).coeFn_toLp,
        (profile_memLp (T := T) (hq n) (v n)).coeFn_toLp] with t hm hn
      unfold V
      rw [hm,hn,real_inner_smul_left,real_inner_smul_right]
      ring
    unfold V at he
    rw [he,integral_mul_const,hd]
    split
    · subst n
      rw [one_mul,real_inner_self_eq_norm_sq,inv_mul_cancel₀ (pow_ne_zero _ (hpos m).ne')]
    · ring
  have hle : ∀ n, |a n| * ‖W n‖ ≤ M/δ * √(∫ t in Ioc 0 T, q n t ^ 2) := by
    intro n
    unfold W
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (sq_nonneg ‖v n‖),profile_norm (hq n)]
    have e := div_le_div₀ ((abs_nonneg _).trans (ha n)) (ha n) hp (hv n)
    convert mul_le_mul_of_nonneg_right e (sqrt_nonneg (∫ t in Ioc 0 T, q n t ^ 2)) using 1
    have := hpos n
    field_simp
  have hsum : Summable fun n => |a n| * ‖W n‖ :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle (hs.mul_left (M/δ))
  obtain ⟨u,hu,hb⟩ := moment_synthesis V W a hdual hsum
  refine ⟨u,hb.trans ?_,fun m => ?_⟩
  · rw [← tsum_mul_left]
    exact hsum.tsum_le_tsum hle (hs.mul_left _)
  rw [← hu m,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(profile_memLp (T := T) (hf m) (v m)).coeFn_toLp] with t ht
  unfold V
  rw [ht,real_inner_smul_left]


variable {T : ℝ}

/-- One finite cost constant for every initial datum controlled from an interior interval. -/
theorem interval_heat_cost (ht : 0 < T) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : HeatState, ∃ f : ℝ → HeatState,
      ∃ hf : MemLp f 2 (volume.restrict (Ioc 0 T)), ‖hf.toLp f‖ ≤ C * ‖x‖ ∧
      (∀ t, ∀ᵐ z ∂volume.restrict (Ioo 0 π), z ∉ Ioo a b → f t z = 0) ∧
      ContinuousOn (heatPath x f) (Icc 0 T) ∧ heatPath x f 0 = x ∧ heatPath x f T = 0 := by
  let B := controlOp (Ioo a b) measurableSet_Ioo
  obtain ⟨δ,hδ,hv⟩ := interval_visibility ha hab hb
  obtain ⟨q,hq,hd,hs⟩ := heat_time_duals ht
  let Q := ∑' n, √(∫ t in Ioc 0 T, q n t ^ 2)
  refine ⟨Q/δ,div_nonneg (tsum_nonneg (fun _ => sqrt_nonneg _)) hδ.le,fun x => ?_⟩
  have hx (n : ℕ) : |-⟪sineBasis n,x⟫| ≤ ‖x‖ := by
    rw [abs_neg]
    simpa [sineBasis.orthonormal.norm_eq_one n] using abs_real_inner_le_norm (sineBasis n) x
  obtain ⟨u,hcost,hu⟩ := vector_moments_cost (fun n t => exp (heatRate n*t)) q
    (fun n => B (sineBasis n)) _ (fun n => by fun_prop) hq hd hs hδ hv hx
  let f := fun t => B (u t)
  have hf : MemLp f 2 (volume.restrict (Ioc 0 T)) := B.comp_memLp u
  have hi : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (hf.integrable one_le_two)
  refine ⟨f,hf,?_,?_,heat_path_continuous ht.le x hi,?_,(heat_null_iff_moments ht.le x hi).mpr ?_⟩
  · have he : hf.toLp f = B.compLp u := Lp.ext (hf.coeFn_toLp.trans (Filter.EventuallyEq.symm (B.coeFn_compLp u)))
    rw [he]
    apply (B.norm_compLp_le u).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) (norm_controlOp_le _ _)).trans
    exact hcost.trans_eq (by unfold Q; ring)
  · intro t
    filter_upwards [controlOp_ae_eq (Ioo a b) measurableSet_Ioo (u t)] with z hz
    intro h
    exact hz.trans (indicator_of_notMem h _)
  · simp [heatPath,sine_heat_initial le_rfl]
  · intro n
    have he (s : ℝ) : ⟪B (sineBasis n),u s⟫ = ⟪sineBasis n,f s⟫ := by
      rw [terminal_duality]
      unfold B f
      rw [controlOp_adjoint]
    simpa only [he] using hu n

/-- Uniform L² cost of null control from any nonempty open subregion at a fixed positive time. -/
theorem interior_heat_cost (ht : 0 < T) {ω : Set ℝ} (hω : IsOpen ω) (hne : ω.Nonempty)
    (hsub : ω ⊆ Ioo 0 π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : HeatState, ∃ f : ℝ → HeatState,
      ∃ hf : MemLp f 2 (volume.restrict (Ioc 0 T)), ‖hf.toLp f‖ ≤ C * ‖x‖ ∧
      (∀ t, ∀ᵐ z ∂volume.restrict (Ioo 0 π), z ∉ ω → f t z = 0) ∧
      ContinuousOn (heatPath x f) (Icc 0 T) ∧ heatPath x f 0 = x ∧ heatPath x f T = 0 := by
  obtain ⟨y,hy⟩ := hne
  obtain ⟨a,b,hyab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hω.mem_nhds hy)
  have ha := (hsub hy).1
  have hb := (hsub hy).2
  obtain ⟨C,hC,hcost⟩ := interval_heat_cost ht (le_max_left 0 a)
    ((max_lt ha hyab.1).trans (lt_min hb hyab.2)) (min_le_left π b)
  refine ⟨C,hC,fun x => ?_⟩
  obtain ⟨f,hf,hn,hl,hc,h0,hT⟩ := hcost x
  refine ⟨f,hf,hn,fun t => ?_,hc,h0,hT⟩
  filter_upwards [hl t] with z hz
  exact fun h => hz fun h' => h (hs ⟨(le_max_right _ _).trans_lt h'.1,h'.2.trans_le (min_le_right _ _)⟩)

end PDEControl.Duality
