module
public import PDEControl.Domain.A.HeatContinuity
public import PDEControl.Duality.DistributedControl

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open NoSlip.NS NoSlip.Form MeasureTheory Set
open scoped RealInnerProductSpace
variable {d : ℕ} [NeZero d] {D : Set (Space d)} {T : ℝ}

/-- Every spectral vector is in the range of the variational inverse. -/
theorem stokes_dense (hd : Regular D) : DenseRange (inverse hd) := by
  obtain ⟨s⟩ := spectrum_exists hd
  have h : Submodule.span ℝ (range s.basis) ≤ LinearMap.range (inverse hd).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,(stokes_iff hd _ _).mp (s.eigen i)⟩
  exact (Submodule.dense_iff_topologicalClosure_eq_top.mpr s.basis.dense_span).mono
    (show (Submodule.span ℝ (range s.basis) : Set (State D)) ⊆ range (inverse hd) from h)

/-- The Stokes inverse satisfies the hypotheses of the abstract Yosida construction. -/
theorem stokes_shifts (hd : Regular D) : ∃ R : ShiftFamily (State D), R.G = inverse hd :=
  shifts_exist _ (inverse_injective hd) (stokes_dense hd) (inverse_nonneg hd)

/-- Equality of the spectral Stokes semigroup and the abstract contraction evolution. -/
theorem stokes_heat_eq (hd : Regular D) (s : Spectrum D) (R : ShiftFamily (State D))
    (hR : R.G = inverse hd) (ht : 0 ≤ T) (x : State D) :
    R.homogeneous T x = s.heat T x := by
  apply eq_of_coeff s.basis
  intro i
  let r := s.rate i
  let z := fun t => ⟪s.basis i,R.homogeneous t (R.G x)⟫
  have hr : 0 < r := s.positive i
  have hz (t : ℝ) (h : 0 ≤ t) : z t = r⁻¹ * ⟪s.basis i,R.homogeneous t x⟫ := by
    unfold z
    rw [R.homogeneous_commute h,hR]
    have e : ⟪inverse hd (s.basis i),R.homogeneous t x⟫ =
        ⟪s.basis i,inverse hd (R.homogeneous t x)⟫ := inverse_symmetric hd _ _
    rw [← e,s.resolvent hd,state_smul_left]
  let g := fun t => Real.exp (t*r)*z t
  have hc : ContinuousOn g (Icc 0 T) :=
    (by fun_prop : ContinuousOn (fun t => Real.exp (t*r)) (Icc 0 T)).mul
      (continuousOn_const.inner (R.homogeneous_continuous ht (R.G x)))
  have hd' (t : ℝ) (hm : t ∈ Ioo 0 T) : HasDerivWithinAt g 0 (Ioi t) t := by
    have hu := (R.homogeneous_derivative ht (Ioo_subset_Icc_self hm) x).hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hm) Ioo_subset_Icc_self)
    have dz : HasDerivAt z (-⟪s.basis i,R.homogeneous t x⟫) t := by
      simpa [z] using (hasDerivAt_const t (s.basis i)).inner ℝ hu
    have hg := (((hasDerivAt_id' t).mul_const r).exp.mul dz)
    convert hg.hasDerivWithinAt (s := Ioi t) using 1
    rw [hz t hm.1.le]
    field_simp
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (f' := fun _ => (0:ℝ)) ht hc hd' intervalIntegrable_const
  change (∫ _ in (0:ℝ)..T, (0:ℝ)) = Real.exp (T*r)*z T - Real.exp (0*r)*z 0 at e
  rw [hz T ht,hz 0 le_rfl,R.homogeneous_zero] at e
  simp only [intervalIntegral.integral_zero,zero_mul,Real.exp_zero,one_mul] at e
  rw [s.heat_coeff ht,Real.exp_neg]
  change _ = (Real.exp (T*r))⁻¹ * _
  field_simp at e ⊢
  nlinarith

/-- Independence of the spectral representation for nonnegative time. -/
theorem stokes_heat_unique (hd : Regular D) (s b : Spectrum D) (ht : 0 ≤ T) :
    s.heat T = b.heat T := by
  obtain ⟨R,hR⟩ := stokes_shifts hd
  apply ContinuousLinearMap.ext
  intro x
  exact (stokes_heat_eq hd s R hR ht x).symm.trans (stokes_heat_eq hd b R hR ht x)

/-- The negative generator of the spectral orbit has exactly the variational Stokes graph. -/
theorem stokes_generator (hd : Regular D) (s : Spectrum D) (x f : State D) :
    Stokes x f ↔ HasDerivWithinAt (fun t => s.heat t x) (-f) (Icc (0:ℝ) 1) 0 := by
  obtain ⟨R,hR⟩ := stokes_shifts hd
  rw [stokes_iff hd,← hR,eq_comm,R.generator_iff]
  have e : EqOn (fun t => R.homogeneous t x) (fun t => s.heat t x) (Icc (0:ℝ) 1) :=
    fun _ h => stokes_heat_eq hd s R hR h.1 x
  exact ⟨fun h => h.congr e.symm (e.symm (left_mem_Icc.mpr zero_le_one)),
    fun h => h.congr e (e (left_mem_Icc.mpr zero_le_one))⟩

/-- The abstract mild trajectory agrees with the Stokes Duhamel formula on the time window. -/
theorem stokes_duhamel (hd : Regular D) (s : Spectrum D) (R : ShiftFamily (State D))
    (hR : R.G = inverse hd) (ht : 0 ≤ T) (x : State D) (f : ℝ → State D)
    {t : ℝ} (hm : t ∈ Icc 0 T) :
    R.mild ht x f t = s.heat t x + ∫ r in (0:ℝ)..t, s.heat (t-r) (f r) := by
  rw [ShiftFamily.mild,stokes_heat_eq hd s R hR hm.1,ShiftFamily.response]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hm.1] at hr
  have h : t-r ∈ Icc 0 T := ⟨sub_nonneg.mpr hr.2, (sub_le_self t hr.1).trans hm.2⟩
  exact (R.orbitExtension_eq ht (f r) h).trans (stokes_heat_eq hd s R hR h.1 _)

/-- Full-state null control for the Stokes heat equation with a pointwise cost estimate. -/
theorem stokes_distributed_null (hd : Regular D) (s : Spectrum D) (ht : 0 < T) (x : State D) :
    ∃ f : ℝ → State D, IntervalIntegrable f volume 0 T ∧
      (∀ t ∈ Icc 0 T, ‖f t‖ ≤ T⁻¹ * ‖x‖) ∧
      s.heat T x + (∫ r in (0:ℝ)..T, s.heat (T-r) (f r)) = 0 := by
  obtain ⟨R,hR⟩ := stokes_shifts hd
  obtain ⟨f,hf,hb,hz⟩ := R.distributed_null ht x
  exact ⟨f,hf,hb,(stokes_duhamel hd s R hR ht.le x f (right_mem_Icc.mpr ht.le)).symm.trans hz⟩

end PDEControl.Duality
