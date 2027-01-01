module
public import PDEControl.Duality.Duhamel
public import PDEControl.Duality.Terminal

@[expose] public section
namespace PDEControl.Duality
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (R : ShiftFamily H)

/-- Testing against the adjoint inverse is equivalent to the strong graph relation. -/
theorem ShiftFamily.weak_iff (u v f : H) :
    (∀ φ, ⟪v,R.G.adjoint φ⟫ + ⟪u,φ⟫ = ⟪f,R.G.adjoint φ⟫) ↔ u = R.G (f-v) := by
  simp only [← terminal_duality, ← eq_sub_iff_add_eq', ← inner_sub_left, map_sub]
  constructor
  · intro h
    exact ext_inner_right ℝ h
  · rintro rfl φ
    rfl

/-- The Duhamel trajectory satisfies the tested evolution equation at each time. -/
theorem ShiftFamily.forcedOrbit_weak {T : ℝ} (hT : 0 ≤ T)
    (a : ℝ → ℝ) (ha : Differentiable ℝ a) (hd : Continuous (deriv a))
    (hz : ∀ s ≤ 0, a s = 0) (f : H) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (φ : H) :
    ⟪deriv (R.forcedOrbit hT a f) t,R.G.adjoint φ⟫ + ⟪R.forcedOrbit hT a f t,φ⟫ =
      ⟪a t • f,R.G.adjoint φ⟫ := by
  rw [(R.forcedOrbit_deriv hT a ha hd f t).deriv]
  exact (R.weak_iff _ _ _).mpr (R.forcedOrbit_graph hT a ha hd hz f ht) φ

omit [CompleteSpace H] in
/-- Uniqueness for continuous trajectories when only their images under G have derivatives. -/
theorem ShiftFamily.weak_unique {T : ℝ} {u v f : ℝ → H}
    (hu : ContinuousOn u (Set.Icc 0 T)) (hv : ContinuousOn v (Set.Icc 0 T))
    (hi : u 0 = v 0)
    (du : ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s => R.G (u s)) (R.G (f t) - u t) t)
    (dv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s => R.G (v s)) (R.G (f t) - v t) t) :
    Set.EqOn u v (Set.Icc 0 T) := by
  let w := fun s => R.G (u s - v s)
  have hw : ContinuousOn w (Set.Icc 0 T) := R.G.continuous.comp_continuousOn (hu.sub hv)
  have hd (t : ℝ) (ht : t ∈ Set.Ioo 0 T) : HasDerivAt w (-(u t - v t)) t := by
    have e : w = (fun s => R.G (u s)) - fun s => R.G (v s) := by funext s; simp [w]
    rw [e, neg_sub]
    simpa only [sub_sub_sub_cancel_left] using (du t ht).sub (dv t ht)
  have hm : AntitoneOn (fun t => ‖w t‖^2) (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) (hw.norm.pow 2)
    · rw [interior_Icc]
      exact fun t ht => (hd t ht).norm_sq.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      change deriv (fun s => ‖w s‖^2) t ≤ 0
      rw [(hd t ht).norm_sq.deriv,inner_neg_right]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr (R.pos _))
  intro t ht
  have h := hm (show (0:ℝ) ∈ Set.Icc 0 T from ⟨le_rfl,ht.1.trans ht.2⟩) ht ht.1
  have hzero : w 0 = 0 := by simp [w,hi]
  change ‖w t‖^2 ≤ ‖w 0‖^2 at h
  rw [hzero,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
  have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
  exact sub_eq_zero.mp (R.inj (hz.trans (map_zero R.G).symm))

end PDEControl.Duality
