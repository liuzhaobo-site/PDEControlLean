/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.NS.GraphClosed
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

/-! On an open domain, the spatial derivative is determined by the
velocity. This is used when joining paths at a common value in L². -/
namespace NoSlip.NS
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
variable {d : ℕ} {D : Set (Space d)}
    {v u : Field D} {q r : Grad D}

theorem field_zero_of_tests (hD : IsOpen D) (v : Field D)
    (hv : ∀ φ, ScalarTest φ → tsupport φ ⊆ D → (∫ x in D, φ x • v x) = 0) : v = 0 := by
  have h := hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((field_locally_integrable v).locallyIntegrableOn D)
    (fun g hg hc hs => hv g ⟨hg,hc⟩ hs)
  apply Lp.ext
  filter_upwards [h, ae_restrict_mem hD.measurableSet, Lp.coeFn_zero (Space d) 2
    (volume.restrict D)] with x hx hm hz
  rw [hx hm, hz]
  rfl

theorem Sobolev.of_zero (hD : IsOpen D) (h : Sobolev (0 : Field D) q) : q = 0 := by
  funext i
  apply field_zero_of_tests hD
  intro φ hp hs
  have e := h φ hp hs i
  have ez : (∫ x in D, fderiv ℝ φ x (axis i) • (0 : Field D) x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero (Space d) 2 (volume.restrict D)] with x hx
    simp only [hx, Pi.zero_apply, smul_zero]
  exact neg_eq_zero.mp (e.symm.trans ez)

theorem Sobolev.unique (h : Sobolev v q) (hD : IsOpen D) (g : Sobolev v r) : q = r := by
  have hd : Sobolev (v - v) (q - r) := WeakJacobian.sub h g
  rw [sub_self] at hd
  exact sub_eq_zero.mp (hd.of_zero hD)

theorem Sobolev.congr_value (h : Sobolev v q) (hD : IsOpen D)
    (g : Sobolev u r) (he : v = u) : q = r := h.unique hD (he.symm ▸ g)

theorem Dirichlet.unique (h : Dirichlet v q) (hD : IsOpen D) (g : Dirichlet v r) : q = r :=
  h.sobolev.unique hD g.sobolev

theorem V.unique {w : State D} {a b : ℝ} (ha : V D w a) (hD : IsOpen D) (hb : V D w b) :
    a = b := by
  obtain ⟨q,hq,rfl⟩ := ha
  obtain ⟨r,hr,rfl⟩ := hb
  exact congrArg diss (hq.unique hD hr)

theorem StrongOn.gradient_match {u v : Path D} {a b c : ℝ} (hu : StrongOn u a b)
    (hv : StrongOn v b c) (hD : IsOpen D) (hab : a ≤ b) (hbc : b ≤ c)
    (he : u.v b = v.v b) : u.dx b = v.dx b :=
  (hu.firstGraph b ⟨hab,le_rfl⟩).congr_value hD (hv.firstGraph b ⟨le_rfl,hbc⟩) he

end
end NoSlip.NS
