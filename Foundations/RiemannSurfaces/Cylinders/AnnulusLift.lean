/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Distortion
public import Foundations.RiemannSurfaces.ComplexInverse
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Complex.CoveringMap

@[expose] public section
open Surface Surface.FiniteType
/-! # Changing the marking of an annulus

A homeomorphism between round or conformally parametrized annuli lifts
to a homeomorphism of the strips. The induced automorphism of the deck
group is multiplication by ±1. Choose a sign on the source so that the
lift commutes with unit translations. No analytic input is used about
the homeomorphism itself. -/
open Thurston Set Function Complex Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Cylinders

/-- A change of units replaces the original circumference by one,
preserving the region and the full deck relation. -/
theorem unit_param {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] (A : Cylinder (∅ : Set X)) :
    ∃ u : ℂ → X, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (strip A.modulus) ∧
      u '' strip A.modulus = A.region ∧
      ∀ z ∈ strip A.modulus, ∀ w ∈ strip A.modulus,
        u z = u w ↔ ∃ n : ℤ, z = w + n := by
  let d : ℂ → ℂ := fun z => z * (A.c : ℂ)
  have cp := A.cpos
  have ne : (A.c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr cp.ne'
  have mem (z : ℂ) : d z ∈ strip A.h ↔ z ∈ strip A.modulus := by
    simp only [d, strip, mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, abs_mul, abs_of_pos cp, Cylinder.modulus]
    rw [← lt_div_iff₀ cp, div_right_comm]
  refine ⟨A.g ∘ d, A.hol.comp ?_ (fun z hz => (mem z).mpr hz),?_,?_⟩
  · exact (show Differentiable ℂ d by unfold d; fun_prop).mdifferentiable.mdifferentiableOn
  · have e : d '' strip A.modulus = strip A.h := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨z,hz,rfl⟩
        exact (mem z).mpr hz
      intro z hz
      have eq : d (z / A.c) = z := div_mul_cancel₀ _ ne
      exact ⟨z / A.c,(mem _).mp (eq.symm ▸ hz),eq⟩
    rw [image_comp,e]
    rfl
  · intro z hz w hw
    rw [comp_apply,comp_apply,A.embedded _ ((mem _).mpr hz) _ ((mem _).mpr hw)]
    exact exists_congr fun n => by
      dsimp [d]
      rw [← add_mul,mul_left_inj' ne]


namespace AnnulusLift

variable {H L : ℝ}

theorem op (H : ℝ) : IsOpen (strip H) := isOpen_lt continuous_im.abs continuous_const

theorem convex (H : ℝ) : Convex ℝ (strip H) := by
  have e : strip H = imLm ⁻¹' Ioo (-(H/2)) (H/2) := by
    ext z
    exact abs_lt (a := z.im) (b := H/2)
  rw [e]
  exact (convex_Ioo _ _).linear_preimage imLm

theorem origin (h : 0 < H) : 0 ∈ strip H := by simpa [strip] using half_pos h

def tau := 2 * (Real.pi : ℂ) * I

theorem tau_nz : tau ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero

theorem exp_iff (z w : ℂ) : exp (z*tau) = exp (w*tau) ↔ ∃ n : ℤ, z = w + n := by
  rw [exp_eq_exp_iff_exists_int]
  exact exists_congr fun n => by
    change z*tau = w*tau + n*tau ↔ z = w+n
    rw [← add_mul,mul_left_inj' tau_nz]


structure Chart (H : ℝ) where
  pos : 0 < H
  f : ℂ → ℂ
  hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (strip H)
  deck : ∀ z ∈ strip H, ∀ w ∈ strip H, f z = f w ↔ ∃ n : ℤ, z = w + n

private theorem Chart.patch (v : Chart L) {y : ℂ} (hy : y ∈ strip L) :
    ∃ D, IsOpen D ∧ y ∈ D ∧ D ⊆ strip L ∧ InjOn v.f D := by
  let D := strip L ∩ {z : ℂ | |z.re-y.re| < 1/2}
  refine ⟨D,(op _).inter (isOpen_lt (continuous_re.sub continuous_const).abs
    continuous_const),⟨hy,by simp⟩,inter_subset_left,?_⟩
  intro z hz w hw e
  obtain ⟨n,h⟩ := (v.deck z hz.1 w hw.1).mp e
  have he := congrArg Complex.re h
  simp only [add_re,intCast_re] at he
  obtain ⟨a,b⟩ := abs_lt.mp (show |z.re - y.re| < 1/2 from hz.2)
  obtain ⟨c,d⟩ := abs_lt.mp (show |w.re - y.re| < 1/2 from hw.2)
  have lo : (-1:ℝ) < n := by linarith
  have hi : (n:ℝ) < 1 := by linarith
  norm_cast at lo hi
  have hn : n = 0 := by omega
  simpa [hn] using h


private theorem regular (v : Chart L) {y : ℂ} (hy : y ∈ strip L) :
    HasStrictDerivAt v.f (deriv v.f y) y ∧ deriv v.f y ≠ 0 := by
  obtain ⟨D,o,yd,_,inj⟩ := v.patch hy
  have a : AnalyticAt ℂ v.f y := by
    apply analyticAt_of_eventually_diff
    filter_upwards [(op L).eventually_mem hy] with z hz
    exact mdifferentiableAt_iff_differentiableAt.mp (v.hol.mdifferentiableAt ((op L).mem_nhds hz))
  exact ⟨a.hasStrictDerivAt,SphereQuadratic.derivative_of_injective a (o.mem_nhds yd) inj⟩

private theorem lift (u : Chart H) (v : Chart L) (e : ℂ ≃ₜ ℂ)
    (eq : (e ∘ u.f) '' strip H = v.f '' strip L) :
    ∃ g : ℂ → ℂ, ContinuousOn g (strip H) ∧ MapsTo g (strip H) (strip L) ∧
      ∀ z ∈ strip H, v.f (g z) = e (u.f z) := by
  classical
  let r (z : ℂ) := Function.invFunOn v.f (strip L) (e (u.f z))
  have pick (z : ℂ) (hz : z ∈ strip H) : r z ∈ strip L ∧ v.f (r z) = e (u.f z) :=
    Function.invFunOn_pos (show e (u.f z) ∈ v.f '' strip L by
      rw [← eq];exact mem_image_of_mem (e ∘ u.f) hz)
  let h (z : ℂ) := exp (r z*tau)
  have cont : ContinuousOn h (strip H) := by
    intro x hx
    obtain ⟨d,nz⟩ := regular v (pick x hx).1
    let q := d.localInverse v.f _ _ nz
    have dx : ContinuousAt q (v.f (r x)) :=
      (d.to_localInverse nz).hasDerivAt.continuousAt
    have cx : Tendsto (e ∘ u.f) (𝓝 x) (𝓝 (v.f (r x))) := by
      rw [(pick x hx).2]
      exact (e.continuous.continuousAt.comp
        (u.hol.continuousOn.continuousAt ((op H).mem_nhds hx))).tendsto
    have ct : ContinuousAt (q ∘ e ∘ u.f) x := by
      unfold ContinuousAt
      simp only [comp_apply,← (pick x hx).2]
      exact dx.tendsto.comp cx
    have qx : q (v.f (r x)) = r x := (d.eventually_left_inverse nz).self_of_nhds
    have near : ∀ᶠ t in 𝓝 x, q (e (u.f t)) ∈ strip L := by
      exact cx.eventually (dx.eventually ((op L).eventually_mem (qx.symm ▸ (pick x hx).1)))
    apply ContinuousAt.continuousWithinAt
    apply (continuous_exp.continuousAt.comp (ct.mul
      (continuousAt_const (y := tau)))).congr_of_eventuallyEq
    filter_upwards [near,cx.eventually (d.eventually_right_inverse nz),(op H).eventually_mem hx]
      with t ht et mt
    exact (exp_iff _ _).mpr ((v.deck _ (pick t mt).1 _ ht).mp
      ((pick t mt).2.trans et.symm))
  let : ContractibleSpace (strip H) := (convex H).contractibleSpace ⟨0,origin u.pos⟩
  let := (op H).locallyPathConnectedSpace
  let p : ContinuousMap (strip H) {z : ℂ // z ≠ 0} :=
    ⟨fun z => ⟨h z,exp_ne_zero _⟩,cont.domRestrict.subtype_mk _⟩
  let z₀ : strip H := ⟨0,origin u.pos⟩
  obtain ⟨F,⟨_,lft⟩,_⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts p z₀
    (r 0*tau) (Subtype.ext rfl)
  let g (z : ℂ) : ℂ := if hz : z ∈ strip H then F ⟨z,hz⟩ / tau else 0
  have eg (z) (hz : z ∈ strip H) : g z = F ⟨z,hz⟩ / tau := dite_eq_left hz
  have cg : ContinuousOn g (strip H) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (F.continuous.div_const tau).congr (fun z => (eg z z.property).symm)
  have ok (z) (hz : z ∈ strip H) : g z ∈ strip L ∧ v.f (g z) = e (u.f z) := by
    have eh : exp (g z*tau) = exp (r z*tau) := by
      rw [eg z hz,div_mul_cancel₀ _ tau_nz]
      exact congrArg Subtype.val (congrFun lft ⟨z,hz⟩)
    obtain ⟨n,hn⟩ := (exp_iff _ _).mp eh
    have hz' : g z ∈ strip L := by simpa [strip,hn] using (pick z hz).1
    exact ⟨hz',((v.deck _ hz' _ (pick z hz).1).mpr ⟨n,hn⟩).trans (pick z hz).2⟩

  exact ⟨g,cg,fun z hz => (ok z hz).1,fun z hz => (ok z hz).2⟩

private theorem constant_shift {f g : ℂ → ℂ}
    (cf : ContinuousOn f (strip H)) (cg : ContinuousOn g (strip H))
    (eq : ∀ z ∈ strip H, ∃ n : ℤ, f z = g z + n) (hp : 0 < H) :
    ∃ n : ℤ, ∀ z ∈ strip H, f z = g z + n := by
  obtain ⟨n,hn⟩ := eq 0 (origin hp)
  let : ContractibleSpace (strip H) := (convex H).contractibleSpace ⟨0,origin hp⟩
  have h : (fun z : strip H => f z * tau) = fun z : strip H => (g z + n)*tau := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq
      (cf.domRestrict.mul continuous_const) ((cg.domRestrict.add continuous_const).mul continuous_const)
      _ (⟨0,origin hp⟩ : strip H)
    · exact congrArg (· * tau) hn
    funext z
    apply Subtype.ext
    exact ((exp_iff _ _).mpr (eq z z.2)).trans ((exp_iff _ _).mpr ⟨n,rfl⟩).symm
  exact ⟨n,fun z hz => mul_right_cancel₀ tau_nz (congrFun h ⟨z,hz⟩)⟩


private theorem step_of_lift (u : Chart H) (v : Chart L) (e : ℂ ≃ₜ ℂ)
    {g : ℂ → ℂ} (cg : ContinuousOn g (strip H)) (mg : MapsTo g (strip H) (strip L))
    (eg : ∀ z ∈ strip H, v.f (g z) = e (u.f z)) :
    ∃ n : ℤ, ∀ z ∈ strip H, g (z+1) = g z + n := by
  have step : MapsTo (fun z => z+1) (strip H) (strip H) := fun z hz => by simpa [strip] using hz
  refine constant_shift (cg.comp (continuous_id.add continuous_const).continuousOn step) cg ?_ u.pos
  intro z hz
  apply (v.deck _ (mg (step hz)) _ (mg hz)).mp
  exact (eg _ (step hz)).trans ((congrArg e ((u.deck _ (step hz) _ hz).mpr ⟨1,by simp⟩)).trans
    (eg _ hz).symm)

private theorem all_steps {n : ℤ} {g : ℂ → ℂ}
    (step : ∀ z ∈ strip H, g (z + 1) = g z + n) (z : ℂ) (hz : z ∈ strip H) (m : ℤ) :
    g (z + m) = g z + (m:ℂ)*n := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [Int.cast_add,Int.cast_one,← add_assoc,step _ (by simpa [strip] using hz),ih]
    ring
  | pred i ih =>
    rw [Int.cast_sub,Int.cast_one,← add_sub_assoc]
    have eq := step (z + (↑(-↑i : ℤ) : ℂ) - 1) (by simpa [strip] using hz)
    rw [sub_add_cancel,ih] at eq
    rw [eq_sub_of_add_eq eq.symm]
    ring

/-- A plane homeomorphism changes the marking of two annuli by a sign.
The sign can be absorbed in the parametrization of the first annulus. -/
theorem change (u : Chart H) (v : Chart L) (e : ℂ ≃ₜ ℂ)
    (eq : u.f '' strip H = e '' (v.f '' strip L)) :
    ∃ g : ℂ → ℂ, ContinuousOn g (strip H) ∧ BijOn g (strip H) (strip L) ∧
      (∀ z ∈ strip H, g (z+1) = g z + 1) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e ∘ v.f ∘ g) (strip H) := by
  have rev : (e.symm ∘ u.f) '' strip H = v.f '' strip L := by
    rw [image_comp,eq]
    rw [image_image]
    simp only [Homeomorph.symm_apply_apply,image_id']
  obtain ⟨g,cg,mg,eg⟩ := lift u v e.symm rev
  obtain ⟨r,cr,mr,er⟩ := lift v u e (by rw [image_comp,eq])
  have gg (z) (hz : z ∈ strip H) : e (v.f (g z)) = u.f z := by
    rw [eg z hz,e.apply_symm_apply]
  have d := u.hol.congr (f₁ := e ∘ v.f ∘ g) gg
  obtain ⟨k,hk⟩ := constant_shift (cr.comp cg mg) continuousOn_id
    (fun z hz => (u.deck _ (mr (mg hz)) z hz).mp ((er _ (mg hz)).trans (gg z hz))) u.pos
  obtain ⟨j,hj⟩ := constant_shift (cg.comp cr mr) continuousOn_id (fun z hz => by
    apply (v.deck _ (mg (mr hz)) z hz).mp
    apply e.injective
    exact (gg _ (mr hz)).trans (er z hz)) v.pos
  simp only [comp_apply,id_eq] at hk hj
  have bij : BijOn g (strip H) (strip L) := by
    refine ⟨mg,?_,?_⟩
    · intro x hx y hy e
      exact add_right_cancel (((hk x hx).symm.trans (congrArg r e)).trans (hk y hy))
    · intro z hz
      have hz' : z - (j:ℂ) ∈ strip L := by simpa [strip] using hz
      exact ⟨_,mr hz',(hj _ hz').trans (sub_add_cancel _ _)⟩
  obtain ⟨n,hn⟩ := step_of_lift u v e.symm cg mg eg
  obtain ⟨m,hm⟩ := step_of_lift v u e cr mr er
  have hnm : n*m = 1 := by
    have a := hk (0+1) (by simpa [strip] using origin u.pos)
    rw [hn _ (origin u.pos),all_steps hm _ (mg (origin u.pos)),hk _ (origin u.pos)] at a
    have b : (n:ℂ)*m = 1 := by linear_combination a
    exact_mod_cast b
  rcases Int.isUnit_iff.mp (show IsUnit n from ⟨⟨n,m,hnm,(mul_comm m n).trans hnm⟩,rfl⟩)
    with rfl|rfl
  · exact ⟨g,cg,bij,by simpa using hn,d⟩
  · have neg : BijOn (fun z : ℂ => -z) (strip H) (strip H) := by
      refine ⟨fun z hz => by simpa [strip] using hz,neg_injective.injOn,?_⟩
      exact fun z hz => ⟨-z,by simpa [strip] using hz,neg_neg _⟩
    have dn : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ => -z) :=
      (differentiable_id.neg : Differentiable ℂ (fun z : ℂ => -z)).mdifferentiable
    refine ⟨g ∘ (fun z => -z),cg.comp dn.continuous.continuousOn neg.mapsTo,bij.comp neg,?_,
      d.comp dn.mdifferentiableOn neg.mapsTo⟩
    intro z hz
    have ht := hn (-(z+1)) (by simpa [strip] using hz)
    rw [show -(z+1)+1 = -z by ring, Int.cast_neg,Int.cast_one] at ht
    simp only [comp_apply,ht]
    ring

end AnnulusLift
end RiemannSurface.Cylinders
end
