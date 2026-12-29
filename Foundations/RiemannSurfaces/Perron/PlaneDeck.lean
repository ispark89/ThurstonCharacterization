/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.Cylinder
public import Foundations.RiemannSurfaces.Cylinders.RegularLocus
public import TeichmullerSpace.Automorphism
@[expose] public section
open Thurston Surface Set Filter Topology Function
open scoped Manifold ContDiff Thurston.Sphere OnePoint
noncomputable section
namespace Quasiconformal.Rings
variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z]
  [IsManifold 𝓘(ℂ) ω Z]

omit [T2Space Z] in
/-- Local holomorphic inverses of a covering on any open plane domain. -/
theorem open_cover_inverse {Ω : Set ℂ} (op : IsOpen Ω) {T : ℂ → Z}
    (cover : IsCoveringMap (Ω.domRestrict T))
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) T Ω) (z : ℂ) (hz : z ∈ Ω) :
    ∃ b : Z → ℂ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b (T z) ∧ ∀ᶠ w in 𝓝 z, b (T w) = w := by
  let a := chartAt ℂ (T z)
  have ax : T z ∈ a.source := mem_chart_source _ _
  have an := Surface.Collar.analytic_at_chart op hol hz (T z) ax
  obtain ⟨V,vo,vz,inj⟩ := cover.isLocalHomeomorph.isLocallyInjective ⟨z,hz⟩
  have openV := op.isOpenMap_subtypeVal _ vo
  have near := (hol.mdifferentiableAt (op.mem_nhds hz)).continuousAt.eventually
    (a.open_source.mem_nhds ax)
  have nz : deriv (a ∘ T) z ≠ 0 := by
    apply Surface.SphereQuadratic.derivative_of_injective an (inter_mem
      (openV.mem_nhds (mem_image_of_mem _ vz)) near)
    rintro _ ⟨⟨v,hv,rfl⟩,ha⟩ _ ⟨⟨w,hw,rfl⟩,hb⟩ e
    exact congrArg Subtype.val (inj hv hw (a.injOn ha hb e))
  let d := an.hasStrictDerivAt
  let b := HasStrictDerivAt.localInverse _ _ _ d nz
  refine ⟨b ∘ a,?_,d.eventually_left_inverse nz⟩
  have da := mdifferentiable_chart (I := 𝓘(ℂ)) (T z)
  have db : DifferentiableAt ℂ b (a (T z)) := (d.to_localInverse nz).hasDerivAt.differentiableAt
  exact (mdifferentiableAt_iff_differentiableAt.mpr db).comp _ (da.mdifferentiableAt ax)

omit [T2Space Z] in
/-- A continuous local lift through a holomorphic covering of an open plane domain is
holomorphic if its projection is. This uses the local inverse. -/
theorem open_cover_holomorphic_lift {Ω : Set ℂ} (opΩ : IsOpen Ω) {T : ℂ → Z}
    (cov : IsCoveringMap (Ω.domRestrict T))
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) T Ω)
    {D : Set ℂ} (op : IsOpen D) {f : ℂ → ℂ}
    (cf : ContinuousOn f D) (mf : MapsTo f D Ω)
    (comp : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (T ∘ f) D) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D := by
  intro z hz
  have nh := op.mem_nhds hz
  obtain ⟨b,db,inv⟩ := open_cover_inverse opΩ cov hol _ (mf hz)
  apply MDifferentiableAt.mdifferentiableWithinAt
  apply (db.comp z (comp.mdifferentiableAt nh)).congr_of_eventuallyEq
  filter_upwards [(cf.continuousAt nh).eventually inv] with w hw
  exact hw.symm

/-- A holomorphic plane homeomorphism is affine. The proof extends it to
the one-point compactification, using the existing removable-singularity
and sphere automorphism theorems. -/
theorem plane_homeomorph_affine (k : ℂ ≃ₜ ℂ) (dk : Differentiable ℂ k) :
    ∃ a b : ℂ, ∀ z, k z = a*z+b := by
  open Thurston.Sphere in
  let K := k.onePointCongr
  open Thurston.Sphere in
  have fin (z : ℂ) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) K (z : Y) := by
    apply (inCharts (p := (z:Y)) (q := (k z:Y)) (mem_chart_source _ _) (mem_chart_source _ _)).mpr
    refine ⟨K.continuous.continuousAt,?_⟩
    rw [chart_coe,chart_coe,south_coe]
    have e : south ∘ K ∘ south.symm = k := by
      funext w
      exact south_coe _
    rw [e]
    exact dk _
  open Thurston.Sphere in
  have hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) K := by
    intro z
    induction z using OnePoint.rec with
    | coe w => exact fin w
    | infty =>
      apply RiemannSurface.Cylinders.removable_at K.continuous.continuousAt
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hy
      exact fin w
  obtain ⟨a,b,_,eq⟩ := Thurston.Sphere.affine_at_infty (h := K) hol rfl
  exact ⟨a,b,fun z => OnePoint.coe_injective (eq z)⟩

omit [T2Space Z] in
/-- For a holomorphic plane covering, displacement between points in a
fiber is a deck translation. No lattice basis needs to be constructed.
This isolates the deck calculation used in the earlier torus rigidity proof. -/
theorem plane_cover_translation {T : ℂ → Z} (cov : IsCoveringMap T)
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T) {u v : ℂ} (e : T u = T v) :
    ∀ z, T (z+(v-u)) = T z := by
  let P : C(ℂ,Z) := ⟨T,cov.continuous⟩
  obtain ⟨f,⟨fv,fp⟩,_⟩ := cov.existsUnique_continuousMap_lifts P u v e.symm
  obtain ⟨g,⟨gu,gp⟩,_⟩ := cov.existsUnique_continuousMap_lifts P v u e
  change T ∘ (f : ℂ → ℂ) = T at fp
  change T ∘ (g : ℂ → ℂ) = T at gp
  have gf : g ∘ f = id := cov.eq_of_comp_eq (g.continuous.comp f.continuous)
    continuous_id (by rw [← comp_assoc,gp,fp,comp_id]) u (by simp [fv,gu])
  have fg : f ∘ g = id := cov.eq_of_comp_eq (f.continuous.comp g.continuous)
    continuous_id (by rw [← comp_assoc,fp,gp,comp_id]) v (by simp [fv,gu])
  let k : ℂ ≃ₜ ℂ := ⟨⟨f,g,congrFun gf,congrFun fg⟩,f.continuous,g.continuous⟩
  have pk (z : ℂ) : T (k z) = T z := congrFun fp z
  have ku : k u = v := fv
  have pc : IsCoveringMap ((univ : Set ℂ).domRestrict T) :=
    cov.comp_homeomorph (Homeomorph.Set.univ ℂ)
  have hk : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) k univ :=
    open_cover_holomorphic_lift isOpen_univ pc hol.mdifferentiableOn isOpen_univ
      k.continuous.continuousOn (fun _ _ => mem_univ _)
      (show MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (T ∘ k) univ from
        hol.mdifferentiableOn.congr (fun z _ => pk z))
  obtain ⟨a,b,eq⟩ := plane_homeomorph_affine k
    (differentiableOn_univ.mp (mdifferentiableOn_iff_differentiableOn.mp hk))
  have one : a = 1 := by
    by_contra ne
    have n := sub_ne_zero.mpr ne
    have fix : k (-b/(a-1)) = -b/(a-1) := by rw [eq]; field_simp; ring
    have iden : (k : ℂ → ℂ) = id := cov.eq_of_comp_eq k.continuous continuous_id (funext pk) _ fix
    have eq0 := congrFun iden 0
    have eq1 := congrFun iden 1
    rw [eq] at eq0 eq1
    apply ne
    change a * 0 + b = 0 at eq0
    change a * 1 + b = 1 at eq1
    linear_combination eq1 - eq0
  rw [eq,one,one_mul] at ku
  intro z
  rw [← ku,add_sub_cancel_left,← one_mul z,← one,← eq,pk,one,one_mul]

end Quasiconformal.Rings
