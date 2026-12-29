/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Cylinders.RegularLocus
public import Foundations.SurfaceTopology.Bigon.SurfaceBigonLift
public import Mathlib.Analysis.Complex.Liouville
public import Foundations.HyperbolicSurfaces.CoveringLines
public import Foundations.RiemannSurfaces.GenusZero
public import TeichmullerSpace.Rigidity
public import TeichmullerSpace.Forget

@[expose] public section
/-! # Rigidity in the conformal equality case

Forget the punctures before lifting a homotopy. Compactness of the
closed surface gives a uniform displacement bound on the cover.
-/
open Surface Surface.FiniteType Thurston Thurston.Sphere Set Filter Topology Function
open Surface.Collar Surface.Collar.Polar Complex
open scoped Manifold ContDiff Thurston.Sphere ComplexConjugate
noncomputable section
namespace Teichmuller.Hubbard

section
variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] [CompactSpace X]

/-- A lifted self-homotopy starting at the identity commutes with the
deck transformations. Its final displacement is bounded for any
continuous function of two points invariant under the deck action. -/
theorem bounded_lift {p : E → X} (cov : IsCoveringMap p) (onto : Surjective p)
    (d : E → E → ℝ) (cont : Continuous (fun z : E × E => d z.1 z.2))
    (trans : ∀ x y, p x = p y → ∃ k : E → E, Continuous k ∧ k x = y ∧
      (∀ z, p (k z) = p z) ∧ ∀ a b, d (k a) (k b) = d a b)
    (h : X ≃ₜ X) (H : C(unitInterval × X,X)) (start : ∀ x, H (0,x) = x)
    (stop : ∀ x, H (1,x) = h x) :
    ∃ F : E → E, Continuous F ∧ (∀ z, p (F z) = h (p z)) ∧
      ∃ M : ℝ, ∀ z, d z (F z) ≤ M := by
  let A : C(unitInterval × E,X) :=
    ⟨fun z => H (z.1,p z.2),H.continuous.comp (continuous_fst.prodMk (cov.continuous.comp continuous_snd))⟩
  have init (x : E) : A (0,x) = p (ContinuousMap.id E x) := start _
  let L := cov.liftHomotopy A (ContinuousMap.id E) init
  have zero (x : E) : L (0,x) = x := cov.liftHomotopy_zero A (ContinuousMap.id E) init x
  have eq (t x) : p (L (t,x)) = H (t,p x) := congrFun (cov.liftHomotopy_lifts A _ init) (t,x)
  let F (x : E) := L (1,x)
  have cf : Continuous F := L.continuous.comp (continuous_const.prodMk continuous_id')
  have same (x y : E) (e : p x = p y) : d x (F x) = d y (F y) := by
    obtain ⟨k,ck,kx,pk,dk⟩ := trans x y e
    have hit : (fun t => k (L (t,x))) = fun t => L (t,y) :=
      cov.eq_of_comp_eq (ck.comp (L.continuous.comp (continuous_id'.prodMk continuous_const)))
        (L.continuous.comp (continuous_id'.prodMk continuous_const))
        (funext fun t => (pk _).trans ((eq t x).trans (by rw [e]; exact (eq t y).symm))) 0 (by rw [zero,zero,kx])
    exact (dk x (F x)).symm.trans (congrArg₂ d kx (congrFun hit 1))
  let f (x : X) := d (surjInv onto x) (F (surjInv onto x))
  have pull (x) : f (p x) = d x (F x) := same _ _ (surjInv_eq onto _)
  have c : Continuous f := (cov.isOpenMap.isQuotientMap cov.continuous onto).continuous_iff.mpr
    ((cont.comp (continuous_id'.prodMk cf)).congr (fun x => (pull x).symm))
  obtain ⟨M,hm⟩ := (isCompact_range c).bddAbove
  exact ⟨F,cf,fun z => (eq 1 z).trans (stop _), M, fun z => (pull z) ▸ hm (mem_range_self (p z))⟩

end

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.analytic
  UniformizedSurface.topology UniformizedSurface.charted

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S] {P : Set S}

theorem sphere_rigidity (fin : P.Finite) (N : MarkedRiemannSurface S P)
    (sphere : Nonempty (S ≃ₜ Y) ∨ HasTopologicalGenus S 0) (hp : 3 ≤ P.ncard)
    (h : N.X ≃ₜ N.X) (dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (fix : ∀ x ∈ P, h (N.f x) = N.f x) : ∀ x, h x = x := by
  obtain ⟨e,de,di⟩ := (Surface.External.spherical_uniformization finite_empty (N.remark ∅))
    ⟨rfl,sphere⟩
  change N.X ≃ₜ Y at e
  let k := (e.symm.trans h).trans e
  have dk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k := de.comp (dh.comp di)
  let := fin.fintype
  let j := (Fin.castLEEmb hp).trans (Finite.equivFinOfCardEq (Nat.card_coe_set_eq P)).symm.toEmbedding
  let a (i : Fin 3) := e (N.f (j i))
  have inj : Injective a := e.injective.comp (N.f.injective.comp (Subtype.val_injective.comp j.injective))
  have fa (i) : k (a i) = a i := by
    change e (h (e.symm (e (N.f (j i))))) = e (N.f (j i))
    rw [e.symm_apply_apply,fix _ (j i).property]
  intro x
  have ex := fixes_three dk (inj.ne (by decide : (0:Fin 3) ≠ 1)) (inj.ne (by decide : (0:Fin 3) ≠ 2))
    (inj.ne (by decide : (1:Fin 3) ≠ 2)) (fa _) (fa _) (fa _) (e x)
  apply e.injective
  change e (h (e.symm (e x))) = e x at ex
  rwa [e.symm_apply_apply] at ex

private theorem displacement_estimate {z w : ℂ} (hz : z ∈ halfPlane) (hw : w ∈ halfPlane)
    {M : ℝ} (h : planeDist z w ≤ M) :
    ‖w-z‖ ≤ (1 + 8*(Real.sinh M)^2)*z.im := by
  change 0 < z.im at hz
  change 0 < w.im at hw
  unfold planeDist at h
  rw [← Real.arsinh_sinh M, Real.arsinh_le_arsinh,div_le_iff₀ (by positivity),norm_sub_rev] at h
  have le : ‖w-z‖^2 ≤ (Real.sinh M * (2 * Real.sqrt (z.im*w.im)))^2 :=
    pow_le_pow_left₀ (norm_nonneg _) h _
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at le
  by_cases small : ‖w-z‖ ≤ z.im
  · exact small.trans (le_mul_of_one_le_left hz.le (by nlinarith [sq_nonneg (Real.sinh M)]))
  have less := lt_of_not_ge small
  have wi := im_le_norm (w-z)
  rw [sub_im] at wi
  apply le_of_mul_le_mul_right _ (hz.trans less)
  have p := mul_le_mul_of_nonneg_left (show w.im ≤ 2*‖w-z‖ by linarith)
    (show 0 ≤ (Real.sinh M)^2*z.im by positivity)
  nlinarith [mul_pos hz (hz.trans less)]

private theorem rigid_change {a b r : ℂ} (ha : a ∈ halfPlane) (hb : b ∈ halfPlane)
    (hr : normSq r = 1) {M : ℝ} (bound : ∀ z ∈ halfPlane, planeDist z (changeBase a b r z) ≤ M) :
    ∀ z ∈ halfPlane, changeBase a b r z = z := by
  let F := changeBase a b r
  let G := fun z w : ℂ => w * ((z-conj a) - r*(z-a)) - (b*(z-conj a) - r*(z-a)*conj b)
  have iden (z : ℂ) (hz : z ∈ halfPlane) : G z (F z) = 0 := by
    have dn := away_conj ha hz
    have dn' := disk_denom (rotate_disk ha hr hz)
    have e : F z * (1-r*cay a z) = b-r*cay a z*conj b :=
      div_mul_cancel₀ _ dn'
    unfold cay at e
    field_simp at e
    unfold G
    linear_combination e
  have bd (x : ℝ) : G x x = 0 := by
    let f := fun t : ℝ => (x:ℂ)+t*I
    have tf : Tendsto f (𝓝[>] 0) (𝓝 (x:ℂ)) := by
      have cf : Continuous f := continuous_const.add (continuous_ofReal.mul continuous_const)
      simpa [f] using! ((cf.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    have up : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ halfPlane := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [f,halfPlane] using (show 0 < t from ht)
    have zero : Tendsto (fun t => F (f t)-f t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (up.mono (fun t ht =>
        displacement_estimate ht (changeBase_on ha hb hr ht) (bound _ ht)))
      simpa using! ((continuous_im.continuousAt.tendsto.comp tf).const_mul (1+8*(Real.sinh M)^2))
    have tf' : Tendsto (fun t => F (f t)) (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)) := by
      simpa using! zero.add tf
    have cg : Continuous (fun p : ℂ × ℂ => G p.1 p.2) := by unfold G; fun_prop
    exact tendsto_nhds_unique_of_eventuallyEq (cg.continuousAt.tendsto.comp (tf.prodMk_nhds tf'))
      tendsto_const_nhds (up.mono (fun _ ht => iden _ ht))
  have e0 := bd 0
  have e1 := bd 1
  have em := bd (-1)
  simp only [G,ofReal_zero,ofReal_one,ofReal_neg] at e0 e1 em
  have one : r = 1 := by linear_combination e0 - e1/2 - em/2
  subst r
  intro z hz
  have ex := iden z hz
  have dn : a - conj a ≠ 0 := away_conj ha ha
  apply mul_right_cancel₀ dn
  dsimp [G] at ex
  linear_combination ex + (z-1)*e0 - z*e1

private theorem homeo_cov {X : Type} [TopologicalSpace X] [T2Space X] (h : X ≃ₜ X) :
    IsCoveringMap h := by
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  exact h.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun x _ => (finite_singleton x).preimage h.injective.injOn)
    h.isLocalHomeomorph.isLocalHomeomorphOn

/-- A conformal automorphism of a compact hyperbolic surface
homotopic to the identity is the identity. -/
theorem hyperbolic_rigidity {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (C : Cover X)
    (h : X ≃ₜ X) (dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (H : C(unitInterval × X,X)) (start : ∀ x, H (0,x) = x)
    (stop : ∀ x, H (1,x) = h x) : ∀ x, h x = x := by
  let p (z : ↥halfPlane) := C.proj z
  have cov : IsCoveringMap p := C.covering
  have onto : Surjective p := by
    intro x
    obtain ⟨z,hz,hx⟩ := C.onto x
    exact ⟨⟨z,hz⟩,hx⟩
  let d (z w : ↥halfPlane) := planeDist z w
  have cd : Continuous (fun z : ↥halfPlane × ↥halfPlane => d z.1 z.2) := by
    apply Real.continuous_arsinh.comp
    have c := continuous_subtypeVal (p := (· ∈ halfPlane))
    apply ((c.comp continuous_fst).sub (c.comp continuous_snd)).norm.div
      (continuous_const.mul (((continuous_im.comp c).comp continuous_fst).mul
        ((continuous_im.comp c).comp continuous_snd)).sqrt)
    intro z
    have a : 0 < z.1.val.im := z.1.property
    have b : 0 < z.2.val.im := z.2.property
    dsimp
    positivity
  have trans (x y : ↥halfPlane) (e : p x = p y) : ∃ k : ↥halfPlane → ↥halfPlane,
      Continuous k ∧ k x = y ∧ (∀ z, p (k z) = p z) ∧ ∀ a b, d (k a) (k b) = d a b := by
    obtain ⟨r,hr,eq⟩ := LiftLines.identify (C := C) (D := C)
      (u := id) (homeo_cov (Homeomorph.refl X)) mdifferentiable_id y.property x.property e.symm
    let k (z : ↥halfPlane) : ↥halfPlane := ⟨_,changeBase_on x.property y.property hr z.property⟩
    refine ⟨k,(changeBase_diff x.property hr).continuousOn.domRestrict.subtype_mk _,?_,
      fun z => eq z.val z.property,fun a b => changeBase_dist x.property y.property hr a.property b.property⟩
    apply Subtype.ext
    change changeBase x.val y.val r x.val = y.val
    simp [changeBase,cay,uncay]
  obtain ⟨F,cf,eq,M,bd⟩ := bounded_lift cov onto d cd trans h H start stop
  have cv : Convex ℝ halfPlane := convex_halfSpace_gt Complex.imLm.isLinear _
  let z : ↥halfPlane := ⟨I,by simp [halfPlane]⟩
  let : ContractibleSpace ↥halfPlane := cv.contractibleSpace ⟨_,z.property⟩
  obtain ⟨r,hr,key⟩ := LiftLines.identify (C := C) (D := C) (homeo_cov h) dh
    (F z).property z.property (eq z)
  let k (w : ↥halfPlane) : ↥halfPlane := ⟨_,changeBase_on z.property (F z).property hr w.property⟩
  have ck : Continuous k := (changeBase_diff z.property hr).continuousOn.domRestrict.subtype_mk _
  have kF : k = F := cov.eq_of_comp_eq ck cf (funext fun w =>
    (key w.val w.property).trans (eq w).symm) z (Subtype.ext (by
      change changeBase z.val (F z).val r z.val = _
      simp [changeBase,cay,uncay]))
  have iden := rigid_change z.property (F z).property hr (M := M) (by
    intro w hw
    change d ⟨w,hw⟩ (k ⟨w,hw⟩) ≤ M
    rw [kF]; exact bd _)
  intro x
  obtain ⟨w,hw,rfl⟩ := C.onto x
  exact (key w hw).symm.trans (congrArg C.proj (iden w hw))

open scoped OnePoint

private theorem plane_affine (k : ℂ ≃ₜ ℂ) (dk : Differentiable ℂ k) :
    ∃ a b : ℂ, ∀ z, k z = a*z+b := by
  let K := k.onePointCongr
  have fin (z : ℂ) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) K (z : Y) := by
    apply (inCharts (p := (z:Y)) (q := (k z:Y)) (mem_chart_source _ _) (mem_chart_source _ _)).mpr
    refine ⟨K.continuous.continuousAt,?_⟩
    rw [chart_coe,chart_coe,south_coe]
    have e : south ∘ K ∘ south.symm = k := by
      funext w
      exact south_coe _
    rw [e]
    exact dk _
  have hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) K := by
    intro z
    induction z using OnePoint.rec with
    | coe w => exact fin w
    | infty =>
      apply RiemannSurface.Cylinders.removable_at K.continuous.continuousAt
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hy
      exact fin w
  obtain ⟨a,b,_,eq⟩ := affine_at_infty (h := K) hol rfl
  exact ⟨a,b,fun z => OnePoint.coe_injective (eq z)⟩

private theorem lift_diff {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {p : ℂ → X} (cov : IsCoveringMap p)
    (dp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) {F : ℂ → ℂ} (cf : Continuous F)
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (p ∘ F)) (localinj : IsLocallyInjective F) : Differentiable ℂ F := by
  intro z
  let e := chartAt ℂ (p (F z))
  have mem : p (F z) ∈ e.source := mem_chart_source _ _
  have idz (w : ℂ) : w ∈ (chartAt ℂ w).source := mem_chart_source _ _
  have a : AnalyticAt ℂ (e ∘ p) (F z) := analyticInCharts dp (idz _) mem
  have b : AnalyticAt ℂ ((e ∘ p) ∘ F) z := analyticInCharts hol (idz _) mem
  obtain ⟨U,op,zu,inj⟩ := cov.isLocalHomeomorph.isLocallyInjective (F z)
  have d : AnalyticAt ℂ F z := by
    apply analyticAt_lift (Eventually.of_forall (fun w => cf.continuousAt)) a b
    have near : ∀ᶠ w in 𝓝 z, F w ∈ U ∧ p (F w) ∈ e.source :=
      (cf.continuousAt.eventually (op.mem_nhds zu)).and
        ((hol z).continuousAt.eventually (e.open_source.mem_nhds mem))
    obtain ⟨W,opw,zw,wi⟩ := localinj z
    filter_upwards [near.filter_mono nhdsWithin_le_nhds,mem_nhdsWithin_of_mem_nhds (opw.mem_nhds zw),
      self_mem_nhdsWithin] with w hw wW ne eq
    exact ne (wi wW zw (inj hw.1 zu (e.injOn hw.2 mem eq)))
  exact d.differentiableAt

/-- The plane cover of a compact torus has translation deck group.
A marked point kills the remaining translation freedom. -/
theorem torus_rigidity {X : Type} [TopologicalSpace X] [CompactSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {p : ℂ → X} (cov : IsCoveringMap p) (onto : Surjective p)
    (dp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p)
    (h : X ≃ₜ X) (dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (H : C(unitInterval × X,X)) (start : ∀ x, H (0,x) = x)
    (stop : ∀ x, H (1,x) = h x) {x : X} (fx : h x = x) : ∀ y, h y = y := by
  have deck (u v : ℂ) (e : p u = p v) : ∀ z, p (z+(v-u)) = p z := by
    obtain ⟨k,ku,pk⟩ := Surface.Bigon.universal_deck_at cov e
    have hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (p ∘ k) := (show p ∘ k = p from funext pk).symm ▸ dp
    obtain ⟨a,b,eq⟩ := plane_affine k (lift_diff cov dp k.continuous hol
      k.isLocalHomeomorph.isLocallyInjective)
    have one : a = 1 := by
      by_contra ne
      have n := sub_ne_zero.mpr ne
      have fix : k (-b/(a-1)) = -b/(a-1) := by rw [eq]; field_simp; ring
      have iden := Surface.Bigon.deck_eq_id_of_fixed cov k pk fix
      have eq0 := iden 0
      have eq1 := iden 1
      rw [eq] at eq0 eq1
      apply ne
      linear_combination eq1 - eq0
    rw [eq,one,one_mul] at ku
    intro z
    rw [← ku,add_sub_cancel_left,← one_mul z,← one,← eq,pk,one,one_mul]
  have trans (x y : ℂ) (e : p x = p y) : ∃ k : ℂ → ℂ, Continuous k ∧ k x = y ∧
      (∀ z, p (k z) = p z) ∧ ∀ a b, ‖k b - k a‖ = ‖b-a‖ := by
    exact ⟨fun z => z+(y-x),continuous_id'.add continuous_const,by simp,deck x y e,
      fun a b => by simp⟩
  obtain ⟨F,cf,eq,M,bd⟩ := bounded_lift cov onto (fun z w => ‖w-z‖)
    (continuous_snd.sub continuous_fst).norm trans h H start stop
  have hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (p ∘ F) := by
    rw [show p ∘ F = h ∘ p from funext eq]
    exact dh.comp dp
  have inj : IsLocallyInjective F := by
    intro z
    obtain ⟨U,uo,zu,ui⟩ := cov.isLocalHomeomorph.isLocallyInjective z
    exact ⟨U,uo,zu,fun a ha b hb e => ui ha hb (h.injective
      ((eq a).symm.trans ((congrArg p e).trans (eq b))))⟩
  have df := lift_diff cov dp cf hol inj
  have gd : Differentiable ℂ (fun z => F z-z) := df.sub differentiable_id
  have gb : Bornology.IsBounded (range fun z => F z-z) := by
    apply (Metric.isBounded_iff_subset_closedBall (0:ℂ)).mpr
    refine ⟨M,?_⟩
    rintro _ ⟨z,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact bd z
  obtain ⟨u,rfl⟩ := onto x
  intro y
  obtain ⟨z,rfl⟩ := onto y
  have zz : F z = z+(F u-u) := by rw [← gd.apply_eq_apply_of_bounded gb z u]; simp
  exact (eq z).symm.trans ((congrArg p zz).trans (deck u (F u) ((eq u).trans fx).symm z))

private def closed_mark (N : MarkedRiemannSurface S P)
    (A : UniformizedSurface (∅ : Set S)) : A.X ≃ₜ N.X :=
  (A.mark.trans ((Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ S))).trans N.f

/-- Rigidity on all negative finite-type marked surfaces. Only the
uniformization of the closed compactification is needed. -/
theorem conformal_rigidity (fin : P.Finite) (neg : Negative S P)
    (N : MarkedRiemannSurface S P) (h : N.X ≃ₜ N.X)
    (dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (H : C(unitInterval × N.X,N.X)) (start : ∀ x, H (0,x) = x)
    (stop : ∀ x, H (1,x) = h x)
    (fix : ∀ x ∈ P, h (N.f x) = N.f x) : ∀ x, h x = x := by
  let : CompactSpace N.X := N.f.compactSpace
  rcases neg with ⟨sphere,hp⟩|⟨g,genus,hyp⟩
  · exact sphere_rigidity fin N (Or.inl sphere) hp h dh fix
  unfold IsHyperbolicType at hyp
  rcases g with _|(_|g)
  · exact sphere_rigidity fin N (Or.inr genus) (by omega) h dh fix
  · obtain ⟨A,hol,p,cov,onto,dp⟩ := External.parabolic_uniformization finite_empty
      (Or.inr ⟨1,genus,Or.inr ⟨rfl,rfl⟩⟩) (N.remark ∅)
    let e := closed_mark N A
    have de : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := hol
    obtain ⟨x,hx⟩ := (ncard_pos fin).mp (by omega)
    exact torus_rigidity (cov.homeomorph_comp e) (e.surjective.comp onto)
      (de.comp dp) h dh H start stop (fix x hx)
  · have hyper : Negative S ∅ := Or.inr ⟨g+2,genus,by unfold IsHyperbolicType; omega⟩
    obtain ⟨A,hol,⟨C⟩⟩ := External.hyperbolic_uniformization finite_empty hyper (N.remark ∅)
    let e := closed_mark N A
    have de : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := hol
    let D : Cover N.X := {
      proj := e ∘ C.proj
      covering := C.covering.homeomorph_comp e
      onto := by
        intro x
        obtain ⟨z,hz,eq⟩ := C.onto (e.symm x)
        exact ⟨z,hz,(congrArg e eq).trans (e.apply_symm_apply _)⟩
      holomorphic := de.comp_mdifferentiableOn C.holomorphic }
    exact hyperbolic_rigidity D h dh H start stop

/-- Two maps respecting the same relative marking are identical on a
negative surface when their quotient is holomorphic. This applies to
the automorphism clause in the equality case of Teichmüller's theorem. -/
theorem equality_of_conformal_quotient (fin : P.Finite) (neg : Negative S P)
    (M N : MarkedRiemannSurface S P) {h g : M.X ≃ₜ N.X}
    (ih : SurfaceIsotopicRel (M.f.trans h).toContinuousMap N.f.toContinuousMap P)
    (ig : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P)
    (dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (h.symm.trans g)) : g = h := by
  let k := h.symm.trans g
  have marked (s : S) (hs : s ∈ P) : k (N.f s) = N.f s := by
    have e : h (M.f s) = N.f s := eqOn_of_isotopic ih hs
    have e' : g (M.f s) = N.f s := eqOn_of_isotopic ig hs
    change g (h.symm (N.f s)) = _
    rw [← e,h.symm_apply_apply,e',e]
  obtain ⟨A,_⟩ := ih
  obtain ⟨B,_⟩ := ig
  let J := A.trans B.symm
  let F := M.f.trans h
  let H : C(unitInterval × N.X,N.X) := ⟨fun z => J (z.1,F.symm z.2),
    J.continuous.comp (continuous_fst.prodMk (F.symm.continuous.comp continuous_snd))⟩
  have start (x) : H (0,x) = x := (J.apply_zero (F.symm x)).trans (F.apply_symm_apply x)
  have stop (x) : H (1,x) = k x := by
    refine (J.apply_one (F.symm x)).trans ?_
    change g (M.f (M.f.symm (h.symm x))) = g (h.symm x)
    rw [M.f.apply_symm_apply]
  have eq := conformal_rigidity fin neg N k dh H start stop marked
  exact Homeomorph.ext (fun x => by
    have e := eq (h x)
    change g (h.symm (h x)) = h x at e
    rwa [h.symm_apply_apply] at e)

/-- A conformal automorphism isotopic to the identity relative to the
marked points on a negative finite-type surface is the identity. -/
theorem marked_conformal_rigidity (fin : P.Finite) (neg : Negative S P)
    (N : MarkedRiemannSurface S P) {h : N.X ≃ₜ N.X}
    (dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (iso : SurfaceIsotopicRel h.toContinuousMap (Homeomorph.refl N.X).toContinuousMap (N.f '' P)) :
    h = Homeomorph.refl N.X := by
  have fix (x : S) (hx : x ∈ P) : h (N.f x) = N.f x :=
    eqOn_of_isotopic iso (mem_image_of_mem _ hx)
  obtain ⟨H,_⟩ := iso
  exact Homeomorph.ext (conformal_rigidity fin neg N h dh H.symm.toHomotopy.toContinuousMap
    H.symm.apply_zero H.symm.apply_one fix)

end Teichmuller.Hubbard
