/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.LongGerms

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {Y : Set X} {L H : ℝ}
local notation "D" => horizontalDomain
local notation "F" => horizontalDevelopment

def seamSet (A : Transversal (opposite q)) (H : ℝ) :=
  (fun y => F A (xy 0 y)) '' Icc 0 H

structure LongSide (A : Transversal (opposite q)) (J : Set X) (H L : ℝ) : Prop where
  bound : ∀ u ∈ Icc 0 H, -u ∈ Ioo A.l A.r
  image : J = seamSet A H
  inj : InjOn (fun y => F A (xy 0 y)) (Icc 0 H)
  tr : ∀ y ∈ Ioo 0 H, ∀ᶠ z in 𝓝 (xy 0 y), F A z ∈ J ↔ z.re = 0
  gap : ∀ u ∈ Ioo 0 H, ∀ t ∈ Ioc 0 L, F A (xy t u) ∉ J

theorem small_side (A : Transversal (opposite q)) {y : ℝ} (lp : 0 < L)
    (seg : ∀ t ≥ 0, xy t y ∈ D A) (yo : IsOpen Y) (py : F A (xy 0 y) ∈ Y)
    (nc : ¬ IsCompact (horizontalLeaf q (F A (xy 0 y)))) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ S : Transversal (opposite q),
      LongSide S (seamSet S (2*d)) (2*d) L ∧ seamSet S (2*d) ⊆ Y ∧
      ∀ u ∈ Icc 0 (2*d), F S =ᶠ[𝓝 (xy 0 u)] (F A ∘ fun z => z+xy 0 (y-d)) := by
  have nf := horizontalDevelopment_natural A
  have op := horizontalDomain_open A
  have h0 := seg 0 le_rfl
  obtain ⟨U,uo,pu,_,inj⟩ := nf.locally_injective q op h0
  have ct : Continuous (xy 0) := by unfold xy; fun_prop
  obtain ⟨r,rp,b⟩ := Metric.eventually_nhds_iff.mp (ct.continuousAt.eventually
    ((uo.eventually_mem pu).and (show ∀ᶠ z in 𝓝 (xy 0 y), F A z ∈ Y from
      (nf.hol.continuousOn.continuousAt (op.mem_nhds h0)) (yo.mem_nhds py))))
  filter_upwards [long_germ A lp seg nc,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds rp)]
    with d hd dr
  change d < r at dr
  obtain ⟨S,bound,matchS,gap⟩ := hd
  let τ := fun z => z + xy 0 (y-d)
  have tc : Continuous τ := continuous_id.add continuous_const
  have near (u : ℝ) (hu : u ∈ Icc 0 (2*d)) :
      τ (xy 0 u) ∈ U ∧ F A (τ (xy 0 u)) ∈ Y := by
    rw [show τ (xy 0 u) = xy 0 (u+(y-d)) by simp [τ,xy]; ring]
    apply b
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  refine ⟨S,⟨bound,rfl,?_,?_,?_⟩,?_,matchS⟩
  · intro u hu v hv e
    have e' : F A (τ (xy 0 u)) = F A (τ (xy 0 v)) :=
      (matchS u hu).eq_of_nhds.symm.trans (e.trans (matchS v hv).eq_of_nhds)
    simpa [τ,xy] using congrArg Complex.im (inj (near u hu).1 (near v hv).1 e')
  · intro u hu
    have hu' := Ioo_subset_Icc_self hu
    have im : (xy 0 u).im ∈ Ioo 0 (2*d) := by simpa [xy] using hu
    filter_upwards [matchS u hu',tc.continuousAt (uo.mem_nhds (near u hu').1),
      continuous_im.continuousAt (isOpen_Ioo.mem_nhds im)] with z hz zu zi
    constructor
    · rintro ⟨v,hv,e⟩
      have eq : F A (τ z) = F A (τ (xy 0 v)) :=
        hz.symm.trans (e.symm.trans (matchS v hv).eq_of_nhds)
      simpa [τ,xy] using congrArg Complex.re (inj zu (near v hv).1 eq)
    · intro zr
      exact ⟨z.im,Ioo_subset_Icc_self zi,congrArg (F S) (by simpa [xy,zr] using re_add_im z)⟩
  · rintro u hu t ht ⟨v,hv,e⟩
    exact (gap u (Ioo_subset_Icc_self hu) v hv t ht).1 e.symm
  · rintro _ ⟨u,hu,rfl⟩
    change F S (xy 0 u) ∈ Y; rw [(matchS u hu).eq_of_nhds]; exact (near u hu).2

theorem long_pair [CompactSpace X] [ConnectedSpace X] (a : q.area univ = 1)
    (yo : IsOpen Y) (yn : Y.Nonempty) (lp : 0 < L)
    (np : ∀ p ∈ Y, p ∉ singularSet q → ¬ IsCompact (horizontalLeaf q p)) :
    ∃ (A B : Transversal (opposite q)) (H : ℝ) (J : Set X), 0 < H ∧ J ⊆ Y ∧
      LongSide A J H L ∧ LongSide B J H L ∧
      ∀ u ∈ Icc 0 H, F A =ᶠ[𝓝 (xy 0 u)] (F B ∘ fun z => xy 0 H - z) := by
  obtain ⟨A,B,y,py,da,db,matchAB⟩ := centered_rays a yo yn
  have by' : F B (xy 0 (-y)) ∈ Y := by
    rw [matchAB.eq_of_nhds] at py
    simpa [xy] using py
  have ca := small_side A lp da yo py (np _ py ((horizontalDevelopment_natural A).avoids_singularSet (da _ le_rfl)))
  have cb := small_side B lp db yo by' (np _ by' ((horizontalDevelopment_natural B).avoids_singularSet (db _ le_rfl)))
  have ct : Continuous (xy 0) := by unfold xy; fun_prop
  obtain ⟨O,sub,oo,po⟩ := mem_nhds_iff.mp matchAB
  obtain ⟨r,rp,b⟩ := Metric.isOpen_iff.mp (oo.preimage ct) y po
  obtain ⟨d,⟨S,sa,sy,es⟩,⟨T,sb,_,et⟩,dp,dr⟩ :=
    (ca.and (cb.and ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
      (show ∀ᶠ d in 𝓝[>] (0:ℝ), d < r from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds rp))))).exists
  change 0 < d at dp
  change d < r at dr
  have rev (u : ℝ) (hu : u ∈ Icc 0 (2*d)) : 2*d-u ∈ Icc 0 (2*d) :=
    ⟨by linarith [hu.2],by linarith [hu.1]⟩
  let σ := fun z => xy 0 (2*d) - z
  have act (u : ℝ) : σ (xy 0 u) = xy 0 (2*d-u) := by simp [σ,xy]; ring
  have eq (u : ℝ) (hu : u ∈ Icc 0 (2*d)) : F S =ᶠ[𝓝 (xy 0 u)] (F T ∘ σ) := by
    have tc : Tendsto σ (𝓝 (xy 0 u)) (𝓝 (xy 0 (2*d-u))) := by
      rw [← act]; exact (continuous_const.sub continuous_id).continuousAt
    have mem : xy 0 u + xy 0 (y-d) ∈ O := by
      rw [show xy 0 u + xy 0 (y-d) = xy 0 (u+(y-d)) by simp [xy]; ring]
      apply b; rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have m : ∀ᶠ z in 𝓝 (xy 0 u), z+xy 0 (y-d) ∈ O :=
      (continuous_id.add continuous_const).continuousAt (oo.mem_nhds mem)
    filter_upwards [es u hu,tc.eventually (et _ (rev u hu)),m] with z h1 h2 h3
    change F S z = F T (σ z)
    rw [h1,h2,Function.comp_apply,Function.comp_apply,show F A (z+xy 0 (y-d)) =
      F B (-(z+xy 0 (y-d))) from sub h3]
    congr 1; simp [σ,xy]; ring
  have side (u : ℝ) (hu : u ∈ Icc 0 (2*d)) : F S (xy 0 u) = F T (xy 0 (2*d-u)) :=
    (eq u hu).eq_of_nhds.trans (congrArg (F T) (act u))
  have same : seamSet S (2*d) = seamSet T (2*d) := by
    apply subset_antisymm
    · rintro _ ⟨u,hu,rfl⟩
      exact ⟨_,rev u hu,(side u hu).symm⟩
    · rintro _ ⟨u,hu,rfl⟩
      exact ⟨_,rev u hu,by simpa using side _ (rev u hu)⟩
  exact ⟨S,T,2*d,_,by positivity,sy,sa,by rwa [same],eq⟩
end Teichmuller.Hubbard
