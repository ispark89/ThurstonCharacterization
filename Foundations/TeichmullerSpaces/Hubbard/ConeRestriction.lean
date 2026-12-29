/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.MidRule
public import Foundations.TeichmullerSpaces.Hubbard.ZeroMid
public import Foundations.TeichmullerSpaces.Hubbard.PatchGlue

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {Y : Set X}

/-- The cone rule transports to the interior of the excised surface.
At the apex the regular-chart condition is vacuous. -/
theorem singular_mid [CompactSpace X] [ConnectedSpace X] (nz : ∃ x, x ∉ q.zeroLocus)
    (kp : 0 < K) (x : ↥Y) (hx : x.val ∈ interior Y) (np : x.val ∉ P)
    (sg : x.val ∈ singularSet q) :
    ∃ (d : ↥Y → ↥Y → ℝ) (m : ↥Y → ↥Y → ↥Y) (U : Set ↥Y), U ∈ 𝓝 x ∧
      LocalMid d m U ∧ ∀ y ∈ U, MidRule q K d m y := by
  obtain ⟨d,m,U,un,lm,rule⟩ := zero_mid nz kp np
  obtain ⟨W,wn,good⟩ := mid_transport (Subtype.val : ↥Y → X) (pin x) (x := x)
    (Eventually.of_forall fun a => ⟨continuousAt_subtypeVal,pin_sub x a⟩)
    (by
      filter_upwards [isOpen_interior.mem_nhds hx] with b hb
      exact ⟨pin_ct_at x (mem_interior_iff_mem_nhds.mp hb),pin_val x (interior_subset hb)⟩)
    un lm
  let V := W ∩ (Subtype.val ⁻¹' (U ∩ interior Y))
  refine ⟨_,_,V,inter_mem wn (continuous_subtypeVal.continuousAt
    (inter_mem un (isOpen_interior.mem_nhds hx))),good.mono inter_subset_left,?_⟩
  intro y hy D f op nf z hz he
  let τ := fun w : ℂ => w+z
  have nt : NaturalDevelopment q (τ ⁻¹' D) (f ∘ τ) := by
    rw [show τ = fun w : ℂ => 1*(w - -z) by funext w; simp [τ]]
    exact nf.affine_precomp op (by simp)
  have center : (f ∘ τ) 0 = y.val := by simpa [τ] using he
  have reg : f z ≠ x.val := fun h => nf.avoids_singularSet hz (h.symm ▸ sg)
  obtain ⟨S,sn,r⟩ := rule (op.preimage (by unfold τ; fun_prop)) nt
    (by simpa [τ] using hz) (center.symm ▸ hy.2.1) (by simpa [τ] using reg)
  have sub : Tendsto (fun w : ℂ => w-z) (𝓝 z) (𝓝 0) := by
    simpa only [sub_self] using (show Continuous (fun w : ℂ => w-z) by fun_prop).continuousAt (x := z) |>.tendsto
  have ct := nf.hol.continuousOn.continuousAt (op.mem_nhds hz)
  obtain ⟨T,tn,cr⟩ := diagonal_shrink (x := z) (p := fun a b : ℂ => f ((a+b)/2) ∈ Y) (by
    have av : Tendsto (fun p : ℂ × ℂ => (p.1+p.2)/2) (𝓝 (z,z)) (𝓝 z) := by
      simpa only [show (z+z)/2 = z by ring] using
        (show Continuous (fun p : ℂ × ℂ => (p.1+p.2)/2) by fun_prop).continuousAt (x := (z,z)) |>.tendsto
    exact av (ct (by rw [he]; exact mem_interior_iff_mem_nhds.mp hy.2.2)))
  refine ⟨T ∩ (fun w : ℂ => w-z) ⁻¹' S,inter_mem tn (sub sn),?_⟩
  rintro u ⟨hu,us⟩ v ⟨hv,vs⟩ a b rfl' rfl''
  obtain ⟨dist,mid⟩ := r (u-z) us (v-z) vs
  simp only [Function.comp_apply,τ,sub_add_cancel,sub_sub_sub_cancel_right,
    show (u-z+(v-z))/2+z = (u+v)/2 by ring,rfl',rfl''] at dist mid
  refine ⟨dist,?_⟩
  change (pin x (m a.val b.val)).val = _
  rw [mid,pin_val x (cr u hu v hv)]

variable {d d' : ↥Y → ↥Y → ℝ} {m m' : ↥Y → ↥Y → ↥Y} {x : ↥Y}

omit [T2Space X] in
theorem MidRule.agree (reg : x.val ∉ singularSet q)
    (a : MidRule q K d m x) (b : MidRule q K d' m' x) :
    ∃ V ∈ 𝓝 x, ∀ u ∈ V, ∀ v ∈ V, d u v = d' u v ∧ m u v = m' u v := by
  obtain ⟨_,D,_,f,_,op,_,h0,_,fx,_,_,_,_,_,nf,_⟩ := regular_local_development reg
  obtain ⟨S,sn,r⟩ := a op nf 0 h0 fx
  obtain ⟨T,tn,s⟩ := b op nf 0 h0 fx
  have mem : f '' (S ∩ T) ∈ 𝓝 x.val := by
    rw [← fx,← nf.map_nhds op h0]
    exact image_mem_map (inter_mem sn tn)
  refine ⟨Subtype.val ⁻¹' (f '' (S ∩ T)),continuous_subtypeVal.continuousAt mem,?_⟩
  rintro u ⟨i,⟨is',it⟩,iu⟩ v ⟨j,⟨js,jt⟩,jv⟩
  have ar := r i is' j js u v iu jv
  have bs := s i it j jt u v iu jv
  exact ⟨ar.1.trans bs.1.symm,Subtype.ext (ar.2.trans bs.2.symm)⟩

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem MidRule.congr (a : MidRule q K d m x) {V : Set ↥Y} (vn : V ∈ 𝓝 x)
    (eq : ∀ u ∈ V, ∀ v ∈ V, d' u v = d u v ∧ m' u v = m u v) :
    MidRule q K d' m' x := by
  intro D f op nf z hz e
  obtain ⟨S,sn,r⟩ := a op nf z hz e
  obtain ⟨U,un,qv⟩ := subtype_nhds vn
  have ct := nf.hol.continuousOn.continuousAt (op.mem_nhds hz)
  refine ⟨S ∩ f ⁻¹' U,inter_mem sn (ct (by rwa [e])),?_⟩
  rintro u ⟨hu,fu⟩ v ⟨hv,fv⟩ i j iu jv
  have same := eq i (qv i (iu ▸ (show f u ∈ U from fu))) j (qv j (jv ▸ (show f v ∈ U from fv)))
  rw [same.1,same.2]
  exact r u hu v hv i j iu jv

end Teichmuller.Hubbard
