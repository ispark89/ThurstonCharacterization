/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Negative
public import Foundations.RiemannSurfaces.Perron.PlaneDeck
public import Mathlib.Algebra.Module.ZLattice.Basic
@[expose] public section
open Topology Set Filter Function Module Surface Thurston
open scoped Manifold ContDiff
noncomputable section
namespace Uniformization.Perron

variable {Z S : Type} [TopologicalSpace S]

def periods (p : ℂ → S) : AddSubgroup ℂ where
  carrier := {z | Periodic p z}
  zero_mem' := fun z => by simp
  add_mem' := fun h g => Periodic.add_period h g
  neg_mem' := fun h => Periodic.neg h

theorem translation_cover {p : ℂ → S} (cov : IsCoveringMap p) (sur : Surjective p)
    (tr : ∀ u v, p u = p v → Periodic p (v-u)) :
    IsAddQuotientCoveringMap p (periods p) ∧ DiscreteTopology (periods p) := by
  have e (z : periods p) (x : ℂ) : p (z +ᵥ x) = p x := by
    change p (z.val + x) = _
    rw [add_comm]
    exact z.property x
  constructor
  · refine ⟨cov.isQuotientMap sur,⟨fun g => continuous_const.add continuous_id⟩,?_,?_⟩
    · intro x y
      constructor
      · intro h
        exact ⟨⟨x-y,tr y x h.symm⟩,sub_add_cancel x y⟩
      rintro ⟨g,rfl⟩
      exact e g y
    intro x
    obtain ⟨V,o,m,i⟩ := cov.isLocalHomeomorph.isLocallyInjective x
    refine ⟨V,o.mem_nhds m,?_⟩
    rintro g ⟨_,⟨y,u,rfl⟩,v⟩
    have q : g.val + y = y := i v u (e g y)
    exact Subtype.ext (add_right_cancel (q.trans (zero_add y).symm))
  have b : (periods p : Set ℂ) = p ⁻¹' {p 0} := by
    ext z
    constructor
    · intro m
      simpa using (show Periodic p z from m) 0
    intro u
    change Periodic p z
    simpa using tr 0 z (show p z = p 0 from u).symm
  change DiscreteTopology ↥(periods p : Set ℂ)
  rw [b]
  exact (cov _).discreteTopology_fiber

theorem period_rank (L : AddSubgroup ℂ) [DiscreteTopology L] :
    Module.finrank ℤ L ≤ 2 := by
  let V := AddSubgroup.toIntSubmodule L
  have h : DiscreteTopology (Submodule.span ℤ (V : Set ℂ)) := by
    rw [Submodule.span_eq]; exact (inferInstance : DiscreteTopology L)
  have b := Real.finrank_eq_int_finrank_of_discrete h
  unfold Set.finrank at b
  rw [Submodule.span_eq] at b
  change Module.finrank ℤ V ≤ 2
  rw [←b,←Complex.finrank_real_complex]
  exact Submodule.finrank_le _

theorem genus_plane_le_one [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z]
    [IsManifold 𝓘(ℂ) ω Z] (H : Z ≃ₜ S) {g : ℕ} (gen : HasTopologicalGenus S g)
    (cover : PlaneCovered Z) : g ≤ 1 := by
  obtain ⟨p,c,u,d⟩ := cover
  obtain ⟨q,b⟩ := translation_cover (c.homeomorph_comp H) (H.surjective.comp u)
    (fun x y e z => congrArg H (Quasiconformal.Rings.plane_cover_translation c d (H.injective e) z))
  let L := periods (H ∘ p)
  obtain ⟨x,⟨j⟩⟩ := gen
  obtain ⟨a,h⟩ := (H.surjective.comp u) x
  let i := q.fundamentalGroupEquiv (x := x) ⟨a,h⟩
  let : CommGroup (FundamentalGroup S x) :=
    { (inferInstance : Group (FundamentalGroup S x)) with
      mul_comm := fun a b => i.injective (by rw [map_mul,map_mul,mul_comm]) }
  let k := i.symm.trans (Group.Abelianization.equivOfComm.trans j)
  let e : L ≃+ (Fin (2*g) → ℤ) :=
    { toFun := fun a => (k (MulOpposite.op (Multiplicative.ofAdd a))).toAdd
      invFun := fun a => (k.symm (Multiplicative.ofAdd a)).unop.toAdd
      left_inv := fun a => by simp
      right_inv := fun a => by simp
      map_add' := fun a b => by simp [map_mul,add_comm] }
  have r := e.toIntLinearEquiv.finrank_eq
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at r
  have v : Module.finrank ℤ L ≤ 2 := period_rank L
  omega

variable [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
    [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S] {P : Set S}
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.analytic MarkedRiemannSurface.hausdorff MarkedRiemannSurface.connected
  MarkedRiemannSurface.secondCountable UniformizedSurface.topology UniformizedSurface.charted
  UniformizedSurface.hausdorff UniformizedSurface.analytic

omit [CompactSpace S] in
theorem positive_genus_models (M : MarkedRiemannSurface S P) {g : ℕ}
    (pos : 0 < g) (gen : HasTopologicalGenus S g) :
    PlaneCovered M.X ∨ Nonempty (Collar.Cover M.X) := by
  obtain ⟨Y,t,s,c,j,b,l,q,cov,sur,d⟩ := analytic_universal (X := M.X)
  obtain ⟨_,_⟩ := universal_large cov sur (pi_infinite pos gen M.f)
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  rcases noncompact_uniformization y with ⟨f,_,_,a⟩|⟨f,_,_,a⟩
  · exact Or.inl ⟨_,cov.comp_homeomorph f.symm,sur.comp f.symm.surjective,
      d.comp (plane_hol f a)⟩
  exact Or.inr (disk_cover cov sur d f a)

omit [CompactSpace S] in
theorem closed_model (M : MarkedRiemannSurface S P) (e : P = ∅)
    (C : ∀ Y : Type, [TopologicalSpace Y] → [ChartedSpace ℂ Y] → Prop) (c : C M.X) :
    ∃ A : UniformizedSurface P, A.Conformal M ∧ C A.X := by
  subst P
  exact model_of_embedding M (Homeomorph.refl M.X).isEmbedding
    (by rw [image_empty,compl_empty,(Homeomorph.refl M.X).surjective.range_eq])
    mdifferentiable_id C c

theorem negative_uniformization (fin : P.Finite) (M : MarkedRiemannSurface S P)
    (neg : FiniteType.Negative S P) :
    ∃ A : UniformizedSurface P, A.Conformal M ∧ Nonempty (Collar.Cover A.X) := by
  rcases P.eq_empty_or_nonempty with e|n
  · apply closed_model M e (fun Y _ _ => Nonempty (Collar.Cover Y))
    rcases neg with ⟨_,k⟩|⟨g,h,k⟩
    · simp [e] at k
    unfold IsHyperbolicType at k
    rw [e,ncard_empty] at k
    exact (positive_genus_models M (by omega) h).resolve_left
      (fun a => by have := genus_plane_le_one M.f.symm h a; omega)
  exact negative_open fin M n neg
end Uniformization.Perron
