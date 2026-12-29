/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.SurfaceProjection
public import Foundations.TeichmullerSpaces.Deformation.TentContinuity
public import Foundations.Quasiconformal.Tensor.SphereBase
public import TeichmullerSpace.NormalForm

@[expose] public section
open Teichmuller.Deformation
/-! # Normalized sphere charts from projection continuity

Choose an ordering of the marked points once on the source. Surjectivity
of the tensor projection supplies a representative on the round sphere for
every marked class. A Möbius transformation then sends the first three
labels to 0, 1 and infinity without changing the class. -/
open Surface Thurston Thurston.Sphere Set Function Filter Topology
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Surface.FiniteType
open SphereQuadratic

theorem order_exists {S : Type} {P : Set S} (fin : P.Finite) (hp : 3 ≤ P.ncard) :
    Nonempty (LabelOrder P) := by
  let := fin.fintype
  let e := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq P)).symm
  let j := (Fin.castLEEmb hp).trans e.toEmbedding
  let a := j 0
  let b := j 1
  let c := j 2
  have ab : a ≠ b := j.injective.ne (by decide)
  have ac : a ≠ c := j.injective.ne (by decide)
  have bc : b ≠ c := j.injective.ne (by decide)
  let T := ({a,b,c} : Set P)ᶜ
  have card : Nat.card T = dim 0 P.ncard := by
    have three : ({a,b,c} : Set P).ncard = 3 := ncard_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩
    rw [Nat.card_coe_set_eq,ncard_compl,three,Nat.card_coe_set_eq]
    simp [dim]
  let f := (Finite.equivFinOfCardEq card).symm
  let l : Fin (dim 0 P.ncard) ↪ P :=
    ⟨fun i => (f i).val,Subtype.val_injective.comp f.injective⟩
  refine ⟨⟨a,b,c,l,ab,bc,ac,?_⟩⟩
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    exact (f i).property
  intro hy
  obtain ⟨i,hi⟩ := f.surjective ⟨y,hy⟩
  exact ⟨i,congrArg Subtype.val hi⟩

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}

theorem frame_exists (fin : P.Finite) (sphere : Nonempty (S ≃ₜ Y))
    (x : TeichmullerSpace S P) : ∃ A : Frame S, x = TeichmullerSpace.mk (A.pos.marked P) := by
  obtain ⟨a,ha⟩ := External.positive_marking inferInstance sphere
  let u : SphereMarking S := ⟨a,ha⟩
  obtain ⟨μ,hμ⟩ := Quasiconformal.Tensor.projection_surjective (Quasiconformal.Tensor.sphereIntegration u) fin (Or.inl sphere) x
  let b := Surface.Beltrami.deform u (Quasiconformal.Tensor.affineDisk μ)
  exact ⟨⟨b.val,b.property⟩,hμ.symm⟩

omit [CompactSpace S] in
theorem normalize_frame (o : LabelOrder P) (A : Frame S) :
    ∃ B z, o.Presents B (TeichmullerSpace.mk (A.pos.marked P)) z := by
  have inj := A.a.injective.comp (Subtype.val_injective (p := (· ∈ P)))
  obtain ⟨t,dt,tc,ta,tb⟩ := Sphere.normalize (inj.ne o.ac.symm) (inj.ne o.bc.symm) (inj.ne o.ab)
  let B : Frame S := ⟨A.a.trans t,
    positive_of_biholomorph (A.pos.marked P) t dt (inverse_holomorphic dt)⟩
  let z : Model 0 P := fun i => south (B.a (o.l i))
  refine ⟨B,z,?_,ta,tb,tc,?_⟩
  · apply TeichmullerSpace.mk_eq_mk.mpr
    refine ⟨t,dt,inverse_holomorphic dt,?_⟩
    change SurfaceIsotopicRel B.a.toContinuousMap B.a.toContinuousMap P
    exact ⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => B.a.isHomeomorph⟩
  intro i
  have h : o.l i ∉ ({o.a,o.b,o.c} : Set P) :=
    show o.l i ∈ ({o.a,o.b,o.c} : Set P)ᶜ from o.rest ▸ mem_range_self i
  have ne : B.a (o.l i) ≠ ∞ := by
    intro e
    have a : o.l i = o.c := inj (t.injective (e.trans tc.symm))
    exact h (by rw [a];simp)
  exact (south.left_inv (show B.a (o.l i) ∈ south.source by rw [south_source];exact ne)).symm

end Surface.FiniteType
end
