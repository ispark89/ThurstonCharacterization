/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinPlanar
public import Foundations.SurfaceTopology.Epstein.EpsteinPuncture

@[expose] public section
open HyperbolicSurface.Representatives Surface.Annulus Surface.Bigon Surface.Disk
/-! # Epstein's disjoint annulus on punctured spheres

The omitted set may be any closed subset of the sphere. Work in the
component of its complement containing the free homotopy, then embed
the resulting compact annulus back into the original sphere. This last
step gives a genuine ambient isotopy fixing the entire omitted set. -/
open Set Function Topology Surface Thurston Thurston.Sphere
open scoped unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Epstein
open Surface.Curves

theorem open_annulus {U : Set Y} (op : IsOpen U) (conn : IsConnected U)
    {f g : ℝ → U} (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (dis : Disjoint (range f) (range g)) (essential : ¬ BoundsDisk (range g)) :
    Cut.Exact f g ∧ CurveIsotopic ∅ (range f) (range g) := by
  let := open_surface op
  have := isConnected_iff_connectedSpace.mp conn
  exact planar_annulus op.isOpenEmbedding_subtypeVal hf hg free dis essential

section
variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
variable {P : Set S} {f g : ℝ → S}

/-- All points of both real-parametrized loops lie in the component
of the complement containing the homotopy square. -/
theorem free_restriction (cl : IsClosed P) (hf : Simple f) (hg : Simple g)
    (free : Free P f g) :
    ∃ U : Set S, IsOpen U ∧ IsConnected U ∧ U ⊆ Pᶜ ∧
      ∃ u v : ℝ → U, Simple u ∧ Simple v ∧ Free ∅ u v ∧
        Subtype.val ∘ u = f ∧ Subtype.val ∘ v = g := by
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace Plane S
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,unitInterval.zero_mem⟩)
  obtain ⟨ε,sign,H,away,loop,first,last⟩ := free
  let U := pathComponentIn Pᶜ (H (0,0))
  have sub : range H ⊆ U :=
    (isPathConnected_range H.continuous).subset_pathComponentIn (mem_range_self _)
      (by rintro _ ⟨z,rfl⟩; exact away z)
  have freeU : Free Uᶜ f g :=
    ⟨ε,sign,H,fun z h => h (sub (mem_range_self z)),loop,first,last⟩
  let u : ℝ → U := fun t => ⟨f t,not_not.mp (freeU.avoid hf.period t)⟩
  let v : ℝ → U := fun t => ⟨g t,not_not.mp
    ((freeU.symm hf.period hg.period).avoid hg.period t)⟩
  have hu : Simple u := ⟨hf.cont.subtype_mk _,fun t => Subtype.ext (hf.period t),
    fun s t h => hf.inj s t (congrArg Subtype.val h)⟩
  have hv : Simple v := ⟨hg.cont.subtype_mk _,fun t => Subtype.ext (hg.period t),
    fun s t h => hg.inj s t (congrArg Subtype.val h)⟩
  let K : C(I × I,U) :=
    ⟨fun z => ⟨H z,sub (mem_range_self z)⟩,H.continuous.subtype_mk _⟩
  have h0 : H (0,0) ∈ Pᶜ := away (0,0)
  exact ⟨U,cl.isOpen_compl.pathComponentIn _,(isPathConnected_pathComponentIn h0).isConnected,
    pathComponentIn_subset,u,v,hu,hv,⟨ε,sign,K,fun _ => notMem_empty _,
      fun t => Subtype.ext (loop t),fun t => Subtype.ext (first t),
      fun t => Subtype.ext (last t)⟩,rfl,rfl⟩

end

variable {P : Set Y} {f g : ℝ → Y}

/-- Disjoint simple freely homotopic curves bound an unmarked annulus
provided the second curve does not bound an unmarked disk. -/
theorem punctured_annulus (cl : IsClosed P) (hf : Simple f) (hg : Simple g)
    (free : Free P f g) (dis : Disjoint (range f) (range g))
    (essential : ¬ ∃ k : C(UnitDisk,Y), Injective k ∧
      k '' {z | ‖z.val‖ = 1} = range g ∧ Disjoint (range k) P) :
    (∃ (A : Set Y) (e : Circle × I ≃ₜ A), annulusLevel e 0 = range g ∧
      annulusLevel e 1 = range f ∧ Disjoint A P) ∧
      CurveIsotopic P (range f) (range g) := by
  obtain ⟨U,op,conn,sub,u,v,hu,hv,hom,rfl,rfl⟩ := free_restriction cl hf hg free
  have off : Disjoint (range u) (range v) := by
    apply disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,h⟩
    exact disjoint_left.mp dis (mem_range_self a) ⟨b,congrArg Subtype.val h⟩
  have ess : ¬ BoundsDisk (range v) := by
    rintro ⟨k,ki,bd⟩
    apply essential
    refine ⟨⟨Subtype.val ∘ k,continuous_subtypeVal.comp k.continuous⟩,
      Subtype.val_injective.comp ki,?_,?_⟩
    · change (Subtype.val ∘ k) '' _ = _
      rw [image_comp,bd,range_comp]
    · apply disjoint_left.mpr
      rintro _ ⟨z,rfl⟩
      exact sub (k z).property
  obtain ⟨⟨A,e,l,r⟩,_⟩ := open_annulus op conn hu hv hom off ess
  let B := (Subtype.val : U → Y) '' A
  let j : Circle × I ≃ₜ B :=
    e.trans (op.isOpenEmbedding_subtypeVal.isEmbedding.homeomorphImage A)
  have eq (t : I) : annulusLevel j t = Subtype.val '' annulusLevel e t := by
    unfold annulusLevel
    rw [← range_comp]
    rfl
  have left : annulusLevel j 0 = range (Subtype.val ∘ v) := by rw [eq,l,range_comp]
  have right : annulusLevel j 1 = range (Subtype.val ∘ u) := by rw [eq,r,range_comp]
  have avoid : Disjoint B P := by
    apply disjoint_left.mpr
    rintro _ ⟨a,_,rfl⟩
    exact sub a.property
  refine ⟨⟨B,j,left,right,avoid⟩,?_⟩
  have iso := surface_annulus_boundary_isotopic_general j cl avoid
  rw [left,right] at iso
  exact iso.symm

end Surface.Epstein
end
open Surface.Epstein
#print axioms open_annulus
#print axioms free_restriction
#print axioms punctured_annulus
