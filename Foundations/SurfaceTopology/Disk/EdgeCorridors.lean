/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.MarkedCellArcs
public import Foundations.SurfaceTopology.Disk.EdgeAssembly

@[expose] public section
open Set Function Metric Topology Filter Surface
open scoped unitInterval
noncomputable section
namespace Surface.Disk

variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- The initial and final subarcs that are fixed by the vertex
neighborhood correction. -/
def edgeEndPieces {x y : S} (a : Path x y) (δ : ℝ) : Set S :=
  a '' {t : I | t.val ≤ δ ∨ 1-δ ≤ t.val}

/-- If an embedded edge is a proper crosscut of a prescribed closed
disk, a sufficiently close homeomorphism fixing its two end pieces
carries it to a proper crosscut of the very same disk. The endpoint
pieces are essential: compact-open closeness alone cannot control a
path arbitrarily near the boundary endpoints. -/
theorem edge_corridor_neighborhood (D : IsotopyCell S) {x y : S} (a : Path x y)
    (hx : x ∈ frontier D.A) (hy : y ∈ frontier D.A)
    (inside : ∀ t : I, 0 < t.val → t.val < 1 → a t ∈ interior D.A)
    {δ : ℝ} (dp : 0 < δ) :
    ∀ᶠ f : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      (∀ z ∈ edgeEndPieces a δ, f z = z) →
      (∀ t : I, f (a t) ∈ D.A) ∧
      ∀ t : I, 0 < t.val → t.val < 1 → f (a t) ∈ interior D.A := by
  let J : Set I := {t | δ ≤ t.val ∧ t.val ≤ 1-δ}
  have cl : IsClosed J := (isClosed_le continuous_const continuous_subtypeVal).inter
    (isClosed_le continuous_subtypeVal continuous_const)
  have cp : IsCompact (a '' J) := cl.isCompact.image a.continuous
  have sub : a '' J ⊆ interior D.A := by
    rintro _ ⟨t,ht,rfl⟩
    exact inside t (dp.trans_le ht.1) (lt_of_le_of_lt ht.2 (by linarith))
  have ev := ContinuousMap.eventually_mapsTo (f := (Homeomorph.refl S).toContinuousMap)
    cp isOpen_interior sub
  filter_upwards [ev] with f hf fix
  have h0 : f x = x := fix x ⟨0,Or.inl dp.le,a.source⟩
  have h1 : f y = y := fix y ⟨1,Or.inr (by change 1-δ ≤ (1:ℝ); linarith),a.target⟩
  have inter (t : I) (l : 0 < t.val) (r : t.val < 1) : f (a t) ∈ interior D.A := by
    by_cases m : t.val ≤ δ ∨ 1-δ ≤ t.val
    · rw [fix _ ⟨t,m,rfl⟩]
      exact inside t l r
    · push Not at m
      exact hf ⟨t,⟨m.1.le,m.2.le⟩,rfl⟩
  refine ⟨fun t => ?_,inter⟩
  rcases t.property.1.eq_or_lt with l|l
  · have eq : t = 0 := Subtype.ext l.symm
    rw [eq,a.source,h0]
    exact D.closed.closure_subset hx.1
  · rcases t.property.2.eq_or_lt with r|r
    · have eq : t = 1 := Subtype.ext r
      rw [eq,a.target,h1]
      exact D.closed.closure_subset hy.1
    · exact interior_subset (inter t l r)

/-- In the disk coordinates, the original and the perturbed arc are
proper crosscuts with identical endpoints and parametrizations. This
is exactly the geometric input of the existing disk crosscut exchange
theorem. -/
theorem proper_crosscut_data (D : IsotopyCell S) {x y : S} (a : Path x y)
    (ia : Injective a) (hx : x ∈ frontier D.A) (hy : y ∈ frontier D.A)
    (inside : ∀ t : I, 0 < t.val → t.val < 1 → a t ∈ interior D.A)
    (h : S ≃ₜ S) (fixx : h x = x) (fixy : h y = y)
    (maps : ∀ t : I, h (a t) ∈ D.A)
    (inside' : ∀ t : I, 0 < t.val → t.val < 1 → h (a t) ∈ interior D.A) :
    ∃ u v : UnitDisk, ∃ p q : Path u v, Injective p ∧ Injective q ∧
      ‖u.val‖ = 1 ∧ ‖v.val‖ = 1 ∧
      (∀ t : I, 0 < t.val → t.val < 1 → ‖(p t).val‖ < 1) ∧
      (∀ t : I, 0 < t.val → t.val < 1 → ‖(q t).val‖ < 1) ∧
      (∀ t : I, (D.e (p t)).val = a t) ∧ ∀ t : I, (D.e (q t)).val = h (a t) := by
  have xD : x ∈ D.A := D.closed.closure_subset hx.1
  have yD : y ∈ D.A := D.closed.closure_subset hy.1
  have aD (t : I) : a t ∈ D.A := by
    rcases t.property.1.eq_or_lt with l|l
    · rw [show t = 0 from Subtype.ext l.symm,a.source]
      exact xD
    · rcases t.property.2.eq_or_lt with r|r
      · rw [show t = 1 from Subtype.ext r,a.target]
        exact yD
      · exact interior_subset (inside t l r)
  let u := D.e.symm ⟨x,xD⟩
  let v := D.e.symm ⟨y,yD⟩
  let p : Path u v := {
    toFun := fun t => D.e.symm ⟨a t,aD t⟩
    continuous_toFun := D.e.symm.continuous.comp (a.continuous.subtype_mk _)
    source' := congrArg D.e.symm (Subtype.ext a.source)
    target' := congrArg D.e.symm (Subtype.ext a.target) }
  let q : Path u v := {
    toFun := fun t => D.e.symm ⟨h (a t),maps t⟩
    continuous_toFun := D.e.symm.continuous.comp ((h.continuous.comp a.continuous).subtype_mk _)
    source' := congrArg D.e.symm (Subtype.ext ((congrArg h a.source).trans fixx))
    target' := congrArg D.e.symm (Subtype.ext ((congrArg h a.target).trans fixy)) }
  have ep (t : I) : (D.e (p t)).val = a t := congrArg Subtype.val (D.e.apply_symm_apply _)
  have eq (t : I) : (D.e (q t)).val = h (a t) := congrArg Subtype.val (D.e.apply_symm_apply _)
  refine ⟨u,v,p,q,?_,?_,?_,?_,?_,?_,ep,eq⟩
  · intro s t e
    exact ia (by rw [← ep s,← ep t,e])
  · intro s t e
    exact ia (h.injective (by rw [← eq s,← eq t,e]))
  · apply (D.boundary u).mp
    rw [show D.e u = ⟨x,xD⟩ from D.e.apply_symm_apply _]
    exact hx
  · apply (D.boundary v).mp
    rw [show D.e v = ⟨y,yD⟩ from D.e.apply_symm_apply _]
    exact hy
  · intro t ht ht'
    exact (D.interior_iff _).mp (by rw [ep]; exact inside t ht ht')
  · intro t ht ht'
    exact (D.interior_iff _).mp (by rw [eq]; exact inside' t ht ht')

/-- Compact-open control simultaneously for all prescribed edge disks.
Local end-piece fixation is a geometric input, not a condition silently
deduced from fixing only the vertices. -/
theorem finite_edge_corridor_neighborhood {ι : Type} [Finite ι]
    (D : ι → IsotopyCell S) (x y : ι → S) (a : ∀ i, Path (x i) (y i))
    (hx : ∀ i, x i ∈ frontier (D i).A) (hy : ∀ i, y i ∈ frontier (D i).A)
    (inside : ∀ i (t : I), 0 < t.val → t.val < 1 → a i t ∈ interior (D i).A)
    (δ : ι → ℝ) (dp : ∀ i, 0 < δ i) :
    ∀ᶠ f : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ i, (∀ z ∈ edgeEndPieces (a i) (δ i), f z = z) →
      (∀ t : I, f (a i t) ∈ (D i).A) ∧
      ∀ t : I, 0 < t.val → t.val < 1 → f (a i t) ∈ interior (D i).A :=
  eventually_all.mpr fun i => edge_corridor_neighborhood (D i) (a i) (hx i) (hy i) (inside i) (dp i)

end Surface.Disk
end
