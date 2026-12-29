/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.AnnulusConstruction
public import Foundations.SurfaceTopology.Separation.SphereSchoenflies
public import Foundations.SurfaceTopology.Disk.SquareDisk

@[expose] public section
open Surface.Disk
/-! # The four boundary arcs of a rectangle -/
open Set Function Surface Thurston Thurston.Sphere Topology Filter
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Curves
open Pants
variable {C D P N U V : Set Y} {f : ℝ → Y} {α β : I → Y} {p : Y}

def rectangleEdges (a b c d : I → Y) (z : I × I) : Y :=
  if z.1 = 0 then a z.2 else if z.1 = 1 then b z.2 else if z.2 = 0 then c z.1 else d z.1


theorem rectangle_edges {a b c d : I → Y}
    (ca : Continuous a) (cb : Continuous b) (cc : Continuous c) (cd : Continuous d)
    (ia : Injective a) (ib : Injective b) (ic : Injective c) (id' : Injective d)
    (c0 : c 0 = a 0) (c1 : c 1 = b 0) (d0 : d 0 = a 1) (d1 : d 1 = b 1)
    (ab : Disjoint (range a) (range b)) (dc : Disjoint (range c) (range d))
    (lo : ∀ t, a t ∈ range c ∪ range d → t = 0 ∨ t = 1)
    (hi : ∀ t, b t ∈ range c ∪ range d → t = 0 ∨ t = 1) :
    let w := rectangleEdges a b c d
    ContinuousOn w squareBoundary ∧ InjOn w squareBoundary ∧
      w '' squareBoundary = (range a ∪ range b) ∪ (range c ∪ range d) ∧
      (∀ t, w (0,t) = a t) ∧ (∀ t, w (1,t) = b t) ∧
      (∀ t, w (t,0) = c t) ∧ (∀ t, w (t,1) = d t) := by
  let w := rectangleEdges a b c d
  have l (t : I) : w (0,t) = a t := by simp [w,rectangleEdges]
  have r (t : I) : w (1,t) = b t := by simp [w,rectangleEdges]
  have s (t : I) : w (t,0) = c t := by
    by_cases e : t = 0
    · rw [e,l,c0]
    by_cases f : t = 1
    · rw [f,r,c1]
    simp [w,rectangleEdges,e,f]
  have n (t : I) : w (t,1) = d t := by
    by_cases e : t = 0
    · rw [e,l,d0]
    by_cases f : t = 1
    · rw [f,r,d1]
    simp [w,rectangleEdges,e,f]
  have ver {x y i j : I} (a1 : x = 0 ∨ x = 1) (b1 : i = 0 ∨ i = 1)
      (e : w (x,y) = w (i,j)) : (x,y) = (i,j) := by
    rcases a1 with rfl|rfl <;> rcases b1 with rfl|rfl
    · rw [l,l] at e; rw [ia e]
    · rw [l,r] at e; exact (disjoint_left.mp ab (mem_range_self y) ⟨j,e.symm⟩).elim
    · rw [r,l] at e; exact (disjoint_left.mp ab (mem_range_self j) ⟨y,e⟩).elim
    · rw [r,r] at e; rw [ib e]
  have hor {x y i j : I} (a1 : y = 0 ∨ y = 1) (b1 : j = 0 ∨ j = 1)
      (e : w (x,y) = w (i,j)) : (x,y) = (i,j) := by
    rcases a1 with rfl|rfl <;> rcases b1 with rfl|rfl
    · rw [s,s] at e; rw [ic e]
    · rw [s,n] at e; exact (disjoint_left.mp dc (mem_range_self x) ⟨i,e.symm⟩).elim
    · rw [n,s] at e; exact (disjoint_left.mp dc (mem_range_self i) ⟨x,e⟩).elim
    · rw [n,n] at e; rw [id' e]
  have mix {x y i j : I} (a1 : x = 0 ∨ x = 1) (b1 : j = 0 ∨ j = 1)
      (e : w (x,y) = w (i,j)) : (x,y) = (i,j) := by
    have m : w (x,y) ∈ range c ∪ range d := by
      rw [e]
      rcases b1 with rfl|rfl
      · rw [s]; exact Or.inl (mem_range_self _)
      · rw [n]; exact Or.inr (mem_range_self _)
    refine hor ?_ b1 e
    rcases a1 with rfl|rfl
    · rw [l] at m; exact lo _ m
    · rw [r] at m; exact hi _ m
  refine ⟨?_,?_,?_,l,r,s,n⟩
  · have ol (x : I) : IsClosed {z : I × I | z.1 = x} :=
      isClosed_eq continuous_fst continuous_const
    have ot (x : I) : IsClosed {z : I × I | z.2 = x} :=
      isClosed_eq continuous_snd continuous_const
    have cl : ContinuousOn w {z | z.1 = 0} :=
      (ca.comp continuous_snd).continuousOn.congr (by
        rintro ⟨x,y⟩ (h : x = 0); subst x; exact l _)
    have cr : ContinuousOn w {z | z.1 = 1} :=
      (cb.comp continuous_snd).continuousOn.congr (by
        rintro ⟨x,y⟩ (h : x = 1); subst x; exact r _)
    have cs : ContinuousOn w {z | z.2 = 0} :=
      (cc.comp continuous_fst).continuousOn.congr (by
        rintro ⟨x,y⟩ (h : y = 0); subst y; exact s _)
    have cn : ContinuousOn w {z | z.2 = 1} :=
      (cd.comp continuous_fst).continuousOn.congr (by
        rintro ⟨x,y⟩ (h : y = 1); subst y; exact n _)
    exact cl.union_of_isClosed (cr.union_of_isClosed (cs.union_of_isClosed cn (ot 0) (ot 1))
      (ol 1) ((ot 0).union (ot 1))) (ol 0) ((ol 1).union ((ot 0).union (ot 1)))
  · rintro ⟨x,y⟩ h ⟨i,j⟩ m e
    change x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1 at h
    change i = 0 ∨ i = 1 ∨ j = 0 ∨ j = 1 at m
    rcases or_assoc.mpr h with h|h <;> rcases or_assoc.mpr m with m|m
    · exact ver h m e
    · exact mix h m e
    · exact (mix m h e.symm).symm
    · exact hor h m e
  · ext z
    constructor
    · rintro ⟨⟨x,y⟩,h,rfl⟩
      change x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1 at h
      rcases h with rfl|rfl|rfl|rfl
      · exact Or.inl (Or.inl ⟨y,(l y).symm⟩)
      · exact Or.inl (Or.inr ⟨y,(r y).symm⟩)
      · exact Or.inr (Or.inl ⟨x,(s x).symm⟩)
      · exact Or.inr (Or.inr ⟨x,(n x).symm⟩)
    · rintro ((⟨t,rfl⟩|⟨t,rfl⟩)|(⟨t,rfl⟩|⟨t,rfl⟩))
      · exact ⟨(0,t),Or.inl rfl,l t⟩
      · exact ⟨(1,t),Or.inr (Or.inl rfl),r t⟩
      · exact ⟨(t,0),Or.inr (Or.inr (Or.inl rfl)),s t⟩
      · exact ⟨(t,1),Or.inr (Or.inr (Or.inr rfl)),n t⟩

end Surface.Curves
end
