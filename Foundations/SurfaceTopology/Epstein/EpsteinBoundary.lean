/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinJoin
public import Foundations.SurfaceTopology.Epstein.EpsteinParity
@[expose] public section
open Surface.Annulus
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S]
namespace Cut
variable (D : Cut S)

omit [T2Space S] in
theorem to_core (i : Bool) : ∃ H : Cut S, H.level 0 = D.level (if i then 1 else 0) ∧
    H.level 1 = D.level mid ∧ range H.b ⊆ range D.b := by
  let t (s : I) : I := if i then ⟨1-s.val/2,by constructor <;> linarith [s.property.1,s.property.2]⟩
    else half s
  have ct : Continuous t := by cases i <;> simp [t,half] <;> fun_prop
  have it : Injective t := by
    cases i
    · exact half_inj
    · intro x y e
      have h : 1-x.val/2 = 1-y.val/2 := congrArg Subtype.val e
      exact Subtype.ext (by linarith)
  have a : t 0 = (if i then 1 else 0) := by cases i <;> apply Subtype.ext <;> norm_num [t,half]
  have b : t 1 = mid := by cases i <;> apply Subtype.ext <;> norm_num [t,half,mid]
  let H : Cut S := ⟨⟨fun p => D.b (p.1,t p.2),D.b.continuous.comp
    (continuous_fst.prodMk (ct.comp continuous_snd))⟩,fun x y h => by
    have e : (x.1,t x.2) = (y.1,t y.2) := D.inj h
    exact Prod.ext (Prod.mk.inj e).1 (it (Prod.mk.inj e).2)⟩
  exact ⟨H,congrArg D.level a,congrArg D.level b,by rintro _ ⟨x,rfl⟩; exact mem_range_self _⟩

theorem exact_boundary (A : Cut S) {f g : ℝ → S} (core : D.level mid = range f)
    (outer : A.level 0 = range g) (i : Bool)
    (edge : A.level 1 = D.level (if i then 1 else 0))
    (off : range A.b ∩ range D.b ⊆ A.level 1) :
    ∃ (B : Set S) (e : Circle × I ≃ₜ B), annulusLevel e 0 = range g ∧
      annulusLevel e 1 = range f ∧ B ⊆ range A.b ∪ range D.b := by
  obtain ⟨H,l,r,sub⟩ := D.to_core i
  obtain ⟨F,a,b,_,img⟩ := A.join H (edge.trans l.symm)
    (fun _ h => off ⟨h.1,sub h.2⟩)
  exact ⟨range F.b,(F.b.continuous.isClosedEmbedding F.inj).isEmbedding.toHomeomorph,
    a.trans outer,b.trans (r.trans core),img ▸ union_subset_union_right _ sub⟩

open ModTwo
omit [T2Space S] in
theorem exclude_double {f g : ℝ → S} (hg : Simple g) (free : Free ∅ f g)
    (out : Disjoint (range D.b) (range g))
    (fill : D.DoubleCap out → ∃ T, Pants D T g)
    (detect : Joined (D.incl (D.edge false 1)) (D.incl (D.edge true 1)) →
      ∃ c : Cocycle S, c.eval (loop f) = 1) : ¬ D.DoubleCap out := by
  intro h
  obtain ⟨T,t⟩ := fill h
  obtain ⟨c,e⟩ := detect h.1
  exact obstruction hg free t c e
end Cut
end Surface.Epstein
end
open Surface.Epstein
#print axioms Cut.exact_boundary
#print axioms Cut.exclude_double
