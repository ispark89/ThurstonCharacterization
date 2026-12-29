/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinChart
public import Foundations.SurfaceTopology.Epstein.EpsteinReturn
public import Foundations.SurfaceTopology.Epstein.EpsteinCrossing
public import Foundations.SurfaceTopology.Epstein.EpsteinChain
@[expose] public section
open Surface.Annulus
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S]
open ModTwo
namespace Cut
variable [ChartedSpace Plane S] (D : Cut S)
theorem DoubleCap.transverse {g : ℝ → S} {out : Disjoint (range D.b) (range g)}
    (h : D.DoubleCap out) (hg : Simple g) :
    ∃ L : Path (D.b (1,0)) (D.b (1,0)), Disjoint (range L) (range g) ∧
      (∀ t : I, L (half t) = D.b (1,t)) ∧
      (∀ t : I, L t ∈ D.level mid ↔ t = half mid) := by
  obtain ⟨a,ha⟩ := h.return_path D hg
  let u : Path (D.b (1,0)) (D.b (1,1)) :=
    ⟨⟨fun t => D.b (1,t),D.b.continuous.comp (continuous_const.prodMk continuous_id)⟩,rfl,rfl⟩
  let b : Path (D.b (1,1)) (D.b (1,0)) := a.symm
  have miss (s) : b s ∉ D.level mid ∪ range g := ha (σ s)
  have first (t : I) : (u.trans b) (half t) = D.b (1,t) := by
    rw [Path.trans_apply,dite_eq_left (show (half t).val ≤ 1/2 from
      div_le_div_of_nonneg_right t.property.2 (by norm_num))]
    exact congrArg u (Subtype.ext (show 2*(t.val/2) = t.val by ring))
  refine ⟨u.trans b,?_,first,?_⟩
  · rw [Path.trans_range,disjoint_union_left]
    exact ⟨out.mono_left (by rintro _ ⟨s,rfl⟩; exact mem_range_self (1,s)),
      disjoint_left.mpr (by rintro _ ⟨s,rfl⟩ m; exact miss s (Or.inr m))⟩
  · intro t
    constructor
    · intro m
      rw [Path.trans_apply] at m
      split at m
      · obtain ⟨z,hz⟩ := m
        have eq := congrArg (fun a : Circle × I => a.2.val) (D.inj hz)
        change mid.val = 2*t.val at eq
        exact Subtype.ext (show t.val = mid.val/2 by linarith)
      · exact (miss _ (Or.inl m)).elim
    · rintro rfl
      rw [first]; exact ⟨1,rfl⟩

def Exact (f g : ℝ → S) : Prop :=
  ∃ (W : Set S) (e : Circle × I ≃ₜ W), annulusLevel e 0 = range g ∧
    annulusLevel e 1 = range f

theorem exact_or_double {f g : ℝ → S} (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (level : D.level mid = range f) (out : Disjoint (range D.b) (range g))
    (essential : ¬ BoundsDisk (range g))
    (model : PlaneOrSphere (pathComponent (D.beta out 0))) :
    Exact f g ∨ D.DoubleCap out := by
  rcases D.alternatives hf hg free level out essential model with ⟨i,a⟩|h
  · have cl := (isCompact_iff_compactSpace.mpr hg.circle.some.symm.compactSpace).isClosed
    exact Or.inl (D.exact_of_chart level essential (D.edge_chart cl out i).some a)
  · exact Or.inr h

theorem exact_of_separation {f g : ℝ → S} (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (level : D.level mid = range f) (out : Disjoint (range D.b) (range g))
    (essential : ¬ BoundsDisk (range g))
    (model : PlaneOrSphere (pathComponent (D.beta out 0)))
    (sep : ¬ JoinedIn (range f ∪ range g)ᶜ (D.edge false 1).val (D.edge true 1).val) :
    Exact f g := by
  rw [← level] at sep
  exact (D.exact_or_double hf hg free level out essential model).resolve_right
    (fun h => sep (h.return_path D hg))
end Cut
end Surface.Epstein
end
open Surface.Epstein
#print axioms Cut.DoubleCap.transverse
#print axioms Cut.exact_or_double
#print axioms Cut.exact_of_separation
