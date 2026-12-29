/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinAutoChart
public import Foundations.SurfaceTopology.Epstein.EpsteinAutoJoin
public import Foundations.SurfaceTopology.Epstein.EpsteinAutoPush

/-! # Bicollars from two consistently marked local sides -/
@[expose] public section
open Surface.Annulus
open Set Function Topology Surface Thurston Filter
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] {C A B : Set S}


variable {U : Set S} [T2Space S] [ChartedSpace Plane S]

theorem bicollar_of_sides (hc : Jordan C) (o : IsOpen U) (s : C ⊆ U)
    (a : IsOpen A) (b : IsOpen B) (d : Disjoint A B)
    (p : A ∪ B = U \ C) (fa : C ⊆ frontier A) (fb : C ⊆ frontier B) : Bicollar C := by
  refine bicollar_of_patches hc d
    (disjoint_left.mpr (fun _ h k => (p.subset (Or.inr k)).2 h)) ?_ ?_
  · intro x
    obtain ⟨c,src,zero,core⟩ := side_chart hc o s a b d p fa fb x
    exact chart_push c x src zero core
  intro x
  obtain ⟨c,src,zero,core⟩ := side_chart hc o s b a d.symm ((union_comm _ _).trans p) fb fa x
  exact chart_push c x src zero core

theorem bicollar_of_disjoint {f g : ℝ → S} (hf : Simple f) (hg : Simple g)
    (free : Free ∅ f g) (dis : Disjoint (range f) (range g)) : Bicollar (range f) := by
  obtain ⟨U,A,B,o,s,a,b,d,p,fa,fb⟩ := divides_of_disjoint hf hg free dis
  exact bicollar_of_sides hf.circle o s a b d p fa fb

theorem bicollar_free_pair {f g : ℝ → S} (hf : Simple f) (hg : Simple g)
    (free : Free ∅ f g) (dis : Disjoint (range f) (range g)) :
    Bicollar (range f) ∧ Bicollar (range g) :=
  ⟨bicollar_of_disjoint hf hg free dis,
   bicollar_of_disjoint hg hf (free.symm hf.period hg.period) dis.symm⟩

end Surface.Epstein
end
#print axioms Surface.Epstein.bicollar_free_pair

