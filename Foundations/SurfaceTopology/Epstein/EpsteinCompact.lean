/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Curves.EssentialHomotopy

/-!
# Compact support for contracting a simple closed curve

The image of the homotopy square contains the entire real-parametrized
loop by periodicity. It is enough to have a planar chart on that image.
-/

@[expose] public section
open Set Function Topology
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

theorem simple_null {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    {u : ℝ → X} (hu : Simple u) : Move ∅ u (fun _ => u 0) := by
  let p : Path (u 0) (u 0) :=
    ⟨⟨fun s => u s.val,hu.cont.comp continuous_subtypeVal⟩,rfl,hu.period.eq⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl _)
  exact ⟨H.toContinuousMap,fun _ => notMem_empty _,
    fun t => (H.source t).trans (H.target t).symm,fun s => H.apply_zero s,fun s => H.apply_one s⟩

theorem compact_filling {X : Type} [TopologicalSpace X] {u : ℝ → X} (hu : Simple u)
    {x : X} (h : Move ∅ u (fun _ => x)) :
    ∃ K : Set X, IsCompact K ∧ ∃ v : ℝ → K, Simple v ∧ (Subtype.val ∘ v = u) ∧
      ∃ y : K, Move ∅ v (fun _ => y) := by
  obtain ⟨H,_,loop,start,finish⟩ := h
  let K := range H
  have mem (t : ℝ) : u t ∈ K := by
    obtain ⟨s,hs⟩ := covers_I hu.period t
    exact ⟨(0,s),(start s).trans hs⟩
  let v : ℝ → K := fun t => ⟨u t,mem t⟩
  have hv : Simple v :=
    ⟨hu.cont.subtype_mk _,fun t => Subtype.ext (hu.period t),
      fun s t e => hu.inj s t (congrArg Subtype.val e)⟩
  let y : K := ⟨x,⟨(1,0),finish 0⟩⟩
  let G : C(I × I,K) := ⟨fun z => ⟨H z,mem_range_self z⟩,H.continuous.subtype_mk _⟩
  exact ⟨K,isCompact_range H.continuous,v,hv,rfl,y,G,fun _ => notMem_empty _,
    fun t => Subtype.ext (loop t),fun s => Subtype.ext (start s),fun s => Subtype.ext (finish s)⟩

end Surface.Epstein
end
open Surface.Epstein
#print axioms simple_null
#print axioms compact_filling
