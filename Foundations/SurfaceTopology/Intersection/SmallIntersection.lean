/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Curves.DisjointBaer
public import Foundations.SurfaceTopology.Separation.SideIntersection
public import Foundations.SurfaceTopology.Separation.TwoCrossings

@[expose] public section
open HyperbolicSurface.Representatives Surface.Annulus Surface.Bigon Surface.Isotopy Surface.Separation Surface.Curves
/-! # Freely homotopic Jordan curves with at most two meetings

The four test marks detect the side partition. When each matching
intersection of sides is connected, all labels can be clustered there.
For at most two meetings this connectivity follows by cutting the
parameter circle and applying Jordan–Schönflies near the boundary.
No transversality hypothesis is needed.
-/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Intersection
open Pants
variable {C D P : Set Y} {f g : ℝ → Y}

private theorem other_mark (ec : EssentialCurve P C) {p : Y} (hp : p ∈ P) :
    ∃ q ∈ P, q ∉ side C p := by
  obtain ⟨q,⟨hq,sep⟩,_⟩ := cluster_size ec hp
  exact ⟨q,hq,sep⟩

/-- If the first curve misses one open side of the second, tangencies
and shared arcs on the boundary cause no problem. -/
theorem _root_.Surface.Curves.Free.isotopic_of_missed_side (h : Free P f g) (hf : Simple f) (hg : Simple g)
    (fin : P.Finite) (ef : EssentialCurve P (range f)) {x : Y} (hx : x ∈ (range g)ᶜ)
    (miss : Disjoint (range f) (side (range g) x)) :
    CurveIsotopic P (range f) (range g) := by
  have eg := h.essential ⟨Homeomorph.refl _⟩ fin hf hg ef
  obtain ⟨p,hp,_,_,_,px,_⟩ := eg.2.2 x hx
  rw [show side (range g) x = side (range g) p from connectedComponentIn_eq px] at miss
  obtain ⟨q,hq,sep⟩ := other_mark ef hp
  have sub : side (range g) p ⊆ side (range f) p :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (away eg hp)) (disjoint_right.mp miss)
  have dis : Disjoint (side (range g) p) (side (range f) q) :=
    disjoint_left.mpr fun _ m n => sep ((same n (sub m)) ▸ mem_connectedComponentIn (away ef hq))
  have clear : Disjoint (side (range f) q) (range g) := by
    refine disjoint_left.mpr fun z zq zg => ?_
    have cl := (side_local_connected hg.circle (away eg hp) isOpen_univ
      (show z ∈ range g ∩ univ from ⟨zg,trivial⟩)).1
    obtain ⟨w,hw,hw'⟩ := mem_closure_iff.mp cl _ (open_side ef q) zq
    exact disjoint_left.mp dis hw'.1 hw
  have cov : P ⊆ side (range g) p ∪ side (range f) q := by
    intro z hz
    by_cases m : z ∈ side (range f) p
    · exact Or.inl ((h.side_iff hf hg hp hz).mp m)
    exact Or.inr (two_of_circle ef.1 (away ef hp) (away ef hq) (away ef hz) sep m)
  have out : OuterSides P (range g) (range f) p q :=
    ⟨hp,hq,dis,miss.symm,clear,cov⟩
  exact (out.isotopic fin eg ef).symm

/-- A shared connected region for each block of the marked partition
is enough, regardless of the intersection count. -/
theorem _root_.Surface.Curves.Free.isotopic_of_connected_sides (h : Free P f g) (hf : Simple f) (hg : Simple g)
    (fin : P.Finite) (ef : EssentialCurve P (range f))
    (conn : ∀ p ∈ P, IsPreconnected (side (range f) p ∩ side (range g) p)) :
    CurveIsotopic P (range f) (range g) := by
  have eg := h.essential ⟨Homeomorph.refl _⟩ fin hf hg ef
  obtain ⟨x,hx,_,_,_⟩ := separation_of_sphere (Homeomorph.refl _) P (range f) ef.1 ef.2.1
  obtain ⟨p,hp,_⟩ := ef.2.2 x hx
  obtain ⟨q,hq,sep⟩ := other_mark ef hp
  let B (z : Y) := side (range f) z ∩ side (range g) z
  have mem (z) (hz : z ∈ P) : z ∈ B z :=
    ⟨mem_connectedComponentIn (away ef hz),mem_connectedComponentIn (away eg hz)⟩
  have op (z) : IsOpen (B z) := (open_side ef z).inter (open_side eg z)
  have dis : Disjoint (B p) (B q) := disjoint_left.mpr fun _ m n =>
    sep ((same n.1 m.1) ▸ (mem q hq).1)
  have cov : P ⊆ B p ∪ B q := by
    intro z hz
    by_cases m : z ∈ side (range f) p
    · exact Or.inl ⟨m,(h.side_iff hf hg hp hz).mp m⟩
    have s := two_of_circle ef.1 (away ef hp) (away ef hq) (away ef hz) sep m
    exact Or.inr ⟨s,(h.side_iff hf hg hq hz).mp s⟩
  have clear : range f ∪ range g ⊆ (B p ∪ B q)ᶜ := by
    rintro z (zf|zg) (l|r)
    · exact side_sub _ _ l.1 zf
    · exact side_sub _ _ r.1 zf
    · exact side_sub _ _ l.2 zg
    · exact side_sub _ _ r.2 zg
  have ne : p ≠ q := fun e => disjoint_left.mp dis (mem p hp) (e.symm ▸ mem q hq)
  exact promote_in_regions fin ef (op p) (conn p hp) (op q) (conn q hq)
    dis cov clear hp hq (mem p hp) (mem q hq) (round_pair_isotopic ne
      (round_sphere_poles hf.circle (away ef hp) (away ef hq) sep)
      (round_sphere_poles hg.circle (away eg hp) (away eg hq) (mt (h.side_iff hf hg hp hq).mpr sep)))

/-- Includes arbitrary tangencies. -/
theorem _root_.Surface.Curves.Free.isotopic_of_at_most_two (h : Free P f g) (hf : Simple f) (hg : Simple g)
    (fin : P.Finite) (ef : EssentialCurve P (range f))
    (fi : (range f ∩ range g).Finite) (two : (range f ∩ range g).ncard ≤ 2) :
    CurveIsotopic P (range f) (range g) := by
  by_cases both : ∀ z ∈ (range g)ᶜ, (range f ∩ side (range g) z).Nonempty
  · apply h.isotopic_of_connected_sides hf hg fin ef
    intro p hp
    have eg := h.essential ⟨Homeomorph.refl _⟩ fin hf hg ef
    exact side_intersection_connected hf.circle (away ef hp)
      (open_side eg p) isPreconnected_connectedComponentIn
      (connected_arc_of_two hf.circle hg.circle fi two both p (away eg hp))
  push Not at both
  obtain ⟨x,hx,miss⟩ := both
  exact h.isotopic_of_missed_side hf hg fin ef hx
    (Set.disjoint_iff_inter_eq_empty.mpr miss)

end Surface.Intersection
end
