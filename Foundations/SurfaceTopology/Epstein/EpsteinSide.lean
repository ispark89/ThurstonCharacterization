/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinCompactSide

/-!
# The compact subsurface in Epstein's disk argument

All sets are taken in the original surface. The two complementary
domains have a common frontier, so either closure is a region with
exactly that frontier. The bicollar restricts to a collar on either
side. A two-sided curve in the interior of *any* subset of a simply
connected surface disconnects the subset.
-/
@[expose] public section
open Surface.Annulus Surface.Disk
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] {N C T : Set S}

/-- A two-sided nonseparating circle in the interior of a region. -/
def NonseparatingIn (N T : Set S) : Prop :=
  T ⊆ interior N ∧ Bicollar T ∧ IsPreconnected (N \ T)

/-- A compact side of a two-sided circle in a surface. -/
structure CompactSide (N C : Set S) : Prop where
  compact : IsCompact N
  connected : IsConnected N
  interior_connected : IsConnected (interior N)
  exterior_connected : IsConnected Nᶜ
  frontier_eq : frontier N = C
  collar : Bicollar C

variable [T2Space S] [ChartedSpace Plane S]

theorem no_nonseparating_in [SimplyConnectedSpace S] : ¬ NonseparatingIn N T := by
  rintro ⟨sub,b,conn⟩
  obtain ⟨D,core,off⟩ := Cut.exists_avoiding b isOpen_interior.isClosed_compl
    (disjoint_compl_right.mono_left sub)
  have inside : range D.b ⊆ N := by
    intro x hx
    exact interior_subset (not_not.mp (disjoint_left.mp off hx))
  have mem (i) : (D.edge i 1).val ∈ N \ T := by
    rw [← core]
    exact ⟨inside (mem_range_self _),(D.incl (D.edge i 1)).property⟩
  obtain ⟨H,h,hit⟩ := D.height_of_simplyConnected
  have mid : Real.pi ∈ Icc (H (D.edge false 1).val) (H (D.edge true 1).val) := by
    change Real.pi ∈ Icc (H (D.b (1,0))) (H (D.b (1,1)))
    rw [h,h]
    change Real.pi ∈ Icc (2*Real.pi*0) (2*Real.pi*1)
    constructor <;> linarith [Real.pi_pos]
  obtain ⟨x,hx,e⟩ := conn.intermediate_value (mem false) (mem true) H.continuous.continuousOn mid
  exact hx.2 (core.subset (hit e))

omit [T2Space S] [ChartedSpace Plane S] in
private theorem closure_side {A B : Set S} (d : Disjoint A B)
    (parts : A ∪ B = Cᶜ) (fr : frontier A = C) : closure A = Bᶜ := by
  rw [closure_eq_self_union_frontier,fr]
  ext x
  constructor
  · rintro (a | c) b
    · exact disjoint_left.mp d a b
    · exact parts.subset (Or.inr b) c
  · intro n
    by_cases m : x ∈ C
    · exact Or.inr m
    exact Or.inl ((parts.symm.subset m).resolve_right n)

omit [T2Space S] [ChartedSpace Plane S] in
private theorem mk_side {A B : Set S} (b : Bicollar C) (ca : IsConnected A)
    (cb : IsConnected B) (d : Disjoint A B) (parts : A ∪ B = Cᶜ)
    (fa : frontier A = C) (fb : frontier B = C) (k : IsCompact (closure A)) :
    CompactSide (closure A) C := by
  have a := closure_side d parts fa
  have v := closure_side d.symm ((union_comm B A).trans parts) fb
  refine ⟨k,ca.closure,?_,?_,?_,b⟩
  · rwa [a,interior_compl,v,compl_compl]
  · rwa [a,compl_compl]
  · rwa [a,frontier_compl]

theorem compact_side [SimplyConnectedSpace S] (b : Bicollar C) :
    ∃ N, CompactSide N C := by
  obtain ⟨D,core,_⟩ := Cut.exists_avoiding b isClosed_empty (disjoint_empty _)
  obtain ⟨A,B,oa,ob,ca,cb,d,parts,a,v,fa,fb⟩ := D.two_sides
  rcases D.compact_alternative oa ob ca cb d parts a v with k|k
  · rw [core] at parts fa fb
    exact ⟨_,mk_side b ca cb d parts fa fb k⟩
  · rw [core] at parts fa fb
    exact ⟨_,mk_side b cb ca d.symm ((union_comm B A).trans parts) fb fa k⟩

theorem CompactSide.bounds_disk (h : CompactSide N C)
    (d : Nonempty (↥N ≃ₜ UnitDisk)) : BoundsDisk C := by
  obtain ⟨e⟩ := d
  let k : C(UnitDisk,S) := ⟨Subtype.val ∘ e.symm,continuous_subtypeVal.comp e.symm.continuous⟩
  have inj : Injective k := Subtype.val_injective.comp e.symm.injective
  have eq : range k = N := by
    change range (Subtype.val ∘ e.symm) = _
    rw [range_comp,e.symm.surjective.range_eq,image_univ,Subtype.range_val]
  exact ⟨k,inj,(disk_frontier inj).symm.trans (eq ▸ h.frontier_eq)⟩

end Surface.Epstein
end
