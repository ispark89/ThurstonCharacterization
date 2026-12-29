/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinLiftTiles
@[expose] public section
open Surface.Disk
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.ModTwo
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S]

theorem slide (F : Cut S) (A : Tile S) (seam : ∀ t, A (t,0) = A (t,1))
    (sub : ∀ t, A (0,t) ∈ range F.b) :
    ∃ B : Tile S, (∀ t, B (0,t) ∈ F.level mid) ∧ (∀ t, B (1,t) = A (1,t)) ∧
      ∀ t, B (t,0) = B (t,1) := by
  let e := (F.b.continuous.isClosedEmbedding F.inj).isEmbedding.toHomeomorph
  let p (t : I) := e.symm ⟨A (0,t),sub t⟩
  have cp : Continuous p := e.symm.continuous.comp
    ((A.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _)
  have eq : p 0 = p 1 := congrArg e.symm (Subtype.ext (seam 0))
  let u : C(I,S) := ⟨fun t => F.b ((p t).1,mid),F.b.continuous.comp (cp.fst.prodMk continuous_const)⟩
  let v (s : I) : C(I,S) := ⟨fun t => A (s,t),A.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let X : ContinuousMap.Homotopy u (v 0) :=
    { toFun := fun z => F.b ((p z.2).1,Icc.convexComb mid (p z.2).2 z.1)
      continuous_toFun := F.b.continuous.comp (by unfold Icc.convexComb; fun_prop)
      map_zero_left := fun t => by rw [Icc.convexComb_zero]; rfl
      map_one_left := fun t => by
        rw [Icc.convexComb_one]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨A (0,t),sub t⟩) }
  let Y : ContinuousMap.Homotopy (v 0) (v 1) :=
    { toFun := A
      continuous_toFun := A.continuous
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  refine ⟨(X.trans Y).toContinuousMap,fun t => ⟨(p t).1,((X.trans Y).apply_zero t).symm⟩,
    fun t => (X.trans Y).apply_one t,?_⟩
  intro t
  change (X.trans Y) (t,0) = (X.trans Y) (t,1)
  rw [ContinuousMap.Homotopy.trans_apply,ContinuousMap.Homotopy.trans_apply]
  split
  · have xe (s : I) : X (s,0) = X (s,1) := by
      change F.b ((p 0).1,Icc.convexComb mid (p 0).2 s) = F.b ((p 1).1,Icc.convexComb mid (p 1).2 s)
      rw [eq]
    exact xe _
  · exact seam _
end Surface.Epstein.ModTwo
namespace Surface.Epstein.Cut
open Surface.Curves
open ModTwo
variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S] (D : Cut S)

theorem thick_edge (i : Bool) :
    ∃ F : Cut S, F.level mid = D.level (if i then 1 else 0) ∧
      ∀ z, (D.edge i z).val ∈ interior (range F.b) := by
  obtain ⟨E,e,_,meet,_⟩ := D.exterior_band isClosed_empty (disjoint_empty _) i
  let R : Cut S := if i then D else
    ⟨⟨fun z => D.b (z.1,σ z.2),D.b.continuous.comp
      (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))⟩,
      fun _ _ h => by
        have a := D.inj h
        exact Prod.ext (Prod.mk.inj a).1 (unitInterval.symmHomeomorph.injective (Prod.mk.inj a).2)⟩
  have last : R.level 1 = E.level 0 := by
    rw [e]
    cases i
    · change D.level (σ (1:I)) = D.level 0
      rw [unitInterval.symm_one]
    · rfl
  have sub : range R.b ⊆ range D.b := by
    cases i
    · rintro _ ⟨x,rfl⟩; exact mem_range_self (x.1,σ x.2)
    · exact Subset.rfl
  obtain ⟨F,_,_,a,_⟩ := R.join E last (by
    rw [last]; exact fun _ h => meet ⟨h.2,sub h.1⟩)
  have l := a.trans (last.trans e)
  refine ⟨F,l,fun z => ?_⟩
  have m : (D.edge i z).val ∈ F.level mid := by rw [l]; exact ⟨z,rfl⟩
  obtain ⟨x,h⟩ := m
  rw [← h]
  exact surface_annulus_inner (F.b.continuous.isClosedEmbedding F.inj).isEmbedding.toHomeomorph
    x mid (by norm_num [mid]) (by norm_num [mid])

theorem DoubleCap.rim_squares {g : ℝ → S} {out : Disjoint (range D.b) (range g)}
    (h : D.DoubleCap out) (hg : Simple g) :
    ∃ (s : ℝ) (i : Bool), Nonempty
      (Three (fun t => g (s+t.val)) (D.level (if i then 1 else 0)) (D.level (if i then 0 else 1))) := by
  choose F lev near using D.thick_edge
  obtain ⟨s,i,⟨T⟩⟩ := h.three D hg (fun j => interior (range (F j).b)) (fun _ => isOpen_interior) near
  obtain ⟨A,a,b,l⟩ := slide (F i) T.A T.al (fun t => interior_subset (T.a0 t))
  obtain ⟨B,c,d,r⟩ := slide (F (!i)) T.B T.bl (fun t => interior_subset (T.b0 t))
  rw [lev] at a c
  have e : (if (!i) then (1:I) else 0) = (if i then 0 else 1) := by cases i <;> rfl
  rw [e] at c
  exact ⟨s,i,⟨⟨A,B,T.M,a,c,fun t => (b t).trans (T.a1 t),fun t => (d t).trans (T.b1 t),
    l,r,T.bottom,T.top⟩⟩⟩
end Surface.Epstein.Cut
end
#print axioms Surface.Epstein.Cut.DoubleCap.rim_squares
