/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinTent
public import Foundations.SurfaceTopology.Epstein.EpsteinSeparation
public import Foundations.SurfaceTopology.Epstein.EpsteinUnicoherent

/-!
# Compact side of a bicollared curve upstairs

This is a reduction to compact surfaces. Neither an end of the surface
nor a plane model for its universal cover is selected in this argument.
-/
@[expose] public section
open Surface.Bigon
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.Cut
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S] (D : Cut S)

theorem lift_component_connected (x : D.caps.Space) :
    IsConnected (D.caps.q ⁻¹' pathComponent x) :=
  IsCoinducing.isConnected_preimage_of_isClosed D.connected_fiber
    (isQuotientMap_quotient_mk' (s:=D.caps.rel)).isCoinducing (D.clopen_component _).1
    isPathConnected_pathComponent.isConnected

theorem compact_of_side {A B : Set S} (oa : IsOpen A) (ob : IsOpen B)
    (dis : Disjoint A B) (parts : A ∪ B = (D.level mid)ᶜ)
    (k : IsCompact (closure A)) (i : Bool) (m : (D.edge i 1).val ∈ A) :
    CompactSpace (pathComponent (D.cap i)) := by
  let T := pathComponent (D.cap i)
  let P := D.caps.q ⁻¹' T
  let R := (Subtype.val : D.extSet → S) '' P
  have co : IsConnected R :=
    (D.lift_component_connected (D.cap i)).image _ continuous_subtypeVal.continuousOn
  have pm : D.edge i 1 ∈ P := by
    change D.caps.q _ ∈ pathComponent _
    rw [D.cap_eq]; exact mem_pathComponent_self _
  have sub : R ⊆ A ∪ B := by
    rw [parts]
    rintro _ ⟨y,_,rfl⟩; exact (D.incl y).property
  have incl : R ⊆ A := co.isPreconnected.subset_left_of_subset_union oa ob dis sub
    ⟨_,mem_image_of_mem _ pm,m⟩
  have cp : IsClosed P := (D.clopen_component _).1.preimage continuous_quotient_mk'
  have kr : IsCompact R := k.of_isClosed_subset (D.closed_ext.isClosedMap_subtypeVal _ cp)
    (incl.trans subset_closure)
  have kp : IsCompact P := IsEmbedding.subtypeVal.isCompact_iff.mpr kr
  have eq : D.caps.q '' P = T := image_preimage_eq T (fun z => Quotient.exists_rep z)
  apply isCompact_iff_compactSpace.mp
  change IsCompact T
  rw [← eq]; exact kp.image continuous_quotient_mk'

theorem compact_pole [SimplyConnectedSpace S] :
    ∃ i, CompactSpace (pathComponent (D.cap i)) := by
  obtain ⟨A,B,oa,ob,ca,cb,dis,parts,a,b,_,_⟩ := D.two_sides
  let X (t : I) := D.b (1,t)
  have c : Continuous X := D.b.continuous.comp (continuous_const.prodMk continuous_id)
  have sub {K : Set I} (n : mid ∉ K) : X '' K ⊆ A ∪ B := by
    rw [parts]
    rintro _ ⟨t,ht,rfl⟩ ⟨z,e⟩
    exact n ((show t = mid from (congrArg Prod.snd (D.inj e)).symm) ▸ ht)
  rcases D.compact_alternative oa ob ca cb dis parts a b with l|r
  · refine ⟨false,D.compact_of_side oa ob dis parts l false ?_⟩
    have le : BigonModel.west < mid := by norm_num [BigonModel.west,mid]
    exact (isPreconnected_Iio.image X c.continuousOn).subset_left_of_subset_union oa ob dis
      (sub (K:=Iio mid) (lt_irrefl _)) ⟨_,mem_image_of_mem X le,a⟩
      ⟨0,show (0:I) < mid by change (0:ℝ) < 1/2; norm_num,rfl⟩
  · rw [union_comm] at parts
    refine ⟨true,D.compact_of_side ob oa dis.symm parts r true ?_⟩
    have le : mid < BigonModel.east := by norm_num [BigonModel.east,mid]
    exact (isPreconnected_Ioi.image X c.continuousOn).subset_left_of_subset_union ob oa dis.symm
      ((sub (K:=Ioi mid) (lt_irrefl _)).trans (union_comm A B).subset)
      ⟨_,mem_image_of_mem X le,b⟩ ⟨1,show mid < (1:I) by change (1:ℝ)/2 < 1; norm_num,rfl⟩
end Surface.Epstein.Cut
end
