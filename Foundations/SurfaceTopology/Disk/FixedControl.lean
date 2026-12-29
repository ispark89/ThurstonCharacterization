/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.RelativeIsotopyBridge
public import Foundations.SurfaceTopology.Disk.ControlledVertexCorrection
@[expose] public section
open Set Function Topology Filter Surface
noncomputable section
namespace Surface.Disk
variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace Plane S] {P : Set S}

def SmallCorrection (P A B : Set S) : Prop :=
  ∀ N : Set C(S,S), N ∈ 𝓝 (Homeomorph.refl S).toContinuousMap →
    ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ h : S ≃ₜ S, h.toContinuousMap = g → (∀ x ∈ P, h x = x) →
      ∃ k : S ≃ₜ S, SurfaceIsotopicRel h.toContinuousMap k.toContinuousMap P ∧
        (∀ x ∈ P, k x = x) ∧ (∀ x ∈ B, k x = x) ∧
        (∀ x ∉ A, h x = x → k x = x) ∧ k.toContinuousMap ∈ N

omit [T2Space S] [CompactSpace S] [ChartedSpace Plane S] in
theorem simultaneous_small_correction {ι : Type} (A B : ι → Set S)
    (sep : ∀ i j, i ≠ j → Disjoint (A i) (B j))
    (one : ∀ i, SmallCorrection P (A i) (B i)) (F : Finset ι) :
    SmallCorrection P (⋃ i ∈ F, A i) (⋃ i ∈ F, B i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro N nh
    filter_upwards [nh] with g hg h he hp
    subst g
    exact ⟨h,⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => h.isHomeomorph⟩,
      hp,by simp,fun _ _ e => e,hg⟩
  | @insert i F hi ih =>
    intro N nh
    have ev := one i N nh
    filter_upwards [ih _ ev] with g hg h he hp
    obtain ⟨k,hk,kp,kf,ko,km⟩ := hg h he hp
    obtain ⟨l,kl,lp,lf,lo,lm⟩ := km k rfl kp
    refine ⟨l,hk.trans kl,lp,?_,?_,lm⟩
    · intro x hx
      obtain ⟨j,hj,hb⟩ := mem_iUnion₂.mp hx
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact lf x hb
      · exact lo x (fun ha => disjoint_left.mp (sep i j (fun e => hi (e.symm ▸ hj))) ha hb)
          (kf x (mem_iUnion₂.mpr ⟨j,hj,hb⟩))
    · intro x hx e
      apply lo x (fun ha => hx (mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self _ _,ha⟩))
      apply ko x _ e
      intro ha
      obtain ⟨j,hj,hx'⟩ := mem_iUnion₂.mp ha
      exact hx (mem_iUnion₂.mpr ⟨j,Finset.mem_insert_of_mem hj,hx'⟩)
theorem identity_isotopy_neighborhood_of_single_disk_control {ι : Type} [Finite ι]
    (D : ι → IsotopyCell S)
    (cover : ∀ x : S, ∃ i, x ∈ (D i).A)
    (overlap : ∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A)
    (cellmark : ∀ i (z : (D i).A), z.val ∈ P →
      z.val ∈ frontier (D i).A ∨ (D i).e.symm z = diskCenter)
    (fin : P.Finite)
    (K : IncidentSkeleton (⋃ i, frontier (D i).A))
    (markV : P ∩ (⋃ i, frontier (D i).A) ⊆ K.V)
    (strip : K.HasEdgeStrips)
    (localControl : ∀ O B : IsotopyCell S, B.A ⊆ interior O.A →
      (O.e diskCenter).val ∈ interior B.A →
      (∀ z : O.A, z.val ∈ P → O.e.symm z = diskCenter) →
      SmallCorrection P O.A B.A) :
    Surface.Isotopy.IdentityIsotopyNeighborhood S P := by
  classical
  let := K.finiteV.fintype
  obtain ⟨O,B,dis,_,inc,center,marks,_⟩ := nested_vertex_disks fin K.finiteV
    (Q := ∅) isClosed_empty (by simp)
  apply identity_isotopy_neighborhood_of_fixed_vertex_control D cover overlap cellmark fin K
    markV strip B (fun i => (inc i).1)
  intro N nh
  have all := simultaneous_small_correction (fun i => (O i).A) (fun i => (B i).A)
    (fun i j ne => (dis i j ne).mono_right ((inc j).2.trans interior_subset))
    (fun i => localControl (O i) (B i) (inc i).2
      ((center i).symm ▸ (inc i).1) (marks i)) Finset.univ N nh
  filter_upwards [all] with g hg h he hp
  obtain ⟨k,ki,kp,kf,_,kn⟩ := hg h he hp
  exact ⟨k,ki,kp,fun i x hx => kf x (mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hx⟩),kn⟩

omit [CompactSpace S] [ChartedSpace Plane S] in
/-- Only the open annular transition requires estimates. -/
theorem smallCorrection_of_annular_tests (O B : IsotopyCell S)
    (cin : (O.e diskCenter).val ∈ B.A)
    (marks : ∀ z : O.A, z.val ∈ P → O.e.symm z = diskCenter)
    (ext : ∀ (J : Type) [Finite J] (C U : J → Set S),
      (∀ j, IsCompact (C j)) → (∀ j, IsOpen (U j)) → (∀ j, C j ⊆ U j) →
      ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
        ∀ h : S ≃ₜ S, h.toContinuousMap = g →
        ∃ (inc : MapsTo h B.A O.A) (f : UnitDisk ≃ₜ UnitDisk),
          (∀ z : UnitDisk, ‖z.val‖ = 1 → f z = z) ∧
          (∀ x (hx : x ∈ B.A), (O.e (f (O.e.symm ⟨h x,inc hx⟩))).val = x) ∧
          ∀ j x, x ∈ C j → x ∉ B.A → ∀ hx : h x ∈ interior O.A,
            (O.e (f (O.e.symm ⟨h x,interior_subset hx⟩))).val ∈ U j) :
    SmallCorrection P O.A B.A := by
  intro N nh
  obtain ⟨T,tf,ht,tn⟩ := ContinuousMap.mem_nhds_iff.mp nh
  let := tf.fintype
  let D (j : T) := j.val.1
  let U (j : T) := j.val.2
  have dc (j : T) : IsCompact (D j) := (ht _ _ j.property).1
  have uo (j : T) : IsOpen (U j) := (ht _ _ j.property).2.1
  have du (j : T) : D j ⊆ U j := (ht _ _ j.property).2.2
  have close : ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ j, MapsTo g (D j) (U j) :=
    eventually_all.mpr fun j => ContinuousMap.eventually_mapsTo (dc j) (uo j) (du j)
  filter_upwards [ext T D U dc uo du,close] with g ge gc h he hp
  subst g
  obtain ⟨inc,f,ff,fc,guard⟩ := ge h rfl
  have cf (p : (O.e diskCenter).val ∈ P) : f diskCenter = diskCenter := by
    have e := fc _ cin
    rw [show (⟨_,inc cin⟩ : O.A) = O.e diskCenter from Subtype.ext (hp _ p),
      O.e.symm_apply_apply] at e
    exact O.e.injective (Subtype.ext e)
  obtain ⟨u,iso,key,off⟩ := disk_supported_isotopy_relative (P := P) O.e
    (fun z => (O.boundary z).mp) f ff (fun z hz => Or.inr (marks z hz)) cf
  have eq (x : S) (a : h x ∈ O.A) :
      u (h x) = (O.e (f (O.e.symm ⟨h x,a⟩))).val := by
    simpa using key (O.e.symm ⟨h x,a⟩)
  have fix (x : S) (a : x ∈ B.A) : u (h x) = x := (eq x (inc a)).trans (fc x a)
  refine ⟨h.trans u,iso.precomposeHomeo h (fun x hx => (hp x hx).symm ▸ hx),?_,fix,?_,?_⟩
  · intro x hx
    obtain ⟨H,_⟩ := iso
    exact (congrArg u (hp x hx)).trans ((H.apply_one x).symm.trans (H.eq_fst 1 hx))
  · intro x hx e
    exact (congrArg u e).trans (off x hx)
  apply tn
  intro A W hw x hx
  let j : T := ⟨(A,W),hw⟩
  change u (h x) ∈ U j
  by_cases b : x ∈ B.A
  · rw [fix x b]; exact du j hx
  by_cases a : h x ∈ interior O.A
  · rw [eq x (interior_subset a)]; exact guard j x hx b a
  by_cases m : h x ∈ O.A
  · let z := O.e.symm ⟨h x,m⟩
    have bd : (O.e z).val ∈ frontier O.A := by
      simpa [z,frontier,O.closed.closure_eq] using And.intro m a
    rw [eq x m,ff z ((O.boundary z).mp bd)]
    simpa [z] using (show h x ∈ U j from gc j hx)
  rw [off _ m]
  exact gc j hx

end Surface.Disk
end
