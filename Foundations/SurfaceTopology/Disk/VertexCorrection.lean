/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.MarkedDiskCover
public import Foundations.SurfaceTopology.Isotopy.Tent

@[expose] public section
open Set Surface Thurston Topology Filter Metric Function
open scoped unitInterval
noncomputable section
namespace Surface.Disk

variable {S : Type} [TopologicalSpace S] [T2Space S] {P : Set S}

/-- Move the center of a marked-free closed disk to any interior point.
A one-point tent gives the disk homeomorphism, and Alexander's trick
gives the relative ambient isotopy. -/
theorem IsotopyCell.move_center (D : IsotopyCell S) (av : Disjoint D.A P)
    {y : D.A} (small : ‖(D.e.symm y).val‖ < 1) :
    ∃ k : S ≃ₜ S, SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap k.toContinuousMap P ∧
      k (D.e diskCenter).val = y.val ∧ ∀ z ∉ D.A, k z = z := by
  let p : Unit → ℂ := fun _ => 0
  let d : Unit → ℂ := fun _ => (D.e.symm y).val
  have sm : Tent.size d < 1 := by simpa [Tent.size,d] using small
  obtain ⟨g,eq⟩ := Tent.invertible p sm
  have fix (z : ℂ) (hz : z ∉ Metric.ball (0:ℂ) 1) : g z = z := by
    rw [eq]
    have h : 1 ≤ ‖z‖ := le_of_not_gt (fun m => hz (mem_ball_zero_iff.mpr m))
    simp [Tent.plane,Tent.tent,p,h]
  have im : g '' UnitDisk = UnitDisk := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      by_contra no
      have e := g.injective (fix (g w) (fun h => no (ball_subset_closedBall h)))
      exact no (e.symm ▸ hw)
    · intro hz
      refine ⟨g.symm z,?_,g.apply_symm_apply _⟩
      by_contra no
      have e := fix (g.symm z) (fun h => no (ball_subset_closedBall h))
      rw [g.apply_symm_apply] at e
      exact no (e ▸ hz)
  let f : UnitDisk ≃ₜ UnitDisk := (g.image UnitDisk).trans (Homeomorph.setCongr im)
  have edge (z : UnitDisk) (hz : ‖z.val‖ = 1) : f z = z := by
    apply Subtype.ext
    exact fix z.val (by rw [mem_ball_zero_iff,hz]; exact lt_irrefl _)
  have center : f diskCenter = D.e.symm y := by
    apply Subtype.ext
    change g 0 = _
    rw [eq]
    simp [Tent.plane,Tent.tent,p,d]
  obtain ⟨k,iso,onDisk,off⟩ := disk_supported_isotopy (P := P) D.e av
    (fun z => (D.boundary z).mp) f edge
  refine ⟨k,iso,?_,off⟩
  rw [onDisk diskCenter,center,D.e.apply_symm_apply]

/-- Inverse of a supported point move is a correction that fixes the
same complement and is relatively isotopic to the identity. -/
theorem IsotopyCell.correct_center (D : IsotopyCell S) (av : Disjoint D.A P)
    {y : D.A} (small : ‖(D.e.symm y).val‖ < 1) :
    ∃ k : S ≃ₜ S, SurfaceIsotopicRel k.toContinuousMap (Homeomorph.refl S).toContinuousMap P ∧
      k y.val = (D.e diskCenter).val ∧ ∀ z ∉ D.A, k z = z := by
  obtain ⟨g,iso,key,off⟩ := D.move_center av small
  have path := iso.postcomp g.symm
  have e : g.symm.toContinuousMap.comp g.toContinuousMap = (Homeomorph.refl S).toContinuousMap := by
    ext x; exact g.symm_apply_apply x
  have r : g.symm.toContinuousMap.comp (Homeomorph.refl S).toContinuousMap = g.symm.toContinuousMap := by
    ext x; rfl
  rw [r,e] at path
  exact ⟨g.symm,path,g.symm_apply_eq.mpr key.symm,
    fun z hz => g.symm_apply_eq.mpr (off z hz).symm⟩

variable [ChartedSpace Plane S]

/-- Near the identity, any finite collection of additional vertices
can be fixed by a relative isotopy. The disks used for point moves avoid
all other vertices; a compact-open neighborhood ensures that they also
avoid the images of the other vertices. This is the zero-skeleton step
independent of the edge and face corrections. -/
theorem finite_vertex_correction {V : Set S} (fin : P.Finite) (fv : V.Finite) :
    ∃ U : Set C(S,S), U ∈ 𝓝 (Homeomorph.refl S).toContinuousMap ∧
      ∀ h : S ≃ₜ S, h.toContinuousMap ∈ U → (∀ x ∈ P, h x = x) →
        ∃ k : S ≃ₜ S, SurfaceIsotopicRel h.toContinuousMap k.toContinuousMap P ∧
          (∀ x ∈ P, k x = x) ∧ ∀ x ∈ V, k x = x := by
  classical
  let W := V \ P
  have fw : W.Finite := fv.subset sdiff_subset
  let := fw.fintype
  have dis (i : W) : i.val ∉ P := i.property.2
  let O (i : W) : Set S := (P ∪ (W \ {i.val}))ᶜ
  have op (i : W) : IsOpen (O i) := ((fin.union (fw.subset sdiff_subset)).isClosed).isOpen_compl
  have mem (i : W) : i.val ∈ O i := by simp [O,dis i]
  choose D din dsub dmark ctr using fun i : W => marked_cell_basis fin (op i) (mem i)
  have cl (i : W) : IsClosed (D i).A :=
    (isCompact_iff_compactSpace.mpr (D i).e.compactSpace).isClosed
  have avoid (i : W) : Disjoint (D i).A P := by
    apply disjoint_left.mpr
    intro x h hp
    exact dsub i h (Or.inl hp)
  have outside (i j : W) (ne : i ≠ j) : j.val ∉ (D i).A := by
    intro h
    exact dsub i h (Or.inr ⟨j.property,fun eq => ne (Subtype.ext eq.symm)⟩)
  have event : ∀ᶠ h : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      (∀ i : W, h i.val ∈ interior (D i).A) ∧
      ∀ i j : W, i ≠ j → h j.val ∉ (D i).A := by
    refine (eventually_all.mpr fun i => ?_).and (eventually_all.mpr fun i =>
      eventually_all.mpr fun j => ?_)
    · exact ((continuous_id (X := C(S,S))).eval_const i.val).continuousAt.eventually
        (isOpen_interior.eventually_mem (din i))
    · by_cases ne : i = j
      · exact Eventually.of_forall fun _ h => (h ne).elim
      · have c : Continuous (fun h : C(S,S) => h j.val) := continuous_eval_const _
        have mem : ((Homeomorph.refl S).toContinuousMap j.val) ∈ (D i).Aᶜ := outside i j ne
        exact (c.continuousAt.eventually ((cl i).isOpen_compl.eventually_mem mem)).mono
          fun _ hz _ => hz
  refine ⟨_,event,?_⟩
  intro h hh hm
  have hnear : (∀ i : W, h i.val ∈ interior (D i).A) ∧
      ∀ i j : W, i ≠ j → h j.val ∉ (D i).A := hh
  have choices (i : W) : ∃ u : S ≃ₜ S,
      SurfaceIsotopicRel u.toContinuousMap (Homeomorph.refl S).toContinuousMap P ∧
      u (h i.val) = i.val ∧ ∀ z ∉ (D i).A, u z = z := by
    let y : (D i).A := ⟨h i.val,interior_subset (hnear.1 i)⟩
    let z := (D i).e.symm y
    have zs : ‖z.val‖ < 1 := by
      have le := mem_closedBall_zero_iff.mp z.property
      apply lt_of_le_of_ne le
      intro eq
      have a := ((D i).boundary z).mpr eq
      rw [(D i).e.apply_symm_apply y] at a
      exact a.2 (hnear.1 i)
    obtain ⟨u,iso,eq,off⟩ := (D i).correct_center (avoid i) zs
    exact ⟨u,iso,eq.trans (ctr i),off⟩
  choose u iso key off using choices
  have hp (i : W) (x : S) (hx : x ∈ P) : u i x = x :=
    off i x (fun m => disjoint_left.mp (avoid i) m hx)
  have build (F : Finset W) : ∃ k : S ≃ₜ S,
      SurfaceIsotopicRel h.toContinuousMap k.toContinuousMap P ∧
      (∀ x ∈ P, k x = x) ∧ (∀ i ∈ F, k i.val = i.val) ∧
      ∀ j ∉ F, k j.val = h j.val := by
    induction F using Finset.induction_on with
    | empty => exact ⟨h,⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => h.isHomeomorph⟩,
        hm,by simp,by simp⟩
    | @insert i F ni ih =>
      obtain ⟨k,ki,km,done,rest⟩ := ih
      let v := k.trans (u i)
      obtain ⟨H,hH⟩ := iso i
      -- precompose the inverted correction with k; k fixes P.
      let G : ContinuousMap.HomotopyRel k.toContinuousMap v.toContinuousMap P := {
        toFun := fun z => H.symm (z.1,k z.2)
        continuous_toFun := H.symm.continuous.comp
          (continuous_fst.prodMk (k.continuous.comp continuous_snd))
        map_zero_left := fun x => H.symm.apply_zero (k x)
        map_one_left := fun x => H.symm.apply_one (k x)
        prop' := by
          intro t x hx
          change H.symm (t,k x) = k x
          rw [km x hx]
          exact H.symm.eq_fst t hx }
      have vi : SurfaceIsotopicRel k.toContinuousMap v.toContinuousMap P :=
        ⟨G,fun t => (hH (unitInterval.symm t)).comp k.isHomeomorph⟩
      refine ⟨v,ki.trans vi,fun x hx => by
        change u i (k x) = x
        rw [km x hx,hp i x hx],?_,?_⟩
      · intro j hj
        change u i (k j.val) = j.val
        rcases Finset.mem_insert.mp hj with rfl|hj
        · rw [rest _ ni,key]
        · rw [done j hj,off i _ (outside i j (fun e => ni (e.symm ▸ hj)))]
      · intro j hj
        change u i (k j.val) = h j.val
        rw [rest j (fun e => hj (Finset.mem_insert_of_mem e)),off i _
          (hnear.2 i j (fun e => hj (e ▸ Finset.mem_insert_self i F)))]
  obtain ⟨k,ki,km,done,_⟩ := build Finset.univ
  refine ⟨k,ki,km,?_⟩
  intro x hx
  by_cases hxP : x ∈ P
  · exact km x hxP
  · exact done ⟨x,hx,hxP⟩ (Finset.mem_univ _)

end Surface.Disk
end
