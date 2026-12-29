/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.SectorControl
@[expose] public section
open Set Function Metric Topology Filter Surface
open scoped unitInterval
noncomputable section
namespace Surface.Disk
variable {S : Type} [TopologicalSpace S] [T2Space S]

theorem glue_cell_maps {ι : Type} [Finite ι] (O : IsotopyCell S)
    (D E : ι → IsotopyCell S)
    (src : (⋃ i, (D i).A) = O.A) (dst : (⋃ i, (E i).A) = O.A)
    (f : ∀ i, (D i).A ≃ₜ (E i).A)
    (seam : ∀ i j (x : (D i).A) (y : (D j).A),
      x.val = y.val ↔ (f i x).val = (f j y).val) :
    ∃ F : O.A ≃ₜ O.A, ∀ i (x : (D i).A) (hx : x.val ∈ O.A),
      (F ⟨x.val,hx⟩).val = (f i x).val := by
  let : CompactSpace O.A := O.e.compactSpace
  have s (i) (x : (D i).A) : x.val ∈ O.A := src ▸ mem_iUnion.mpr ⟨i,x.property⟩
  have t (i) (x : (E i).A) : x.val ∈ O.A := dst ▸ mem_iUnion.mpr ⟨i,x.property⟩
  have cv (x : O.A) : ∃ i, x.val ∈ (D i).A := mem_iUnion.mp (src.symm ▸ x.property)
  choose k hk using cv
  let F : O.A → O.A := fun x => ⟨(f (k x) ⟨x.val,hk x⟩).val,t _ _⟩
  have eq (i) (x : (D i).A) (hx : x.val ∈ O.A) :
      (F ⟨x.val,hx⟩).val = (f i x).val :=
    (seam _ _ ⟨x.val,hk ⟨x.val,hx⟩⟩ x).mp rfl
  have inj : Injective F := fun x y h => Subtype.ext
    ((seam _ _ ⟨x.val,hk x⟩ ⟨y.val,hk y⟩).mpr (congrArg Subtype.val h))
  have sur : Surjective F := by
    intro y
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show y.val ∈ ⋃ i, (E i).A from dst.symm ▸ y.property)
    obtain ⟨x,ex⟩ := (f i).surjective ⟨y.val,hi⟩
    exact ⟨⟨x.val,s i x⟩,Subtype.ext ((eq i x _).trans (congrArg Subtype.val ex))⟩
  let G (i) (x : (D i).A) : O.A × O.A :=
    (⟨x.val,s i x⟩,⟨(f i x).val,t i (f i x)⟩)
  have graph : F.graph = ⋃ i, range (G i) := by
    ext ⟨x,y⟩
    change F x = y ↔ _
    constructor
    · rintro rfl
      exact mem_iUnion.mpr ⟨k x,⟨⟨x.val,hk x⟩,rfl⟩⟩
    · intro h
      obtain ⟨i,z,hz⟩ := mem_iUnion.mp h
      change F (x,y).1 = (x,y).2
      rw [← hz]
      exact Subtype.ext (eq i z _)
  have cf : Continuous F := by
    apply continuous_of_isClosed_graph
    rw [graph]
    apply isClosed_iUnion_of_finite
    intro i
    let : CompactSpace (D i).A := (D i).e.compactSpace
    have cg : Continuous (G i) := (continuous_subtypeVal.subtype_mk _).prodMk
      ((continuous_subtypeVal.comp (f i).continuous).subtype_mk _)
    exact (isCompact_range cg).isClosed
  have c : Continuous (Equiv.ofBijective F ⟨inj,sur⟩) := cf
  exact ⟨c.homeoOfEquivCompactToT2,eq⟩

theorem cell_circle (D : IsotopyCell S) :
    ∃ e : Circle ≃ₜ ↥(frontier D.A), ∀ z : Circle,
      (e z).val = (D.e ⟨z.val,sphere_subset_closedBall z.property⟩).val := by
  let f : Circle → S := fun z => (D.e ⟨z.val,sphere_subset_closedBall z.property⟩).val
  have cf : Continuous f := continuous_subtypeVal.comp (D.e.continuous.comp
    (continuous_subtypeVal.subtype_mk _))
  have fi : Injective f := fun x y h => Subtype.ext (congrArg (fun z : UnitDisk => z.val)
    (D.e.injective (Subtype.ext h)))
  have fr : range f = frontier D.A := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact (D.boundary _).mpr (Circle.norm_coe x)
    · intro hz
      let w := D.e.symm ⟨z,D.closed.closure_subset hz.1⟩
      have hw : (D.e w).val = z := congrArg Subtype.val (D.e.apply_symm_apply _)
      have n : ‖w.val‖ = 1 := (D.boundary w).mp (by rwa [hw])
      exact ⟨⟨w.val,mem_sphere_zero_iff_norm.mpr n⟩,hw⟩
  exact ⟨(cf.isClosedEmbedding fi).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr fr),fun _ => rfl⟩

theorem extend_cell_boundary (D E : IsotopyCell S)
    (b : ↥(frontier D.A) ≃ₜ ↥(frontier E.A)) :
    ∃ f : D.A ≃ₜ E.A, ∀ x : D.A, ∀ hx : x.val ∈ frontier D.A,
      (f x).val = (b ⟨x.val,hx⟩).val := by
  obtain ⟨a,ea⟩ := cell_circle D
  obtain ⟨c,ec⟩ := cell_circle E
  let k := (a.trans b).trans c.symm
  obtain ⟨K,hK⟩ := radial_disk_extension k
  refine ⟨(D.e.symm.trans K).trans E.e,?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := a.surjective ⟨x.val,hx⟩
  have h : D.e ⟨z.val,sphere_subset_closedBall z.property⟩ = x :=
    Subtype.ext ((ea z).symm.trans (congrArg Subtype.val hz))
  change (E.e (K (D.e.symm x))).val = _
  rw [show D.e.symm x = _ from D.e.symm_apply_eq.mpr h.symm]
  have ek : K ⟨z.val,sphere_subset_closedBall z.property⟩ =
      ⟨(k z).val,sphere_subset_closedBall (k z).property⟩ := Subtype.ext (hK z)
  rw [ek,← ec (k z),← hz]
  exact congrArg Subtype.val (c.apply_symm_apply (b (a z)))

theorem glue_jordan_boundaries {ι : Type} [Finite ι] (O : IsotopyCell S)
    (D E : ι → IsotopyCell S)
    (src : (⋃ i, (D i).A) = O.A) (dst : (⋃ i, (E i).A) = O.A)
    (sd : ∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A)
    (se : ∀ i j, i ≠ j → (E i).A ∩ (E j).A ⊆ frontier (E i).A)
    (b : ∀ i, ↥(frontier (D i).A) ≃ₜ ↥(frontier (E i).A))
    (matchB : ∀ i j (x : frontier (D i).A) (y : frontier (D j).A),
      x.val = y.val ↔ (b i x).val = (b j y).val)
    (R : S → S → Prop)
    (localR : ∀ i, ∃ f : (D i).A ≃ₜ (E i).A,
      (∀ x : (D i).A, ∀ hx : x.val ∈ frontier (D i).A,
        (f x).val = (b i ⟨x.val,hx⟩).val) ∧
      ∀ x : (D i).A, R x.val (f x).val) :
    ∃ F : O.A ≃ₜ O.A, (∀ x : O.A, R x.val (F x).val) ∧ (∀ i (x : O.A), x.val ∈ (D i).A → (F x).val ∈ (E i).A) ∧
      ∀ i (x : O.A) (hx : x.val ∈ frontier (D i).A), (F x).val = (b i ⟨x.val,hx⟩).val := by
  choose f hf hr using localR
  have back (i) (x : (D i).A) (h : (f i x).val ∈ frontier (E i).A) :
      x.val ∈ frontier (D i).A := by
    obtain ⟨z,hz⟩ := (b i).surjective ⟨_,h⟩
    let w : (D i).A := ⟨z.val,(D i).closed.closure_subset z.property.1⟩
    have hw : w = x := (f i).injective (Subtype.ext
      ((hf i w z.property).trans (congrArg Subtype.val hz)))
    rw [← hw]
    exact z.property
  have seam : ∀ i j (x : (D i).A) (y : (D j).A),
      x.val = y.val ↔ (f i x).val = (f j y).val := by
    intro i j x y
    by_cases e : i = j
    · subst j
      exact ⟨fun h => by rw [show x = y from Subtype.ext h],
        fun h => congrArg Subtype.val ((f i).injective (Subtype.ext h))⟩
    constructor
    · intro h
      have u := sd i j e ⟨x.property,h.symm ▸ y.property⟩
      have v := sd j i (Ne.symm e) ⟨y.property,h ▸ x.property⟩
      rw [hf i x u,hf j y v]
      exact (matchB i j _ _).mp h
    · intro h
      have u := back i x (se i j e ⟨(f i x).property,h.symm ▸ (f j y).property⟩)
      have v := back j y (se j i (Ne.symm e) ⟨(f j y).property,h ▸ (f i x).property⟩)
      rw [hf i x u,hf j y v] at h
      exact (matchB i j _ _).mpr h
  obtain ⟨F,hF⟩ := glue_cell_maps O D E src dst f seam
  refine ⟨F,?_,fun i x hx => ?_,fun i x hx => ?_⟩
  · intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show x.val ∈ ⋃ i, (D i).A from src.symm ▸ x.property)
    rw [show (F x).val = _ from hF i ⟨x.val,hi⟩ x.property]
    exact hr i ⟨x.val,hi⟩
  · rw [show (F x).val = _ from hF i ⟨x.val,hx⟩ x.property]
    exact Subtype.property _
  · let y : (D i).A := ⟨x.val,(D i).closed.closure_subset hx.1⟩
    exact (hF i y x.property).trans (hf i y hx)

def collarPair (a : Circle × I → S) (r : ℝ) (x y : S) : Prop :=
  ∃ z w, a z = x ∧ a w = y ∧ dist z.1 w.1 ≤ r ∧ dist z.2 w.2 ≤ r

structure JordanPartitionBase (O B : IsotopyCell S) (h : S ≃ₜ S) where
  ι : Type
  fin : Finite ι
  D : ι → IsotopyCell S
  E : ι → IsotopyCell S
  src : (⋃ i, (D i).A) = O.A
  dst : (⋃ i, (E i).A) = O.A
  sd : ∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A
  se : ∀ i j, i ≠ j → (E i).A ∩ (E j).A ⊆ frontier (E i).A
  b : ∀ i, ↥(frontier (D i).A) ≃ₜ ↥(frontier (E i).A)
  matchB : ∀ i j (x : frontier (D i).A) (y : frontier (D j).A),
      x.val = y.val ↔ (b i x).val = (b j y).val
  core : ι
  inner : (D core).A = h '' B.A
  target : (E core).A = B.A
  coreMap : ∀ x, (b core x).val = h.symm x.val
  rim : ∀ i x, x ∈ (D i).A → x ∈ frontier O.A → x ∈ frontier (D i).A
  fixed : ∀ i x, x.val ∈ frontier O.A → (b i x).val = x.val

structure JordanPartition (O B : IsotopyCell S) (h : S ≃ₜ S)
    (a : Circle × I → S) (r : ℝ) extends JordanPartitionBase O B h where
  small : ∀ i, i ≠ core → ∀ x ∈ (D i).A, ∀ y ∈ (E i).A, collarPair a r x y

/-- The extension supplied by a single paired partition, before
quantifying over the radius or the compact-open neighborhood. -/
theorem JordanPartition.extension {O B : IsotopyCell S} {h : S ≃ₜ S}
    {a : Circle × I → S} {r : ℝ} (J : JordanPartition O B h a r) :
      ∃ (inc : MapsTo h B.A O.A) (f : UnitDisk ≃ₜ UnitDisk),
        (∀ z : UnitDisk, ‖z.val‖ = 1 → f z = z) ∧
        (∀ x (hx : x ∈ B.A), (O.e (f (O.e.symm ⟨h x,inc hx⟩))).val = x) ∧
        ∀ x, x ∉ B.A → ∀ hx : h x ∈ interior O.A,
          collarPair a r (h x) (O.e (f (O.e.symm ⟨h x,interior_subset hx⟩))).val := by
  let := J.fin
  let R (x y : S) := x ∈ h '' B.A → y = h.symm x
  have loc : ∀ i, ∃ f : (J.D i).A ≃ₜ (J.E i).A,
      (∀ x : (J.D i).A, ∀ hx : x.val ∈ frontier (J.D i).A,
        (f x).val = (J.b i ⟨x.val,hx⟩).val) ∧
      ∀ x : (J.D i).A, R x.val (f x).val := by
    intro i
    by_cases hi : i = J.core
    · subst i
      let f := ((Homeomorph.setCongr J.inner).trans (h.image B.A).symm).trans
        (Homeomorph.setCongr J.target.symm)
      refine ⟨f,fun x hx => ?_,fun x _ => ?_⟩
      · rw [J.coreMap]
        rfl
      · rfl
    obtain ⟨f,hf⟩ := extend_cell_boundary (J.D i) (J.E i) (J.b i)
    refine ⟨f,hf,fun x hx => ?_⟩
    have m : x.val ∈ (J.D J.core).A := J.inner.symm ▸ hx
    have u := J.sd i J.core hi ⟨x.property,m⟩
    have v := J.sd J.core i (Ne.symm hi) ⟨m,x.property⟩
    exact (hf x u).trans (((J.matchB i J.core ⟨_,u⟩ ⟨_,v⟩).mp rfl).trans (J.coreMap _))
  obtain ⟨F,fr,fm,fb⟩ := glue_jordan_boundaries O J.D J.E J.src J.dst J.sd J.se J.b J.matchB R loc
  have inc : MapsTo h B.A O.A := by
    intro x hx
    rw [← J.src]
    exact mem_iUnion.mpr ⟨J.core,J.inner.symm ▸ mem_image_of_mem h hx⟩
  let f := (O.e.trans F).trans O.e.symm
  have eq (z : UnitDisk) : O.e (f z) = F (O.e z) := O.e.apply_symm_apply _
  refine ⟨inc,f,?_,?_,?_⟩
  · intro z hz
    apply O.e.injective
    rw [eq]
    have m := (O.boundary z).mpr hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show (O.e z).val ∈ ⋃ i, (J.D i).A from
      J.src.symm ▸ (O.e z).property)
    exact Subtype.ext ((fb i _ (J.rim i _ hi m)).trans (J.fixed i _ m))
  · intro x hx
    rw [eq,O.e.apply_symm_apply]
    exact (fr _ (mem_image_of_mem h hx)).trans (h.symm_apply_apply x)
  · intro x xb xo
    rw [eq,O.e.apply_symm_apply]
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show h x ∈ ⋃ i, (J.D i).A from
      J.src.symm ▸ interior_subset xo)
    have ne : i ≠ J.core := by
      rintro rfl
      rw [J.inner] at hi
      exact xb (h.injective.mem_set_image.mp hi)
    exact J.small i ne _ hi _ (fm i ⟨_,interior_subset xo⟩ hi)

theorem collarControl_of_partition (O B : IsotopyCell S) (a : Circle × I → S)
    (parts : ∀ r : ℝ, 0 < r → r < 1 →
      ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
        ∀ h : S ≃ₜ S, h.toContinuousMap = g → Nonempty (JordanPartition O B h a r)) :
    CollarControl O B a := by
  intro r rp rl
  filter_upwards [parts r rp rl] with g ge h he
  obtain ⟨J⟩ := ge h he
  exact J.extension

variable [CompactSpace S] [ChartedSpace Plane S] {P : Set S}

omit [ChartedSpace Plane S] in
theorem prescribed_radial_contacts {κ : Type} [Finite κ]
    (B : IsotopyCell S) (a : Circle × I → S) (ca : Continuous a)
    (low : ∀ z, a (z,0) ∈ interior B.A) (high : ∀ z, a (z,1) ∉ B.A)
    (z : κ → Circle) (U : κ → Set S) (op : ∀ i, IsOpen (U i))
    (hit : ∀ i t, a (z i,t) ∈ frontier B.A → a (z i,t) ∈ U i) :
    ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ h : S ≃ₜ S, h.toContinuousMap = g →
      ∃ t : κ → I, ∀ i, t i < 1 ∧
        h.symm (a (z i,t i)) ∈ frontier B.A ∩ U i ∧
        ∀ u, t i < u → a (z i,u) ∉ h '' B.A := by
  have ray (t : I) : Continuous (fun v : Circle => a (v,t)) :=
    ca.comp (continuous_id.prodMk continuous_const)
  have lo := ContinuousMap.eventually_mapsTo (f := (Homeomorph.refl S).toContinuousMap)
    (isOpen_interior.isClosed_compl.isCompact : IsCompact (interior B.A)ᶜ)
    (isCompact_range (ray 0)).isClosed.isOpen_compl
    (by rintro x hx ⟨v,hv⟩; change a (v,0) = x at hv; exact hx (hv ▸ low v))
  have hi := ContinuousMap.eventually_mapsTo (f := (Homeomorph.refl S).toContinuousMap)
    B.closed.isCompact (isCompact_range (ray 1)).isClosed.isOpen_compl
    (by rintro x hx ⟨v,hv⟩; change a (v,1) = x at hv; exact high v (hv.symm ▸ hx))
  have safe : ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ i, MapsTo g (frontier B.A \ U i) (range fun t : I => a (z i,t))ᶜ := by
    apply eventually_all.mpr
    intro i
    have c : Continuous (fun t : I => a (z i,t)) := ca.comp (continuous_const.prodMk continuous_id)
    apply ContinuousMap.eventually_mapsTo (isClosed_frontier.isCompact.diff (op i))
      (isCompact_range c).isClosed.isOpen_compl
    rintro x hx ⟨t,ht⟩
    change a (z i,t) = x at ht
    subst x
    exact hx.2 (hit i t hx.1)
  filter_upwards [lo,hi,safe] with g gl gh gs h he
  subst g
  have l (v) : a (v,0) ∈ h '' B.A := by
    refine ⟨h.symm _,interior_subset ?_,h.apply_symm_apply _⟩
    by_contra hn
    exact gl hn ⟨v,(h.apply_symm_apply _).symm⟩
  have u (v) : a (v,1) ∉ h '' B.A := by
    rintro ⟨x,hx,e⟩
    exact gh hx ⟨v,e.symm⟩
  obtain ⟨t,ht⟩ := last_radial_contact (h.isClosedMap _ B.closed) a ca l u
  refine ⟨fun i => t (z i), fun i => ⟨(ht _).1,?_,(ht _).2.2⟩⟩
  have m := (ht (z i)).2.1
  rw [← h.image_frontier] at m
  have b : h.symm (a (z i,t (z i))) ∈ frontier B.A := by
    obtain ⟨x,hx,e⟩ := m
    rwa [← e,h.symm_apply_apply]
  refine ⟨b,?_⟩
  by_contra hn
  exact gs i ⟨b,hn⟩ ⟨_,(h.apply_symm_apply _).symm⟩
theorem identity_isotopy_neighborhood_of_jordan_partitions {ι : Type} [Finite ι]
    (D : ι → IsotopyCell S)
    (cover : ∀ x : S, ∃ i, x ∈ (D i).A)
    (overlap : ∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A)
    (cellmark : ∀ i (z : (D i).A), z.val ∈ P →
      z.val ∈ frontier (D i).A ∨ (D i).e.symm z = diskCenter)
    (fin : P.Finite)
    (K : IncidentSkeleton (⋃ i, frontier (D i).A))
    (markV : P ∩ (⋃ i, frontier (D i).A) ⊆ K.V)
    (strip : K.HasEdgeStrips)
    (ctrl : ∀ O B : IsotopyCell S, B.A ⊆ interior O.A →
      (O.e diskCenter).val ∈ interior B.A →
      ∃ a : Circle × I → S, Continuous a ∧ ∀ r : ℝ, 0 < r → r < 1 →
        ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
          ∀ h : S ≃ₜ S, h.toContinuousMap = g → Nonempty (JordanPartition O B h a r)) :
    Surface.Isotopy.IdentityIsotopyNeighborhood S P := by
  apply identity_isotopy_neighborhood_of_collar_control D cover overlap cellmark fin K markV strip
  intro O B sub cen
  obtain ⟨a,ca,parts⟩ := ctrl O B sub cen
  exact ⟨a,ca,collarControl_of_partition O B a parts⟩
end Surface.Disk
end
