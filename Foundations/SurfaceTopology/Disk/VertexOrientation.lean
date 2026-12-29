/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.VertexAnnulus
public import Foundations.SurfaceTopology.Curves.CircleOrientationInterpolation
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

@[expose] public section
open Set Function Topology Filter Metric Surface
open Surface.Annulus
open scoped unitInterval
noncomputable section
namespace Surface.Disk

variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- The exact ambient level of an embedded annulus is parametrized
by a circle homeomorphism. -/
def annulusLevelHomeo {A : Set S} (e : Circle × I ≃ₜ A) (t : I) :
    Circle ≃ₜ annulusLevel e t := by
  let k (z : Circle) := (e (z,t)).val
  have ck : Continuous k := continuous_subtypeVal.comp
    (e.continuous.comp (continuous_id.prodMk continuous_const))
  have ik : Injective k := fun x y h =>
    congrArg Prod.fst (e.injective (Subtype.ext h))
  exact (ck.isClosedEmbedding ik).isEmbedding.toHomeomorph

theorem annulusLevelHomeo_val {A : Set S} (e : Circle × I ≃ₜ A) (t : I) (z : Circle) :
    (annulusLevelHomeo e t z).val = (e (z,t)).val := rfl

/-- The boundary circle in the original disk coordinates. -/
def IsotopyCell.rimHomeo (O : IsotopyCell S) : Circle ≃ₜ frontier O.A := by
  let f : Circle → S := fun z => (O.e ⟨z.val,sphere_subset_closedBall z.property⟩).val
  have cf : Continuous f := continuous_subtypeVal.comp (O.e.continuous.comp
    (continuous_subtypeVal.subtype_mk _))
  have fi : Injective f := fun x y h => Subtype.ext (congrArg (fun z : UnitDisk => z.val)
    (O.e.injective (Subtype.ext h)))
  have fr : range f = frontier O.A := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact (O.boundary _).mpr (Circle.norm_coe x)
    · intro hz
      let w := O.e.symm ⟨z,O.closed.closure_subset hz.1⟩
      have hw : (O.e w).val = z := congrArg Subtype.val (O.e.apply_symm_apply _)
      have n : ‖w.val‖ = 1 := (O.boundary w).mp (by rwa [hw])
      exact ⟨⟨w.val,mem_sphere_zero_iff_norm.mpr n⟩,hw⟩
  exact (cf.isClosedEmbedding fi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr fr)

theorem IsotopyCell.rimHomeo_val (O : IsotopyCell S) (z : Circle) :
    (O.rimHomeo z).val = (O.e ⟨z.val,sphere_subset_closedBall z.property⟩).val := rfl

/-- Coordinates on the whole ambient space, used only on the disk
and continuously at its interior points. -/
def IsotopyCell.coordinate (O : IsotopyCell S) (x : S) : ℂ := by
  classical
  exact if hx : x ∈ O.A then (O.e.symm ⟨x,hx⟩).val else 0

omit [T2Space S] in
theorem IsotopyCell.coordinate_of_mem (O : IsotopyCell S) {x : S} (hx : x ∈ O.A) :
    O.coordinate x = (O.e.symm ⟨x,hx⟩).val := by simp [IsotopyCell.coordinate,hx]

omit [T2Space S] in
theorem IsotopyCell.coordinate_continuousOn (O : IsotopyCell S) : ContinuousOn O.coordinate O.A := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_subtypeVal.comp O.e.symm.continuous).congr
    (fun x => (O.coordinate_of_mem x.property).symm)

omit [T2Space S] in
theorem IsotopyCell.coordinate_continuousAt (O : IsotopyCell S) {x : S}
    (hx : x ∈ interior O.A) : ContinuousAt O.coordinate x :=
  (O.coordinate_continuousOn x (interior_subset hx)).continuousAt
    (mem_interior_iff_mem_nhds.mp hx)

omit [T2Space S] in
theorem IsotopyCell.coordinate_ne_zero (O : IsotopyCell S) {x : S}
    (hx : x ∈ O.A) (hn : x ≠ (O.e diskCenter).val) : O.coordinate x ≠ 0 := by
  rw [O.coordinate_of_mem hx]
  intro he
  apply hn
  have eq : O.e.symm ⟨x,hx⟩ = diskCenter := Subtype.ext he
  have eq' := congrArg O.e eq
  rw [O.e.apply_symm_apply] at eq'
  exact congrArg Subtype.val eq'

theorem IsotopyCell.coordinate_rim (O : IsotopyCell S) (z : Circle) :
    O.coordinate (O.rimHomeo z).val = z.val := by
  rw [O.rimHomeo_val,O.coordinate_of_mem (O.e _).property,O.e.symm_apply_apply]

/-- Angular projection on the punctured complex plane. -/
def circleDirection : C(↥({0}ᶜ : Set ℂ),Circle) :=
  ⟨fun x => (homeomorphUnitSphereProd ℂ x).1,
    continuous_fst.comp (homeomorphUnitSphereProd ℂ).continuous⟩

theorem circleDirection_rim (z : Circle) : circleDirection ⟨z.val,by
    intro h
    have eq := mem_singleton_iff.mp h
    simpa [eq] using Circle.norm_coe z⟩ = z := by
  apply Subtype.ext
  change ((homeomorphUnitSphereProd ℂ ⟨z.val,_⟩).1).val = z.val
  rw [homeomorphUnitSphereProd_apply_fst_coe,Circle.norm_coe,inv_one,one_smul]

/-- Close complex vectors are joined by a segment avoiding zero. -/
theorem blend_ne_zero {a b : ℂ} (close : ‖b-a‖ < ‖a‖) (t : I) :
    (1-t.val) • a + t.val • b ≠ 0 := by
  intro h
  have e : a = -(t.val • (b-a)) := by
    rw [smul_sub,neg_sub]
    have h' : a - t.val • a + t.val • b = 0 := by simpa only [sub_smul,one_smul] using h
    apply eq_of_sub_eq_zero
    calc a - (t.val • a - t.val • b) = a - t.val • a + t.val • b := by abel
         _ = 0 := h'
  have n : ‖a‖ ≤ ‖b-a‖ := calc
    ‖a‖ = ‖-(t.val • (b-a))‖ := congrArg norm e
    _ = t.val * ‖b-a‖ := by rw [norm_neg,norm_smul,Real.norm_of_nonneg t.property.1]
    _ ≤ ‖b-a‖ := mul_le_of_le_one_left (norm_nonneg _) t.property.2
  exact close.not_ge n

/-- A partial chart carries a closed cell and its frontier onto their
respective images when the cell lies in the source. -/
theorem IsotopyCell.partial_image (B : IsotopyCell S) (h : OpenPartialHomeomorph S S)
    (src : B.A ⊆ h.source) : h.IsImage B.A (h '' B.A) ∧
      h '' frontier B.A = frontier (h '' B.A) := by
  have im : h.IsImage B.A (h '' B.A) := by
    intro x hx
    exact ⟨fun ⟨y,hy,eq⟩ => h.injOn (src hy) hx eq ▸ hy,mem_image_of_mem h⟩
  have cl : IsClosed (h '' B.A) := ((isCompact_iff_compactSpace.mpr
    B.e.compactSpace).image_of_continuousOn (h.continuousOn.mono src)).isClosed
  have sub : frontier B.A ⊆ h.source := fun _ m => src (B.closed.closure_subset m.1)
  have tar : frontier (h '' B.A) ⊆ h.target := by
    intro x m
    obtain ⟨y,hy,rfl⟩ := cl.closure_subset m.1
    exact h.map_source (src hy)
  exact ⟨im,by simpa only [inter_eq_self_of_subset_right sub,inter_eq_self_of_subset_right tar]
    using im.frontier.image_eq⟩

/-- A homotopy of the inner boundary correspondence through nonzero
outer chart coordinates suffices for the annular extension. It need
not be an isotopy, and no displacement bound is required. -/
theorem partial_annulus_boundary_interpolation (O B : IsotopyCell S)
    (h : OpenPartialHomeomorph S S) (src : B.A ⊆ h.source)
    (pB : (O.e diskCenter).val ∈ interior B.A)
    (pC : (O.e diskCenter).val ∈ interior (h '' B.A))
    (D : C(I × ↥(frontier B.A), ↥({0}ᶜ : Set ℂ)))
    (d0 : ∀ x : ↥(frontier B.A), (D (0,x)).val = O.coordinate x.val)
    (d1 : ∀ x : ↥(frontier B.A), (D (1,x)).val = O.coordinate (h x.val))
    (e : Circle × I ≃ₜ ↥(O.A \ interior (h '' B.A)))
    (f : Circle × I ≃ₜ ↥(O.A \ interior B.A))
    (e0 : frontier (h '' B.A) = annulusLevel e 0) (e1 : frontier O.A = annulusLevel e 1)
    (f0 : frontier B.A = annulusLevel f 0) (f1 : frontier O.A = annulusLevel f 1) :
    ∃ F : C(I × Circle,Circle), (∀ t, Bijective (fun z => F (t,z))) ∧
      (∀ z : Circle, h.symm (e (z,0)).val = (f (F (0,z),0)).val) ∧
      ∀ z : Circle, (f (F (1,z),1)).val = (e (z,1)).val := by
  let ee0 := (annulusLevelHomeo e 0).trans (Homeomorph.setCongr e0.symm)
  let ee1 := (annulusLevelHomeo e 1).trans (Homeomorph.setCongr e1.symm)
  let ff0 := (annulusLevelHomeo f 0).trans (Homeomorph.setCongr f0.symm)
  let ff1 := (annulusLevelHomeo f 1).trans (Homeomorph.setCongr f1.symm)
  have sub : frontier B.A ⊆ h.source := fun _ m => src (B.closed.closure_subset m.1)
  let w : ↥(frontier (h '' B.A)) ≃ₜ ↥(frontier B.A) :=
    (h.homeomorphOfImageSubsetSource sub (B.partial_image h src).2).symm
  let b0 := ee0.trans (w.trans ff0.symm)
  let b1 := ee1.trans ff1.symm
  have hm (z : Circle) : h.symm (e (z,0)).val = (f (b0 z,0)).val := by
    have eq := congrArg Subtype.val (ff0.apply_symm_apply (w (ee0 z)))
    exact eq.symm
  have ho (z : Circle) : (f (b1 z,1)).val = (e (z,1)).val :=
    congrArg Subtype.val (ff1.apply_symm_apply (ee1 z))
  let r := ff1.trans O.rimHomeo.symm
  let radial (x : ℂ) (hn : x ≠ 0) := circleDirection ⟨x,fun m => hn (mem_singleton_iff.mp m)⟩
  have r0 (z : Circle) : O.coordinate (f (z,1)).val = (r z).val := by
    have eq : (O.rimHomeo (r z)).val = (f (z,1)).val :=
      congrArg Subtype.val (O.rimHomeo.apply_symm_apply (ff1 z))
    rw [← eq,O.coordinate_rim]
  let cE (v : Circle × I) := O.coordinate (e v).val
  let cF (v : Circle × I) := O.coordinate (f v).val
  have ce : Continuous cE := O.coordinate_continuousOn.comp_continuous
    (continuous_subtypeVal.comp e.continuous) (fun v => (e v).property.1)
  have cf : Continuous cF := O.coordinate_continuousOn.comp_continuous
    (continuous_subtypeVal.comp f.continuous) (fun v => (f v).property.1)
  have neE (v : Circle × I) : cE v ≠ 0 := O.coordinate_ne_zero (e v).property.1
    (fun eq => (e v).property.2 (eq.symm ▸ pC))
  have neF (v : Circle × I) : cF v ≠ 0 := O.coordinate_ne_zero (f v).property.1
    (fun eq => (f v).property.2 (eq.symm ▸ pB))
  let R (x : ℂ) (hn : x ≠ 0) := r.symm (radial x hn)
  let P : C(I × Circle,Circle) := ⟨fun z => R (cF (b0 z.2,σ z.1)) (neF _),
    r.symm.continuous.comp (circleDirection.continuous.comp
      ((cf.comp ((b0.continuous.comp continuous_snd).prodMk
        (unitInterval.continuous_symm.comp continuous_fst))).subtype_mk _))⟩
  let M (z : I × Circle) := (D (z.1,ff0 (b0 z.2))).val
  have mn (z : I × Circle) : M z ≠ 0 := (D (z.1,ff0 (b0 z.2))).property
  have cm : Continuous M := continuous_subtypeVal.comp (D.continuous.comp
    (continuous_fst.prodMk (ff0.continuous.comp (b0.continuous.comp continuous_snd))))
  let Q : C(I × Circle,Circle) := ⟨fun z => R (M z) (mn z),
    r.symm.continuous.comp (circleDirection.continuous.comp (cm.subtype_mk _))⟩
  let N : C(I × Circle,Circle) := ⟨fun z => R (cE (z.2,z.1)) (neE _),
    r.symm.continuous.comp (circleDirection.continuous.comp
      ((ce.comp (continuous_snd.prodMk continuous_fst)).subtype_mk _))⟩
  have rF (z : Circle) : R (cF (z,1)) (neF _) = z := by
    change r.symm (circleDirection ⟨O.coordinate (f (z,1)).val,_⟩) = z
    have eq : (⟨O.coordinate (f (z,1)).val,fun m => neF (z,1) (mem_singleton_iff.mp m)⟩ :
        ↥({0}ᶜ : Set ℂ)) = ⟨(r z).val,by
          intro h
          simpa [mem_singleton_iff.mp h] using Circle.norm_coe (r z)⟩ := Subtype.ext (r0 z)
    rw [eq,circleDirection_rim,r.symm_apply_apply]
  have p0 (z : Circle) : P (0,z) = b0 z := by
    change R (cF (b0 z,σ (0:I))) _ = _
    simp only [unitInterval.symm_zero]
    exact rF _
  have pq (z : Circle) : P (1,z) = Q (0,z) := by
    change R (cF (b0 z,σ (1:I))) _ = R (M (0,z)) _
    have eq : cF (b0 z,σ (1:I)) = M (0,z) := by
      rw [unitInterval.symm_one]
      exact (d0 (ff0 (b0 z))).symm
    exact congrArg (fun v : ↥({0}ᶜ : Set ℂ) => r.symm (circleDirection v)) (Subtype.ext eq)
  have qn (z : Circle) : Q (1,z) = N (0,z) := by
    change R (M (1,z)) _ = R (cE (z,0)) _
    have eq : M (1,z) = cE (z,0) := by
      have ex : h (ff0 (b0 z)).val = (e (z,0)).val := by
        have eq : ff0 (b0 z) = w (ee0 z) := ff0.apply_symm_apply _
        rw [eq]
        exact congrArg Subtype.val (w.symm_apply_apply (ee0 z))
      exact (d1 (ff0 (b0 z))).trans (congrArg O.coordinate ex)
    exact congrArg (fun v : ↥({0}ᶜ : Set ℂ) => r.symm (circleDirection v)) (Subtype.ext eq)
  have n1 (z : Circle) : N (1,z) = b1 z := by
    change R (cE (z,1)) _ = _
    have eq : cE (z,1) = cF (b1 z,1) := congrArg O.coordinate (ho z).symm
    exact (congrArg (fun v : ↥({0}ᶜ : Set ℂ) => r.symm (circleDirection v))
      (Subtype.ext eq)).trans (rF _)
  let A : C(Circle,Circle) := ⟨b0,b0.continuous⟩
  let Z : C(Circle,Circle) := ⟨b1,b1.continuous⟩
  let B' : C(Circle,Circle) := ⟨fun z => Q (0,z),Q.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let C' : C(Circle,Circle) := ⟨fun z => N (0,z),N.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let P' : A.Homotopy B' := ⟨P,p0,pq⟩
  let Q' : B'.Homotopy C' := ⟨Q,fun _ => rfl,qn⟩
  let N' : C'.Homotopy Z := ⟨N,fun _ => rfl,n1⟩
  have hom : A.Homotopic Z := ⟨P'.trans (Q'.trans N')⟩
  obtain ⟨H⟩ := hom
  have bij0 : Bijective (fun z => H.toContinuousMap (0,z)) := by
    have eq : (fun z => H.toContinuousMap (0,z)) = b0 := funext H.apply_zero
    rw [eq]; exact b0.bijective
  have bij1 : Bijective (fun z => H.toContinuousMap (1,z)) := by
    have eq : (fun z => H.toContinuousMap (1,z)) = b1 := funext H.apply_one
    rw [eq]; exact b1.bijective
  obtain ⟨F,bij,h0,h1⟩ := circle_isotopy_of_homotopy H.toContinuousMap bij0 bij1
  refine ⟨F,bij,fun z => ?_,fun z => ?_⟩
  · rw [h0]
    exact (hm z).trans (congrArg (fun a => (f (a,0)).val) (H.apply_zero z).symm)
  · rw [h1]
    exact (congrArg (fun a => (f (a,1)).val) (H.apply_one z)).trans (ho z)

/-- Specialization to an ambient homeomorphism. -/
theorem annulus_boundary_interpolation_of_homotopy (O B : IsotopyCell S) (h : S ≃ₜ S)
    (pB : (O.e diskCenter).val ∈ interior B.A)
    (pC : (O.e diskCenter).val ∈ interior (h '' B.A))
    (D : C(I × ↥(frontier B.A), ↥({0}ᶜ : Set ℂ)))
    (d0 : ∀ x : ↥(frontier B.A), (D (0,x)).val = O.coordinate x.val)
    (d1 : ∀ x : ↥(frontier B.A), (D (1,x)).val = O.coordinate (h x.val))
    (e : Circle × I ≃ₜ ↥(O.A \ interior (h '' B.A)))
    (f : Circle × I ≃ₜ ↥(O.A \ interior B.A))
    (e0 : frontier (h '' B.A) = annulusLevel e 0) (e1 : frontier O.A = annulusLevel e 1)
    (f0 : frontier B.A = annulusLevel f 0) (f1 : frontier O.A = annulusLevel f 1) :
    ∃ F : C(I × Circle,Circle), (∀ t, Bijective (fun z => F (t,z))) ∧
      (∀ z : Circle, h.symm (e (z,0)).val = (f (F (0,z),0)).val) ∧
      ∀ z : Circle, (f (F (1,z),1)).val = (e (z,1)).val :=
  partial_annulus_boundary_interpolation O B h.toOpenPartialHomeomorph
    (subset_univ _) pB pC D d0 d1 e f e0 e1 f0 f1

/-- If the two annuli omit the center of the outer disk and the
inverse correspondence on the inner circle moves its coordinates by
less than their distance to the center, their two circle boundary
correspondences are homotopic. The angular projection uses the
original outer disk; it does not require compatible annulus charts. -/
theorem annulus_boundary_interpolation (O B : IsotopyCell S) (h : S ≃ₜ S)
    (pB : (O.e diskCenter).val ∈ interior B.A)
    (pC : (O.e diskCenter).val ∈ interior (h '' B.A))
    (close : ∀ x ∈ frontier B.A, ‖O.coordinate (h x)-O.coordinate x‖ < ‖O.coordinate x‖)
    (e : Circle × I ≃ₜ ↥(O.A \ interior (h '' B.A)))
    (f : Circle × I ≃ₜ ↥(O.A \ interior B.A))
    (e0 : frontier (h '' B.A) = annulusLevel e 0) (e1 : frontier O.A = annulusLevel e 1)
    (f0 : frontier B.A = annulusLevel f 0) (f1 : frontier O.A = annulusLevel f 1) :
    ∃ F : C(I × Circle,Circle), (∀ t, Bijective (fun z => F (t,z))) ∧
      (∀ z : Circle, h.symm (e (z,0)).val = (f (F (0,z),0)).val) ∧
      ∀ z : Circle, (f (F (1,z),1)).val = (e (z,1)).val := by
  have left (x : ↥(frontier B.A)) : x.val ∈ O.A := by
    have hx : x.val ∈ annulusLevel f 0 := by rw [← f0]; exact x.property
    obtain ⟨z,hz⟩ := hx
    exact hz ▸ (f (z,0)).property.1
  have right (x : ↥(frontier B.A)) : h x.val ∈ O.A := by
    have hx : h x.val ∈ annulusLevel e 0 := by
      rw [← e0,← h.image_frontier]
      exact mem_image_of_mem h x.property
    obtain ⟨z,hz⟩ := hx
    exact hz ▸ (e (z,0)).property.1
  let M (z : I × ↥(frontier B.A)) := (1-z.1.val) • O.coordinate z.2.val +
    z.1.val • O.coordinate (h z.2.val)
  have cm : Continuous M :=
    (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      ((O.coordinate_continuousOn.comp_continuous continuous_subtypeVal left).comp continuous_snd)
    |>.add ((continuous_subtypeVal.comp continuous_fst).smul
      ((O.coordinate_continuousOn.comp_continuous (h.continuous.comp continuous_subtypeVal)
        right).comp continuous_snd))
  let D : C(I × ↥(frontier B.A), ↥({0}ᶜ : Set ℂ)) :=
    ⟨fun z => ⟨M z,blend_ne_zero (close _ z.2.property) z.1⟩,cm.subtype_mk _⟩
  exact annulus_boundary_interpolation_of_homotopy O B h pB pC D
    (fun x => by change M (0,x) = _; simp [M])
    (fun x => by change M (1,x) = _; simp [M]) e f e0 e1 f0 f1

/-- Compact-open closeness alone supplies the annular extension, provided
the larger disk's center lies in the interior of the smaller disk. -/
theorem vertex_inverse_extension_eventually [CompactSpace S] (O B : IsotopyCell S)
    (bs : B.A ⊆ interior O.A) (pB : (O.e diskCenter).val ∈ interior B.A) :
    ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ h : S ≃ₜ S, h.toContinuousMap = g →
      ∃ inc : MapsTo h B.A (interior O.A), ∃ f : UnitDisk ≃ₜ UnitDisk,
        (∀ z : UnitDisk, ‖z.val‖ = 1 → f z = z) ∧
        ∀ x (hx : x ∈ B.A),
          (O.e (f (O.e.symm ⟨h x,interior_subset (inc hx)⟩))).val = x := by
  let p := (O.e diskCenter).val
  have inc := ContinuousMap.eventually_mapsTo
    (f := (Homeomorph.refl S).toContinuousMap)
    (isCompact_iff_compactSpace.mpr B.e.compactSpace) isOpen_interior bs
  have avoid := ContinuousMap.eventually_mapsTo
    (f := (Homeomorph.refl S).toContinuousMap)
    (isOpen_interior.isClosed_compl.isCompact : IsCompact (interior B.A)ᶜ)
    (isClosed_singleton.isOpen_compl : IsOpen ({p}ᶜ : Set S))
    (show MapsTo (Homeomorph.refl S).toContinuousMap (interior B.A)ᶜ {p}ᶜ from
      fun x hx hx' => hx ((show x = p from mem_singleton_iff.mp hx').symm ▸ pB))
  have close : ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ x ∈ frontier B.A, ‖O.coordinate (g x)-O.coordinate x‖ < ‖O.coordinate x‖ := by
    apply (isClosed_frontier.isCompact : IsCompact (frontier B.A)).eventually_forall_of_forall_eventually
    intro x hx
    have inside := bs (B.closed.closure_subset hx.1)
    have c := O.coordinate_continuousAt inside
    have ce : ContinuousAt (fun z : C(S,S) × S => O.coordinate (z.1 z.2))
        ((Homeomorph.refl S).toContinuousMap,x) :=
      c.comp_of_eq (continuous_eval.continuousAt) rfl
    have cx : ContinuousAt (fun z : C(S,S) × S => O.coordinate z.2)
        ((Homeomorph.refl S).toContinuousMap,x) := c.comp_of_eq continuous_snd.continuousAt rfl
    apply (ce.sub cx).norm.eventually_lt cx.norm
    change ‖O.coordinate x - O.coordinate x‖ < ‖O.coordinate x‖
    rw [sub_self,norm_zero]
    exact norm_pos_iff.mpr (O.coordinate_ne_zero (interior_subset inside) (fun eq => hx.2 (eq.symm ▸ pB)))
  filter_upwards [inc,avoid,close] with g gi ga gc h he
  subst g
  have pC : p ∈ interior (h '' B.A) := by
    rw [← h.image_interior]
    refine ⟨h.symm p,?_,h.apply_symm_apply p⟩
    by_contra hn
    have a := ga hn
    exact a (mem_singleton_iff.mpr (h.apply_symm_apply p))
  exact ⟨gi, vertex_inverse_extension_of_interpolation O B h bs gi
    (annulus_boundary_interpolation O B h pB pC gc)⟩


end Surface.Disk
end
