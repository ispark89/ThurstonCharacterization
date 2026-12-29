/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.SeparatedEdgeCorridors
public import Foundations.SurfaceTopology.Disk.SurfaceInvariance
public import Foundations.SurfaceTopology.Annulus.AnnulusCollars

@[expose] public section
open Set Function Metric Topology Filter Surface
open scoped unitInterval
noncomputable section
namespace Surface.Disk
variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]

/-- A closed unit disk in a domain on which a map is continuously
injective is a cell, with its exact ambient boundary. -/
theorem cell_of_plane_embedding {U : Set ℂ} (uo : IsOpen U)
    (sub : closedBall (0:ℂ) 1 ⊆ U) {f : ℂ → S}
    (cf : Continuous f) (inj : InjOn f U) :
    ∃ D : IsotopyCell S, ∀ z : UnitDisk, (D.e z).val = f z.val := by
  let g : UnitDisk → S := fun z => f z.val
  have cg : Continuous g := cf.comp continuous_subtypeVal
  have ig : Injective g := fun x y e => Subtype.ext (inj (sub x.property) (sub y.property) e)
  let e := (cg.isClosedEmbedding ig).isEmbedding.toHomeomorph
  have eq : range g = f '' closedBall (0:ℂ) 1 := by
    ext x
    exact ⟨by rintro ⟨z,rfl⟩; exact ⟨z.val,z.property,rfl⟩,
      by rintro ⟨z,hz,rfl⟩; exact ⟨⟨z,hz⟩,rfl⟩⟩
  have cl : IsClosed (range g) := (isCompact_range cg).isClosed
  refine ⟨⟨range g,e,?_⟩,fun _ => rfl⟩
  intro z
  change g z ∈ frontier (range g) ↔ ‖z.val‖ = 1
  rw [cl.frontier_eq]
  have zn : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
  constructor
  · intro hz
    by_contra hn
    have op := plane_surface_open (S := S) (f := f) (U := ball 0 1)
      isOpen_ball cf.continuousOn (inj.mono (ball_subset_closedBall.trans sub))
    exact hz.2 (interior_mono (eq.symm ▸ image_mono ball_subset_closedBall)
      (op.interior_eq.symm ▸ mem_image_of_mem f (mem_ball_zero_iff.mpr (zn.lt_of_ne hn))))
  · intro hz
    refine ⟨mem_range_self z,?_⟩
    intro h
    have nb : U ∩ f ⁻¹' interior (range g) ∈ 𝓝 z.val :=
      inter_mem (uo.mem_nhds (sub z.property)) (cf.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds h))
    have inc : U ∩ f ⁻¹' interior (range g) ⊆ closedBall (0:ℂ) 1 := by
      intro w hw
      obtain ⟨v,hv,ev⟩ := eq ▸ interior_subset hw.2
      exact (inj hw.1 (sub hv) ev.symm).symm ▸ hv
    have zi := mem_interior_iff_mem_nhds.mpr (mem_of_superset nb inc)
    rw [interior_closedBall _ one_ne_zero,mem_ball_zero_iff,hz] at zi
    exact (lt_irrefl _ zi)

/-- In a parametrized two-sided strip of an edge, every closed central
subarc has a proper-crosscut disk as thin as prescribed by an open
neighborhood of that subarc. The support is an embedded ellipse in
strip coordinates. -/
theorem edge_strip_corridor {x y : S} (a : Path x y)
    (F : C(I × ℝ,S)) (inj : Injective F) (mid : ∀ t, F (t,0) = a t)
    {δ : ℝ} (dp : 0 < δ) (dl : δ < 1/2)
    {U : Set S} (uo : IsOpen U) (sub : edgeCore a δ ⊆ U) :
    ∃ D : IsotopyCell S, D.A ⊆ U ∧ edgeCore a δ ⊆ D.A ∧
      (∀ t : I, δ < t.val → t.val < 1-δ → a t ∈ interior D.A) ∧
      (∀ t : I, t.val = δ ∨ t.val = 1-δ → a t ∈ frontier D.A) ∧
      D.A ∩ range a = edgeCore a δ := by
  let r := 1/2-δ
  have rp : 0 < r := by dsimp [r]; linarith
  let T (z : ℂ) : I := projIcc 0 1 zero_le_one (1/2+r*z.re)
  have ct : Continuous T := continuous_projIcc.comp (by unfold r; fun_prop)
  let H (w : ℝ × ℂ) := F (T w.2,w.1*w.2.im)
  have ch : Continuous H := F.continuous.comp ((ct.comp continuous_snd).prodMk (by fun_prop))
  have Tb (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) :
      1/2+r*z.re ∈ Icc δ (1-δ) := by
    have n := (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.mp hz)
    have b := abs_le.mp n
    constructor <;> dsimp [r] at * <;> nlinarith
  have Tval (z : ℂ) (h : 1/2+r*z.re ∈ Icc (0:ℝ) 1) :
      (T z).val = 1/2+r*z.re := by
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one h)
  have zeroIn (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) : H (0,z) ∈ U := by
    have b := Tb z hz
    have v := Tval z (⟨by linarith [b.1],by linarith [b.2]⟩)
    change F (T z,0*z.im) ∈ U
    rw [zero_mul,mid]
    exact sub ⟨T z,⟨by rw [v]; exact b.1,by rw [v]; exact b.2⟩,rfl⟩
  have ev : ∀ᶠ ε : ℝ in 𝓝 0, ∀ z ∈ closedBall (0:ℂ) 1, H (ε,z) ∈ U :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
      (fun z hz => ch.continuousAt.preimage_mem_nhds (uo.mem_nhds (zeroIn z hz)))
  obtain ⟨ε,ep,he⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ closedBall (0:ℂ) 1, H (ε,z) ∈ U := by
    obtain ⟨ρ,ρp,ρs⟩ := Metric.mem_nhds_iff.mp ev
    refine ⟨ρ/2,by positivity,ρs ?_⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity : 0<ρ/2)]
    linarith
  let V := {z : ℂ | 1/2+r*z.re ∈ Ioo (0:ℝ) 1}
  have vo : IsOpen V := isOpen_Ioo.preimage (by fun_prop)
  have vb : closedBall (0:ℂ) 1 ⊆ V := by
    intro z hz
    have b := Tb z hz
    exact ⟨by linarith [b.1],by linarith [b.2]⟩
  let f (z : ℂ) := H (ε,z)
  have cf : Continuous f := ch.comp (continuous_const.prodMk continuous_id)
  have fi : InjOn f V := by
    intro z hz w hw eq
    have e := inj eq
    have e1 := congrArg (fun p : I × ℝ => p.1.val) e
    have e2 := congrArg Prod.snd e
    change (T z).val = (T w).val at e1
    rw [Tval z (Ioo_subset_Icc_self hz),Tval w (Ioo_subset_Icc_self hw)] at e1
    change ε*z.im = ε*w.im at e2
    exact Complex.ext (mul_left_cancel₀ rp.ne' (add_left_cancel e1))
      (mul_left_cancel₀ ep.ne' e2)
  obtain ⟨D,de⟩ := cell_of_plane_embedding vo vb cf fi
  have Dsub : D.A ⊆ U := by
    intro z hz
    obtain ⟨w,hw⟩ := D.e.surjective ⟨z,hz⟩
    have key := de w
    rw [hw] at key
    exact (show f w.val = z from key.symm) ▸ he _ w.property
  let Z (t : I) := (((t.val-1/2)/r : ℝ) : ℂ)
  have Zb (t : I) (ht : δ ≤ t.val ∧ t.val ≤ 1-δ) : Z t ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor
    · apply (le_div_iff₀ rp).mpr
      dsimp [r]; linarith [ht.1]
    · apply (div_le_iff₀ rp).mpr
      dsimp [r]; linarith [ht.2]
  have key (t : I) (ht : δ ≤ t.val ∧ t.val ≤ 1-δ) :
      (D.e ⟨Z t,Zb t ht⟩).val = a t := by
    rw [de]
    change F (T (Z t),ε*(Z t).im) = a t
    have q : 1/2 + r*(Z t).re = t.val := by
      simp only [Z,Complex.ofReal_re]
      field_simp; ring
    have e : T (Z t) = t := Subtype.ext ((Tval _ (q.symm ▸ t.property)).trans q)
    rw [e,show (Z t).im = 0 from Complex.ofReal_im _,mul_zero,mid]
  have core : edgeCore a δ ⊆ D.A := by
    rintro z ⟨t,ht,rfl⟩
    exact (key t ht) ▸ (D.e ⟨Z t,Zb t ht⟩).property
  refine ⟨D,Dsub,core,?_,?_,?_⟩
  · intro t ht ht'
    let z : UnitDisk := ⟨Z t,Zb t ⟨ht.le,ht'.le⟩⟩
    have e := key t ⟨ht.le,ht'.le⟩
    rw [← e]
    apply (D.interior_iff z).mpr
    change ‖Z t‖ < 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor
    · apply (lt_div_iff₀ rp).mpr
      dsimp [r]; linarith
    · apply (div_lt_iff₀ rp).mpr
      dsimp [r]; linarith
  · intro t ht
    have b : δ ≤ t.val ∧ t.val ≤ 1-δ := by rcases ht with e|e <;> constructor <;> linarith
    rw [← key t b]
    apply (D.boundary _).mpr
    change ‖Z t‖ = 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_eq (by norm_num : (0:ℝ) ≤ 1)]
    rcases ht with e|e
    · right
      apply (div_eq_iff rp.ne').mpr
      dsimp [r]; linarith
    · left
      apply (div_eq_iff rp.ne').mpr
      dsimp [r]; linarith

  · ext x
    constructor
    · rintro ⟨hx,t,rfl⟩
      obtain ⟨z,hz⟩ := D.e.surjective ⟨a t,hx⟩
      have ee : f z.val = a t := (de z).symm.trans (congrArg Subtype.val hz)
      have eq : (T z.val,ε*z.val.im) = (t,0) := inj (ee.trans (mid t).symm)
      have e1 := congrArg Prod.fst eq
      have bb := Tb z.val z.property
      have val := Tval z.val (⟨by linarith [bb.1],by linarith [bb.2]⟩)
      have tv : t.val = 1/2+r*z.val.re := (congrArg Subtype.val e1).symm.trans val
      exact ⟨t,⟨tv.symm ▸ bb.1,tv.symm ▸ bb.2⟩,rfl⟩
    · intro hx
      obtain ⟨t,ht,rfl⟩ := hx
      exact ⟨core ⟨t,ht,rfl⟩,mem_range_self t⟩

omit [ChartedSpace Plane S] in
/-- A subarc of a bicollared Jordan circle inherits a two-sided strip,
with the original parametrization on its central arc. -/
theorem edge_strip_of_bicollar {x y : S} (a : Path x y) (ia : Injective a)
    {C : Set S} (sub : range a ⊆ C) (bic : Surface.Annulus.Bicollar C) :
    ∃ F : C(I × ℝ,S), Injective F ∧ ∀ t, F (t,0) = a t := by
  obtain ⟨g,gi,g0⟩ := bic
  let h : Circle → S := fun z => g (z,0)
  have ch : Continuous h := g.continuous.comp (continuous_id.prodMk continuous_const)
  have ih : Injective h := fun z w e => congrArg Prod.fst (gi e)
  let e := (ch.isClosedEmbedding ih).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr g0)
  let p (t : I) : Circle := e.symm ⟨a t,sub (mem_range_self t)⟩
  have cp : Continuous p := e.symm.continuous.comp (a.continuous.subtype_mk _)
  have key (t : I) : h (p t) = a t := congrArg Subtype.val (e.apply_symm_apply _)
  have ip : Injective p := fun t s eq => ia ((key t).symm.trans ((congrArg h eq).trans (key s)))
  exact ⟨⟨fun u => g (p u.1,u.2),g.continuous.comp ((cp.comp continuous_fst).prodMk continuous_snd)⟩,
    fun u v eq => Prod.ext (ip (congrArg Prod.fst (gi eq))) (congrArg (fun p : Circle × ℝ => p.2) (gi eq)),key⟩

/-- Once each embedded edge has a two-sided strip, its central
crosscut disks can be chosen simultaneously, disjoint from each
other, every other edge, the vertices, and the protected set. -/
theorem IncidentSkeleton.separated_crosscut_disks [CompactSpace S]
    {G : Set S} (K : IncidentSkeleton G) (δ : K.κ → ℝ)
    (dp : ∀ i, 0 < δ i) (dl : ∀ i, δ i < 1/2)
    (Q : Set S) (qc : IsClosed Q)
    (qd : ∀ i, Disjoint (edgeCore (K.a i) (δ i)) Q)
    (strip : ∀ i, ∃ F : C(I × ℝ,S), Injective F ∧ ∀ t, F (t,0) = K.a i t) :
    ∃ D : K.κ → IsotopyCell S,
      (∀ i j, i ≠ j → Disjoint (D i).A (D j).A) ∧
      (∀ i, Disjoint (D i).A (K.V ∪ Q)) ∧
      (∀ i j, i ≠ j → Disjoint (D i).A (range (K.a j))) ∧
      (∀ i, edgeCore (K.a i) (δ i) ⊆ (D i).A) ∧
      (∀ i (t : I), δ i < t.val → t.val < 1-δ i → K.a i t ∈ interior (D i).A) ∧
      (∀ i (t : I), t.val = δ i ∨ t.val = 1-δ i → K.a i t ∈ frontier (D i).A) ∧
      (∀ i, (D i).A ∩ range (K.a i) = edgeCore (K.a i) (δ i)) := by
  classical
  obtain ⟨U,uo,bu,dis,avoid,edges,_⟩ := K.separated_edge_corridors δ dp Q qc qd
  choose F fi fm using strip
  choose D ds core inter ends trace using fun i =>
    edge_strip_corridor (K.a i) (F i) (fi i) (fm i) (dp i) (dl i) (uo i) (bu i)
  exact ⟨D,fun i j ne => (dis i j ne).mono (ds i) (ds j),
    fun i => (avoid i).mono_left (ds i),
    fun i j ne => (edges i j ne).mono_left (ds i),core,inter,ends,trace⟩

end Surface.Disk
end
