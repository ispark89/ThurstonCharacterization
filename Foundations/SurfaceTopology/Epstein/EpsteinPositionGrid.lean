/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinPositionArc

/-! # Transverse arcs in an open disk -/
@[expose] public section
open Surface.Bigon
open Set Function Surface Thurston Topology Filter
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.Position
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {D U A B : Set S} {x y z : S}


variable {X Y : Set ℝ} {e : OpenPartialHomeomorph S (ℝ × ℝ)}

structure Box (e : OpenPartialHomeomorph S (ℝ × ℝ)) (X Y : Set ℝ) (D U : Set S) (x : S) : Prop where
  ox : IsOpen X
  oy : IsOpen Y
  cx : OrdConnected X
  cy : OrdConnected Y
  tgt : X ×ˢ Y ⊆ e.target
  good : ∀ u ∈ X ×ˢ Y, e.symm u ∈ U ∧ e.symm u ≠ x
  core : ∀ u ∈ X ×ˢ Y, e.symm u ∈ D ↔ u.1 = 0

theorem Box.horiz (b : Box e X Y D U x) {p q t : ℝ}
    (hp : p ∈ X) (hq : q ∈ X) (pt : p ≠ 0) (qt : q ≠ 0) (ht : t ∈ Y) :
    CrossesLocally ((fun r => e.symm (r,t)) '' uIcc p q) D := by
  rintro _ ⟨⟨r,hr,rfl⟩,hd⟩
  have m (u) (h : u ∈ uIcc p q) : (u,t) ∈ X ×ˢ Y := ⟨b.cx.uIcc_subset hp hq h,ht⟩
  have z : r = 0 := (b.core _ (m _ hr)).mp hd
  have n : uIcc p q ∈ 𝓝 r := by
    apply Icc_mem_nhds
    · exact lt_of_le_of_ne hr.1 (by rw [z]; exact (min_choice p q).elim (by rintro h; rwa [h]) (by rintro h; rwa [h]))
    · exact lt_of_le_of_ne hr.2 (by rw [z]; exact (max_choice p q).elim (by rintro h; rwa [h,ne_comm]) (by rintro h; rwa [h,ne_comm]))
  let w := e.transHomeomorph (Homeomorph.subRight (0,t))
  have a := e.map_target (b.tgt (m _ hr))
  have u := e.right_inv (b.tgt (m _ hr))
  have ew : w (e.symm (r,t)) = (0,0) := by
    change e (e.symm (r,t)) - (0,t) = _
    rw [u,z]; exact sub_self _
  refine ⟨w,a,ew,?_,?_⟩
  · have n' := (e.continuousAt a).fst.preimage_mem_nhds (show uIcc p q ∈ 𝓝 (e (e.symm (r,t))).1 from by rwa [u])
    filter_upwards [e.open_source.mem_nhds a,n'] with y hy k
    change _ ↔ (e y).2 - t = 0
    rw [sub_eq_zero]
    constructor
    · rintro ⟨v,hv,rfl⟩
      rw [e.right_inv (b.tgt (m v hv))]
    · intro g
      exact ⟨(e y).1,k,by rw [← g]; exact e.left_inv hy⟩
  · have n' := (e.continuousAt a).preimage_mem_nhds
      (show X ×ˢ Y ∈ 𝓝 (e (e.symm (r,t))) by rw [u]; exact (b.ox.prod b.oy).mem_nhds (m _ hr))
    filter_upwards [e.open_source.mem_nhds a,n'] with y hy k
    change _ ↔ (e y).1 - 0 = 0
    rw [sub_zero,← b.core _ k,e.left_inv hy]

variable [T2Space S]

theorem Box.vertical (b : Box e X Y D U x) {p t h : ℝ}
    (hp : p ∈ X) (pt : p ≠ 0) (ht : t ∈ Y) (hh : h ∈ Y) (hx : x ∉ D)
    {a : Path x (e.symm (p,t))} (ia : Injective a) (sub : range a ⊆ U)
    (ca : CrossesLocally (range a) D) :
    ∃ c : Path x (e.symm (p,h)), Injective c ∧ range c ⊆ U ∧ CrossesLocally (range c) D ∧
      range c ∩ D ⊆ range a := by
  let f (r : ℝ) := e.symm (p,r)
  have m (r) (u : r ∈ uIcc t h) : (p,r) ∈ X ×ˢ Y := ⟨hp,b.cy.uIcc_subset ht hh u⟩
  have cf : ContinuousOn f (uIcc t h) := e.continuousOn_symm.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun r u => b.tgt (m r u))
  have fi : InjOn f (uIcc t h) := fun _ k _ l g => congrArg Prod.snd
    (e.symm.injOn (b.tgt (m _ k)) (b.tgt (m _ l)) g)
  have no : ∀ v ∈ f '' uIcc t h, v ∉ D := by
    rintro _ ⟨r,u,rfl⟩ d
    exact pt ((b.core _ (m _ u)).mp d)
  obtain ⟨c,i,s,r,u⟩ := add_segment ia sub ca cf fi rfl
    (fun v h' => b.good _ (m v h')) (miss no) (fun v _ => no v)
    hx (no _ ⟨h,right_mem_uIcc,rfl⟩)
  exact ⟨c,i,s,r,fun v hv => (u hv.1).resolve_right (fun e' => no _ e' hv.2)⟩

theorem Box.join (b : Box e X Y D U x) {p q t s : ℝ}
    (hp : p ∈ X) (hq : q ∈ X) (pt : p ≠ 0) (qt : q ≠ 0) (ht : t ∈ Y) (hs : s ∈ Y)
    (hx : x ∉ D) (k : IsCompact D) (r : Reach D U x (e.symm (p,t))) :
    Reach D U x (e.symm (q,s)) := by
  obtain ⟨a,ia,sub,ca⟩ := r
  obtain ⟨l,u,⟨lt,tu⟩,lu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (b.oy.mem_nhds ht)
  have fin := ca.finite (isCompact_range a.continuous) k
  obtain ⟨h,hw,off⟩ := (Ioo_infinite (lt.trans tu)).exists_notMem_finite
    (fin.image (fun v => (e v).2))
  have hh := lu hw
  obtain ⟨c,i,j,g,m⟩ := b.vertical hp pt ht hh hx ia sub ca
  let f (r : ℝ) := e.symm (r,h)
  have ok (r) (u : r ∈ uIcc p q) : (r,h) ∈ X ×ˢ Y := ⟨b.cx.uIcc_subset hp hq u,hh⟩
  have cf : ContinuousOn f (uIcc p q) := e.continuousOn_symm.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun r u => b.tgt (ok r u))
  have fi : InjOn f (uIcc p q) := fun _ k _ l g => congrArg Prod.fst
    (e.symm.injOn (b.tgt (ok _ k)) (b.tgt (ok _ l)) g)
  have sep : ∀ v ∈ range c, v ∈ f '' uIcc p q → v ∉ D := by
    rintro _ hv ⟨z,hz,rfl⟩ d
    exact off ⟨_,⟨m ⟨hv,d⟩,d⟩,congrArg Prod.snd (e.right_inv (b.tgt (ok _ hz)))⟩
  obtain ⟨a',i',j',g',_⟩ := add_segment i j g cf fi rfl (fun v h' => b.good _ (ok v h'))
    (b.horiz hp hq pt qt hh) sep hx (fun d => qt ((b.core _ ⟨hq,hh⟩).mp d))
  obtain ⟨c',i'',j'',g'',_⟩ := b.vertical hq qt hh hs hx i' j' g'
  exact ⟨c',i'',j'',g''⟩

variable [ChartedSpace Plane S]

private theorem straight (j : Nonempty (D ≃ₜ Circle)) (z : S) :
    ∃ e : OpenPartialHomeomorph S (ℝ × ℝ), z ∈ e.source ∧
      ∀ᶠ y in 𝓝 z, y ∈ D ↔ (e y).1 = 0 := by
  by_cases h : z ∈ D
  · obtain ⟨e,m,_,q⟩ := local_jordan_chart j h
    exact ⟨e,m,q⟩
  let u := Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.trans
    Complex.equivRealProdCLM.toHomeomorph
  let c := (chartAt Plane z).transHomeomorph u
  let e := c.transHomeomorph (Homeomorph.addRight ((1,0)-c z))
  have ez : e z = (1,0) := by change c z + ((1,0) - c z) = _; abel
  have m : z ∈ e.source := mem_chart_source Plane z
  have cl := (isCompact_iff_compactSpace.mpr j.some.symm.compactSpace).isClosed
  have n : (e z).1 ∈ ({0}ᶜ : Set ℝ) := by rw [ez]; exact one_ne_zero
  refine ⟨e,m,?_⟩
  filter_upwards [cl.isOpen_compl.mem_nhds h,(e.continuousAt m).fst.preimage_mem_nhds
    (isOpen_compl_singleton.mem_nhds n)] with y hy h'
  exact iff_of_false hy h'

private theorem local_reach (j : Nonempty (D ≃ₜ Circle)) (hx : x ∉ D)
    {W : Set S} (o : IsOpen W) (s : W ⊆ U) (out : x ∉ W) {z : S} (m : z ∈ W) :
    ∃ V : Set S, IsOpen V ∧ z ∈ V ∧ V ⊆ W ∧
      ∀ p ∈ V, p ∉ D → Reach D U x p → ∀ q ∈ V, q ∉ D → Reach D U x q := by
  obtain ⟨e,src,core⟩ := straight j z
  have t := e.map_source src
  have pre : e.symm ⁻¹' (W ∩ {y | y ∈ D ↔ (e y).1 = 0}) ∈ 𝓝 (e z) :=
    (e.continuousAt_symm t).preimage_mem_nhds (by rw [e.left_inv src]; exact inter_mem (o.mem_nhds m) core)
  obtain ⟨A,a,B,b,k⟩ := mem_nhds_prod_iff.mp (inter_mem (e.open_target.mem_nhds t) pre)
  obtain ⟨l,r,h,g⟩ := mem_nhds_iff_exists_Ioo_subset.mp a
  obtain ⟨u,v,q,w⟩ := mem_nhds_iff_exists_Ioo_subset.mp b
  have small := (Set.prod_mono g w).trans k
  let L := Ioo l r ×ˢ Ioo u v
  have tgt : L ⊆ e.target := small.trans inter_subset_left
  have box : Box e (Ioo l r) (Ioo u v) D U x := by
    refine ⟨isOpen_Ioo,isOpen_Ioo,ordConnected_Ioo,ordConnected_Ioo,tgt,?_,?_⟩
    · intro y hy
      have n := (small hy).2.1
      exact ⟨s n,fun i => out (i ▸ n)⟩
    · intro y hy
      have n : e.symm y ∈ D ↔ (e (e.symm y)).1 = 0 := (small hy).2.2
      rwa [e.right_inv (tgt hy)] at n
  refine ⟨e.symm '' L,e.symm.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) tgt,
    ⟨e z,⟨h,q⟩,e.left_inv src⟩,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (small hp).2.1
  · rintro _ ⟨p,hp,rfl⟩ np j' _ ⟨q,hq,rfl⟩ nq
    exact box.join hp.1 hq.1 (mt (box.core _ hp).mpr np) (mt (box.core _ hq).mpr nq)
      hp.2 hq.2 hx (isCompact_iff_compactSpace.mpr j.some.symm.compactSpace) j'

theorem global_reach (j : Nonempty (D ≃ₜ Circle)) (hx : x ∉ D)
    {W : Set S} (o : IsOpen W) (s : W ⊆ U) (out : x ∉ W) (c : IsPreconnected W)
    (hy : y ∈ W) (ny : y ∉ D) (r : Reach D U x y)
    (hz : z ∈ W) (nz : z ∉ D) : Reach D U x z := by
  let R := {v | v ∈ W ∧ v ∉ D ∧ Reach D U x v}
  have k {v : S} (hv : v ∈ W) (m : v ∈ closure R) :
      v ∈ interior (closure R) ∧ (v ∉ D → Reach D U x v) := by
    obtain ⟨V,op,p,w,g⟩ := local_reach j hx o s out hv
    obtain ⟨a,ha,_,na,ra⟩ := mem_closure_iff.mp m V op p
    have sub : V \ D ⊆ R := fun u h => ⟨w h.1,h.2,g a ha na ra u h.1 h.2⟩
    refine ⟨mem_interior_iff_mem_nhds.mpr (mem_of_superset (op.mem_nhds p) ?_),g a ha na ra v p⟩
    intro u hu
    by_cases f : u ∈ D
    · apply mem_closure_iff.mpr
      intro E oe me
      obtain ⟨V',A,B,_,_,q,_,_,a,_,_,parts,_,_⟩ :=
        local_jordan j f ((oe.inter op).mem_nhds ⟨me,hu⟩)
      obtain ⟨w,hw⟩ := a.nonempty
      have d := parts.subset (Or.inl hw)
      exact ⟨w,(q d.1).1,sub ⟨(q d.1).2,d.2⟩⟩
    exact subset_closure (sub ⟨hu,f⟩)
  have m : W ⊆ interior (closure R) :=
    c.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset)
      (fun _ h => or_iff_not_imp_right.mpr fun n => (k h (not_not.mp n)).1)
      ⟨y,hy,(k hy (subset_closure (show y ∈ R from ⟨hy,ny,r⟩))).1⟩
  exact (k hz (interior_subset (m hz))).2 nz

end Surface.Epstein.Position
end

