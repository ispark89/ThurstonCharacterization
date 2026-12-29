/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinSeparate
public import Foundations.SurfaceTopology.Epstein.EpsteinLocalJordan

/-! # Two local sides along disjoint homotopic Jordan curves

The complement of a circle has a natural lift to the covering of side
labels. Lift a free homotopy to the circle starting at the disjoint curve.
The endpoint gives a compact lift projecting injectively. Enlarge this
lift to an open sheet and read the two labels downstairs.
-/

@[expose] public section
open Set Function Topology Surface Thurston Filter
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  {C : Set S} {p : T → S}

/-- The argument of Move.common_deck needs no simple connectivity of the
covering space when the deck transformation is given. -/
private theorem transport_deck (cov : IsCoveringMap p) {f g : ℝ → S}
    (hf : Continuous f) (pf : Periodic f 1) {v : ℝ → T}
    (cv : Continuous v) (pv : ∀ t, p (v t) = g t)
    (d : T ≃ₜ T) (over : ∀ z, p (d z) = p z)
    (step : ∀ t, d (v t) = v (t+1)) (mv : Move ∅ f g) :
    ∃ (u : C(ℝ,T)) (_a : Path (u 0) (v 0)), (∀ t, p (u t) = f t) ∧
      (∀ t, d (u t) = u (t+1)) := by
  obtain ⟨H,_,loop,start,last⟩ := mv.symm
  let a : C(I,T) := ⟨v ∘ Subtype.val,cv.comp continuous_subtypeVal⟩
  have base (s : I) : H (0,s) = p (a s) := (start s).trans (pv s).symm
  let F := cov.liftHomotopy H a base
  have proj (z : I × I) : p (F z) = H z :=
    congrFun (cov.liftHomotopy_lifts H a base) z
  have zero (s : I) : F (0,s) = a s := cov.liftHomotopy_zero H a base s
  have eq : (fun r : I => d (F (r,0))) = fun r : I => F (r,1) := by
    apply cov.eq_of_comp_eq (d.continuous.comp
      (F.continuous.comp (continuous_id.prodMk continuous_const)))
      (F.continuous.comp (continuous_id.prodMk continuous_const)) _ 0
    · change d (F (0,0)) = F (0,1)
      rw [zero,zero]
      simpa [a] using step 0
    · funext r
      change p (d (F (r,0))) = p (F (r,1))
      rw [over,proj,proj,loop]
  obtain ⟨u,⟨st,pr⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    (⟨f,hf⟩ : C(ℝ,S)) 0 (F (1,0)) ((proj (1,0)).trans (last 0))
  have onI : (fun s : I => u (s:ℝ)) = fun s : I => F (1,s) := by
    refine cov.eq_of_comp_eq (u.continuous.comp continuous_subtypeVal)
      (F.continuous.comp (continuous_const.prodMk continuous_id)) (funext fun s => ?_) 0 st
    exact (congrFun pr s.val).trans ((proj (1,s)).trans (last s)).symm
  have eq1 : d (u 0) = u 1 := by rw [st,congrFun eq 1,show u 1 = F (1,1) from congrFun onI 1]
  have su : ∀ t : ℝ, d (u t) = u (t+1) := congrFun
    (cov.eq_of_comp_eq (d.continuous.comp u.continuous)
      (u.continuous.comp (continuous_id.add continuous_const))
      (funext fun t => by
        change p (d (u t)) = p (u (t+1))
        have pr' (t : ℝ) : p (u t) = f t := congrFun pr t
        rw [over,pr',pr',pf]) 0 (by simpa using eq1))
  let b : Path (v 0) (u 0) := ⟨⟨fun t => F (t,0),
    F.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    by change F (0,0) = v 0; rw [zero]; rfl,st.symm⟩
  exact ⟨u,b.symm,congrFun pr,su⟩

private theorem sheet_on_circle [T2Space S] (cov : IsCoveringMap p)
    {f g : ℝ → S} (hf : Simple f) (hg : Simple g) (h : Free ∅ f g)
    {k : S → T} (ck : ∀ z ∈ range g, ContinuousAt k z) (pr : ∀ z ∈ range g, p (k z) = z) :
    ∃ U : Set S, IsOpen U ∧ range f ⊆ U ∧
      ∃ j : S → T, (∀ z ∈ U, ContinuousAt j z) ∧ (∀ z ∈ U, p (j z) = z) := by
  classical
  have mv : ∃ a : ℝ → S, Move ∅ f a ∧ Continuous a ∧ Periodic a 1 ∧ range a ⊆ range g := by
    rcases free_iff.mp h with e|e
    · exact ⟨_,e,hg.cont,hg.period,Subset.rfl⟩
    · exact ⟨_,e,hg.cont.comp continuous_neg,period_rev hg.period,by
        rintro _ ⟨t,rfl⟩; exact mem_range_self _⟩
  obtain ⟨a,ha,ca,pa,sa⟩ := mv
  have cv : Continuous (k ∘ a) := continuous_iff_continuousAt.mpr (fun t =>
    (ck _ (sa (mem_range_self t))).comp ca.continuousAt)
  obtain ⟨u,_,proj,step⟩ := transport_deck cov hf.cont hf.period cv
    (fun t => pr _ (sa (mem_range_self t))) (Homeomorph.refl T)
    (fun _ => rfl) (fun t => (congrArg k (pa t)).symm) ha
  have per : Periodic u 1 := fun t => (step t).symm
  have edge : InjOn p (range u) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
    obtain ⟨n,hn⟩ := hf.inj s t ((proj s).symm.trans (e.trans (proj t)))
    rw [hn]; simpa using per.zsmul n t
  have eq : p '' range u = range f := by rw [← range_comp,show p ∘ u = f from funext proj]
  have cu : IsCompact (range u) := by
    have sub : range u = u '' Icc (0:ℝ) 1 := by
      refine Subset.antisymm ?_ (image_subset_range _ _)
      rintro _ ⟨t,rfl⟩
      obtain ⟨m,⟨lo,hi⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico (zero_lt_one : (0:ℝ) < 1) t 0
      rw [zero_add] at hi
      exact ⟨_,⟨lo,hi.le⟩,(per.zsmul m).sub_eq t⟩
    rw [sub]
    exact isCompact_Icc.image u.continuous
  obtain ⟨W,o,s,inj⟩ := edge.exists_isOpen_superset cu
    (fun _ _ => cov.continuous.continuousAt) (by
      intro x _
      obtain ⟨V,v,h,i⟩ := cov.isLocalHomeomorph.isLocallyInjective x
      exact ⟨V,v.mem_nhds h,i⟩)
  have j : ∀ z, ∃ t, z ∈ p '' W → t ∈ W ∧ p t = z := by
    intro z
    by_cases b : z ∈ p '' W
    · obtain ⟨x,h,rfl⟩ := b
      exact ⟨x,fun _ => ⟨h,rfl⟩⟩
    exact ⟨u 0,fun h => (b h).elim⟩
  choose J hj using j
  have op := cov.isOpenMap _ o
  refine ⟨p '' W,op,eq.symm.subset.trans (image_mono s),J,?_,fun z h => (hj z h).2⟩
  intro z hz
  apply continuousAt_def.mpr
  intro V nv
  obtain ⟨B,sub,v,m⟩ := mem_nhds_iff.mp nv
  have nb := (cov.isOpenMap _ (o.inter v)).mem_nhds
    (show z ∈ p '' (W ∩ B) from ⟨J z,⟨(hj z hz).1,m⟩,(hj z hz).2⟩)
  filter_upwards [nb,op.mem_nhds hz] with x hx y
  obtain ⟨w,⟨wW,wB⟩,e⟩ := hx
  exact sub ((inj wW (hj x y).1 (e.trans (hj x y).2.symm)) ▸ wB)

private theorem phase_band [T2Space S] {a b : ℝ → S}
    (ha : Simple a) (hb : Simple b) (free : Free ∅ a b) (dis : Disjoint (range a) (range b))
    (cl : IsClosed (range a)) (den : Dense (range a)ᶜ)
    (V : S → Set S) (op : ∀ x, IsOpen (V x)) (mem : ∀ x, x ∈ V x)
    (f : S → S → ZMod 2) (loc : ∀ x z, z ∈ V x → z ∉ range a → ∀ᶠ t in 𝓝 z, f x t = f x z)
    (diff : ∀ x y z, z ∈ V x → z ∈ V y → ∃ i, ∀ᶠ t in 𝓝 z, t ∉ range a → f x t - f y t = i) :
    ∃ U, IsOpen U ∧ range a ⊆ U ∧ ∃ F : S → ZMod 2,
      (∀ z ∈ U, z ∉ range a → ∀ᶠ t in 𝓝 z, F t = F z) ∧
      ∀ z ∈ U, ∃ i, ∀ᶠ t in 𝓝 z, t ∉ range a → f z t - F t = i := by
  classical
  let C := range a
  have adj (x z : S) : ∃ a, z ∈ V x → ∀ᶠ t in 𝓝 z, t ∉ C → f x t - f z t = a := by
    by_cases h : z ∈ V x
    · obtain ⟨a,ha⟩ := diff x z z h (mem z)
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun m => (h m).elim⟩
  choose d hd using adj
  have cmp (x y z : S) (h : z ∈ V x) (k : z ∈ V y) (a : ZMod 2)
      (l : ∀ᶠ t in 𝓝 z, t ∉ C → f x t - f y t = a) : d x z - d y z = a := by
    obtain ⟨t,n,r,s,u⟩ := den.inter_nhds_nonempty
      ((hd x z h).and ((hd y z k).and l))
    rw [← r n,← s n,← u n]
    abel
  have compat (x y z : S) (h : z ∈ V x) (k : z ∈ V y) :
      ∀ᶠ t in 𝓝 z, d x t - d y t = d x z - d y z := by
    obtain ⟨a,l⟩ := diff x y z h k
    rw [cmp x y z h k a l]
    filter_upwards [(op x).mem_nhds h,(op y).mem_nhds k,l.eventually_nhds] with t m n e
    exact cmp x y t m n a e
  let k (z : S) : Phases.Total V d := ⟨z,-f z z⟩
  have ck (z) (hz : z ∈ range b) : ContinuousAt k z := by
    have n := disjoint_right.mp dis hz
    have m := (op z).mem_nhds (mem z)
    have ev : ∀ᶠ t in 𝓝 z, ∀ p : t ∈ V z, k t = Phases.lift V d z (-f z z) ⟨t,p⟩ := by
      filter_upwards [cl.isOpen_compl.mem_nhds n,loc z z (mem z) n] with t nt h p
      change Phases.Total.mk t (-f t t) = Phases.Total.mk t (-f z z + d z t)
      congr 1
      rw [← (hd z t p).self_of_nhds nt,h]
      abel
    apply continuousAt_def.mpr
    intro A hA
    have e : k z = Phases.lift V d z (-f z z) ⟨z,mem z⟩ := ev.self_of_nhds _
    have en := (Phases.continuous_lift V d z (-f z z)).continuousAt.preimage_mem_nhds
      (x:= (⟨z,mem z⟩ : V z)) (t := A) (by rwa [← e])
    rw [nhds_subtype_eq_comap] at en
    obtain ⟨B,hB,s⟩ := mem_comap.mp en
    filter_upwards [m,ev,hB] with t ht l h
    change k t ∈ A
    rw [l ht]
    exact s (show (⟨t,ht⟩ : V z) ∈ Subtype.val ⁻¹' B from h)
  obtain ⟨U,o,sub,j,cj,pr⟩ := sheet_on_circle
    (Phases.covering V d op compat mem) ha hb free ck (fun _ _ => rfl)
  let q (z : S) := (j z).val
  have eq (z) (h : z ∈ U) : (j z).pt = z := pr z h
  have hq (z) (h : z ∈ U) : ∀ᶠ t in 𝓝 z, q t - d z t = q z - d z z := by
    have open' := Phases.open_sheet V d op compat z {q z - d z z}
    have b := (cj _ h).preimage_mem_nhds
      (open'.mem_nhds (x := j z) ⟨by rw [eq z h]; exact mem z,by rw [eq z h]; rfl⟩)
    filter_upwards [o.mem_nhds h,b] with t ht r
    change (j t).pt ∈ V z ∧ (j t).val - d z (j t).pt = _ at r
    rw [eq t ht] at r
    exact r.2
  let F (z) := f z z + q z
  have agree (z) (m : z ∈ U) : ∃ i, ∀ᶠ t in 𝓝 z, t ∉ range a → f z t - F t = i := by
    refine ⟨-(q z - d z z),?_⟩
    filter_upwards [(op z).mem_nhds (mem z),hq z m] with t n l
    intro out
    unfold F
    rw [← l,← (hd z t n).self_of_nhds out]
    abel
  refine ⟨U,o,sub,F,fun z m n => ?_,agree⟩
  obtain ⟨i,l⟩ := agree z m
  filter_upwards [cl.isOpen_compl.mem_nhds n,loc z z (mem z) n,l] with t no g h
  have e := h no
  rw [g] at e
  exact sub_right_inj.mp (e.trans (l.self_of_nhds n).symm)

/-- A circle freely homotopic to a disjoint circle has two consistent
sides in some open neighborhood. Neither orientability nor a collar
of either circle is assumed. -/
theorem divides_of_disjoint [T2Space S] [ChartedSpace Plane S] {a b : ℝ → S}
    (ha : Simple a) (hb : Simple b) (free : Free ∅ a b)
    (dis : Disjoint (range a) (range b)) :
    ∃ U A B : Set S, IsOpen U ∧ range a ⊆ U ∧ IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧
      A ∪ B = U \ range a ∧ range a ⊆ frontier A ∧ range a ⊆ frontier B := by
  have cl := (isCompact_iff_compactSpace.mpr ha.circle.some.symm.compactSpace).isClosed
  have l : LocalSides (range a) := fun _ x _ m => local_jordan ha.circle x m
  choose V f o m L using phase_at l cl
  have den : Dense (range a)ᶜ := by
    intro z
    by_cases n : z ∈ range a
    · apply mem_closure_iff.mpr
      intro W op k
      obtain ⟨t,ht,r,_⟩ := (L z).changes z (m z) n W (op.mem_nhds k) 0
      exact ⟨t,ht,r⟩
    exact subset_closure n
  obtain ⟨U,op,sub,F,c,k⟩ := phase_band ha hb free dis cl den V o m f (fun x => (L x).const)
    (fun x y z u v => (L x).diff (L y) l ((o _).mem_nhds u) ((o _).mem_nhds v))
  let A (i : ZMod 2) := {z | z ∈ U ∧ z ∉ range a ∧ F z = i}
  have open' (i) : IsOpen (A i) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨u,n,e⟩
    filter_upwards [op.mem_nhds u,cl.isOpen_compl.mem_nhds n,c z u n] with t p q r
    exact ⟨p,q,r.trans e⟩
  have front (i) : range a ⊆ frontier (A i) := by
    intro z hz
    refine ⟨mem_closure_iff.mpr ?_,fun h => (interior_subset h).2.1 hz⟩
    intro W w p
    obtain ⟨d,h⟩ := k z (sub hz)
    obtain ⟨t,⟨r,v,b⟩,n,s⟩ := (L z).changes z (m z) hz _
      (inter_mem (w.mem_nhds p) (inter_mem (op.mem_nhds (sub hz)) h)) (d+i)
    refine ⟨t,r,v,n,?_⟩
    exact (eq_add_of_sub_eq (b n) |>.symm.trans s) |> add_left_cancel
  refine ⟨U,A 0,A 1,op,sub,open' 0,open' 1,
    disjoint_left.mpr (fun _ x y => zero_ne_one (x.2.2.symm.trans y.2.2)),?_,front 0,front 1⟩
  ext z
  constructor
  · rintro (h|h) <;> exact ⟨h.1,h.2.1⟩
  · rintro ⟨u,n⟩
    exact (show ∀ i : ZMod 2, i = 0 ∨ i = 1 by decide) (F z) |>.imp
      (fun e => ⟨u,n,e⟩) (fun e => ⟨u,n,e⟩)


end Surface.Epstein
end
#print axioms Surface.Epstein.divides_of_disjoint

