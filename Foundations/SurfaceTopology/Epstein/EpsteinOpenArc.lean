/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Bigon.SurfaceReturn

/-! # Components of the trace of a Jordan curve in an open set

For two or more omissions, the two endpoints of a component are
distinct. The component itself is parametrized by the open interval
and its endpoints lie on the frontier of the open set. -/
@[expose] public section
open Set Function Topology Filter Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] [T2Space S] {C U : Set S}

theorem walk_open {f : ℝ → S} (hf : Simple f) {J : Set ℝ} (o : IsOpen J) :
    ∃ V : Set S, IsOpen V ∧ ∀ y ∈ range f, y ∈ V ↔ y ∈ f '' J := by
  obtain ⟨V,ov,e⟩ := isOpen_induced_iff.mp (hf.cover.isOpenMap J o)
  refine ⟨V,ov,?_⟩
  rintro _ ⟨t,rfl⟩
  change rangeFactorization f t ∈ Subtype.val ⁻¹' V ↔ _
  rw [e]
  exact ⟨by rintro ⟨a,ha,k⟩; exact ⟨a,ha,congrArg (fun z : range f => z.val) k⟩,
    by rintro ⟨a,ha,k⟩; exact ⟨a,ha,Subtype.ext k⟩⟩

theorem arc_near (h : Nonempty (C ≃ₜ Circle)) (o : IsOpen U) {x : S} (hx : x ∈ C ∩ U) :
    ∀ᶠ y in 𝓝 x, y ∈ C → y ∈ connectedComponentIn (C ∩ U) x := by
  let f := walk h.some.symm
  have hf : Simple f := walk_simple _
  have hr : range f = C := walk_range _
  obtain ⟨t,rfl⟩ := hr.symm.subset hx.1
  obtain ⟨a,b,ht,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((o.preimage hf.cont).mem_nhds (show t ∈ f ⁻¹' U from hx.2))
  obtain ⟨V,ov,eq⟩ := walk_open hf (show IsOpen (Ioo a b) from isOpen_Ioo)
  have vt := (eq _ (mem_range_self t)).mpr (mem_image_of_mem _ ht)
  have inc : f '' Ioo a b ⊆ C ∩ U := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨hr.subset (mem_range_self _),sub hy⟩
  filter_upwards [ov.mem_nhds vt] with y hy hcy
  exact (isPreconnected_Ioo.image _ hf.cont.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ ht) inc ((eq y (hr.symm.subset hcy)).mp hy)

theorem open_arc (h : Nonempty (C ≃ₜ Circle)) (o : IsOpen U) (miss : (C \ U).Nontrivial)
    {x : S} (hx : x ∈ C ∩ U) :
    ∃ a : I → S, Continuous a ∧ Injective a ∧ a 0 ∈ frontier U ∧ a 1 ∈ frontier U ∧
      a '' Ioo (0:I) 1 = connectedComponentIn (C ∩ U) x ∧ range a ⊆ C := by
  let f := walk h.some.symm
  have hf : Simple f := walk_simple _
  have hr : range f = C := walk_range _
  obtain ⟨t,rfl⟩ := hr.symm.subset hx.1
  obtain ⟨p,hp⟩ := miss.nonempty
  obtain ⟨s,rfl⟩ := hr.symm.subset hp.1
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico (zero_lt_one : (0:ℝ) < 1) s t
  let z := s - k • (1:ℝ)
  have zm : z ∈ Ico t (t + 1) := hk
  have nz : f z ∉ U := ((hf.period.zsmul k).sub_eq s).symm ▸ hp.2
  have nz' : f (z - 1) ∉ U := (hf.period.sub_eq z).symm ▸ nz
  have c := o.isClosed_compl.preimage hf.cont
  obtain ⟨l,⟨⟨zl,lt'⟩,nl⟩,ml⟩ := (isCompact_Icc.inter_right c).exists_isGreatest
    (s := Icc (z - 1) t ∩ f ⁻¹' Uᶜ) ⟨z-1,⟨le_rfl,by linarith [zm.2]⟩,nz'⟩
  obtain ⟨r,⟨⟨tr,rz⟩,nr⟩,mr⟩ := (isCompact_Icc.inter_right c).exists_isLeast
    (s := Icc t z ∩ f ⁻¹' Uᶜ) ⟨z,⟨zm.1,le_rfl⟩,nz⟩
  have ht : t ∈ Ioo l r :=
    ⟨lt'.lt_of_ne (fun e => nl (e.symm ▸ hx.2)), tr.lt_of_ne (fun e => nr (e ▸ hx.2))⟩
  have lr := ht.1.trans ht.2
  have safe {y} (hy : y ∈ Ioo l r) : f y ∈ U := by
    by_contra n
    rcases le_total y t with yt|ty
    · exact hy.1.not_ge (ml ⟨⟨zl.trans hy.1.le,yt⟩,n⟩)
    · exact hy.2.not_ge (mr ⟨⟨ty,hy.2.le.trans rz⟩,n⟩)
  have hit : (range f ∩ Uᶜ).Nontrivial := by rw [hr]; exact miss
  have gap := (hf.surface_gap_lt_period hit lr (fun _ h n => n (safe h))).1
  have inj : InjOn f (Icc l r) := by
    intro y hy w hw hw'
    obtain ⟨n,e⟩ := hf.inj y w hw'
    have u : n < 1 := by
      have v : (n:ℝ) < 1 := by linarith [hy.2,hw.1]
      exact_mod_cast v
    have d : (-1:ℤ) < n := by
      have v : (-1:ℝ) < n := by linarith [hw.2,hy.1]
      exact_mod_cast v
    rw [show n = 0 by omega,Int.cast_zero,add_zero] at e
    exact e
  have safe' : f '' Ioo l r ⊆ C ∩ U := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨hr.subset (mem_range_self _),safe hy⟩
  let K := connectedComponentIn (C ∩ U) (f t)
  have comp : f '' Ioo l r = K := by
    refine Subset.antisymm ((isPreconnected_Ioo.image _ hf.cont.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ ht) safe') ?_
    let A := f '' Icc l r
    obtain ⟨V,ov,eq⟩ := walk_open hf (show IsOpen (Ioo l r) from isOpen_Ioo)
    have cl : IsClosed A := (isCompact_Icc.image hf.cont).isClosed
    have sk : K ⊆ C ∩ U := connectedComponentIn_subset _ _
    have av : K ∩ A ⊆ V := by
      rintro _ ⟨m,y,hy,rfl⟩
      exact (eq _ (mem_range_self _)).mpr ⟨y,⟨hy.1.lt_of_ne (fun e => nl (e.symm ▸ (sk m).2)),
        hy.2.lt_of_ne (fun e => nr (e ▸ (sk m).2))⟩,rfl⟩
    have kv : K ⊆ V ∪ Aᶜ := by
      intro y hy
      by_cases a : y ∈ A
      · exact Or.inl (av ⟨hy,a⟩)
      · exact Or.inr a
    have near : f t ∈ V := (eq _ (mem_range_self t)).mpr (mem_image_of_mem _ ht)
    have vc : K ⊆ V := by
      intro y hy
      by_contra n
      obtain ⟨z,hz,hv,ha⟩ := (show IsPreconnected K from isPreconnected_connectedComponentIn) _ _ ov cl.isOpen_compl kv
        ⟨_,mem_connectedComponentIn hx,near⟩ ⟨y,hy,(kv hy).resolve_left n⟩
      exact ha (image_mono Ioo_subset_Icc_self ((eq _ (hr.symm.subset (sk hz).1)).mp hv))
    exact fun _ h => (eq _ (hr.symm.subset (sk h).1)).mp (vc h)
  have boundary {y : ℝ} (hy : y ∈ Icc l r) (n : f y ∉ U) : f y ∈ frontier U := by
    refine ⟨closure_mono (safe'.trans inter_subset_right)
      (mem_closure_image hf.cont.continuousAt ?_),fun k => n (interior_subset k)⟩
    rwa [closure_Ioo lr.ne]
  let v (s : I) := l + (r-l)*s.val
  have iv : Injective v := fun _ _ e =>
    Subtype.ext (mul_left_cancel₀ (sub_ne_zero.mpr lr.ne') (add_left_cancel e))
  have mv (s : I) : v s ∈ Icc l r := by
    unfold v; constructor <;> nlinarith [s.property.1,s.property.2]
  have vm : v '' Ioo (0:I) 1 = Ioo l r := by
    ext y
    constructor
    · rintro ⟨s,⟨a,b⟩,rfl⟩
      change 0 < s.val at a
      change s.val < 1 at b
      unfold v; constructor <;> nlinarith
    · rintro ⟨a,b⟩
      have w : (y-l)/(r-l) ∈ Ioo (0:ℝ) 1 :=
        ⟨div_pos (by linarith) (by linarith),(div_lt_one (by linarith)).mpr (by linarith)⟩
      refine ⟨⟨_,Ioo_subset_Icc_self w⟩,⟨w.1,w.2⟩,?_⟩
      dsimp [v]; field_simp; ring
  refine ⟨f ∘ v,hf.cont.comp (by unfold v; fun_prop),fun a b e => iv (inj (mv a) (mv b) e),
    ?_,?_,by rw [image_comp,vm,comp],?_⟩
  · simpa [v] using boundary (left_mem_Icc.mpr lr.le) nl
  · simpa [v] using boundary (right_mem_Icc.mpr lr.le) nr
  · rintro _ ⟨s,rfl⟩
    exact hr.subset (mem_range_self _)

end Surface.Epstein
end
