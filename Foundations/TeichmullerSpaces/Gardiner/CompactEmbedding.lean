/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SmoothIsotopyExtension
@[expose] public section

/-! # From embeddings on a compact set to an ambient smooth isotopy

A family of spatial C¹ maps need only be one-to-one on K. The derivative
bound near the diagonal and compactness of the pairs in K provide a single
neighborhood where all members are embeddings. -/
open Set Filter Metric Topology Function
open scoped unitInterval NNReal
noncomputable section
namespace Teichmuller.Gardiner

theorem ChartPositive.open_restriction {U : Set ℂ} {f : ℂ → ℂ} (op : IsOpen U)
    (pos : ∀ x ∈ U, ChartPositive f x) : IsOpenMap (U.domRestrict f) := by
  rw [isOpenMap_iff_nhds_le]
  intro x
  have hx := pos x.val x.property
  let L := ((fderiv ℝ f x.val).toLinearMap.equivOfDetNeZero
    (chartPositive_iff.mp hx).2.ne').toContinuousLinearEquiv
  have df : HasFDerivAt f (L : ℂ →L[ℝ] ℂ) x.val :=
    (hx.1.differentiableAt one_ne_zero).hasFDerivAt
  have eq := (hx.1.hasStrictFDerivAt df one_ne_zero).map_nhds_eq_of_equiv
  change 𝓝 (f x.val) ≤ map (f ∘ Subtype.val) (𝓝 x)
  rw [← Filter.map_map,op.isOpenEmbedding_subtypeVal.map_nhds_eq,eq]

theorem embedding_of_positive {U : Set ℂ} (f : ℂ → ℂ) (op : IsOpen U)
    (inj : InjOn f U) (pos : ∀ x ∈ U, ChartPositive f x) :
    ∃ a : OpenPartialHomeomorph ℂ ℂ, ⇑a = f ∧ a.source = U :=
  ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (inj.toPartialEquiv f U)
    (show ContinuousOn f U from fun x hx => (pos x hx).1.continuousAt.continuousWithinAt)
    (ChartPositive.open_restriction op pos) op,rfl,rfl⟩

private theorem local_separation (F : I → ℂ → ℂ) (t : I) (x : ℂ)
    (pos : ChartPositive (F t) x)
    (cd : ContinuousAt (fun p : I × ℂ => fderiv ℝ (F p.1) p.2) (t,x))
    (reg : ∀ᶠ p : I × ℂ in 𝓝 (t,x), ContDiffAt ℝ 1 (F p.1) p.2) :
    ∀ᶠ p : I × ℂ × ℂ in 𝓝 (t,x,x), F p.1 p.2.1 = F p.1 p.2.2 → p.2.1 = p.2.2 := by
  let L := ((fderiv ℝ (F t) x).toLinearMap.equivOfDetNeZero
    (chartPositive_iff.mp pos).2.ne').toContinuousLinearEquiv
  let a := (L : ℂ →L[ℝ] ℂ)
  have p := inv_pos.mpr L.nnNorm_symm_pos
  obtain ⟨k,hk,sk⟩ := exists_between p
  have near : ∀ᶠ u : I × ℂ in 𝓝 (t,x), ‖fderiv ℝ (F u.1) u.2 - a‖ < (k:ℝ) :=
    (cd.sub (continuousAt_const (y := a))).norm.eventually
      (gt_mem_nhds (by
        change ‖fderiv ℝ (F t) x - fderiv ℝ (F t) x‖ < (k:ℝ)
        simpa using (show (0:ℝ) < k from hk)))
  obtain ⟨T,hT,V,hV,bound⟩ := mem_nhds_prod_iff.mp (near.and reg)
  obtain ⟨r,hr,sr⟩ := Metric.mem_nhds_iff.mp hV
  have inj (s : I) (hs : s ∈ T) : InjOn (F s) (ball x r) := by
    have ok (y : ℂ) (hy : y ∈ ball x r) :
        ‖fderiv ℝ (F s) y - a‖ < (k:ℝ) ∧ ContDiffAt ℝ 1 (F s) y :=
      bound (a := (s,y)) ⟨hs,sr hy⟩
    have df (y : ℂ) (hy : y ∈ ball x r) := (ok y hy).2.differentiableAt one_ne_zero
    have approx : ApproximatesLinearOn (F s) (L : ℂ →L[ℝ] ℂ) (ball x r) k := by
      apply LipschitzOnWith.approximatesLinearOn
      refine (convex_ball x r).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (fun y hy => (df y hy).sub (a.differentiableAt)) ?_
      intro y hy
      rw [fderiv_sub (df y hy) a.differentiableAt,a.fderiv]
      exact (ok y hy).1.le
    exact approx.injOn (.inr sk)
  have ub : T ×ˢ (ball x r ×ˢ ball x r) ∈ 𝓝 (t,x,x) :=
    prod_mem_nhds hT (prod_mem_nhds (ball_mem_nhds _ hr) (ball_mem_nhds _ hr))
  filter_upwards [ub] with v hv
  exact inj _ hv.1 hv.2.1 hv.2.2


/-- It suffices to verify injectivity and the sign of the Jacobian on
the compact set itself, provided the family is C¹ in space near it. -/
theorem common_embedding_neighborhood (F : I → ℂ → ℂ) {V K W : Set ℂ}
    (op : IsOpen V) (cp : IsCompact K) (sub : K ⊆ V)
    (ow : IsOpen W) (target : ∀ t, MapsTo (F t) K W)
    (pos : ∀ t, ∀ x ∈ K, ChartPositive (F t) x) (inj : ∀ t, InjOn (F t) K)
    (reg : ∀ t, ∀ x ∈ V, ContDiffAt ℝ 1 (F t) x)
    (c : ContinuousOn (fun p : I × ℂ => F p.1 p.2) (univ ×ˢ V))
    (d : ContinuousOn (fun p : I × ℂ => fderiv ℝ (F p.1) p.2) (univ ×ˢ V)) :
    ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧ U ⊆ V ∧
      (∀ t, MapsTo (F t) U W) ∧ (∀ t, ∀ x ∈ U, ChartPositive (F t) x) ∧
      ∀ t, InjOn (F t) U := by
  have nb (t : I) (x : ℂ) (hx : x ∈ K) : univ ×ˢ V ∈ 𝓝 (t,x) :=
    (isOpen_univ.prod op).mem_nhds ⟨mem_univ _,sub hx⟩
  let A : Set (I × ℂ × ℂ) :=
    {p | F p.1 p.2.1 = F p.1 p.2.2 → p.2.1 = p.2.2}
  have sep : A ∈ 𝓝ˢ ((univ : Set I) ×ˢ (K ×ˢ K)) := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro ⟨t,x,y⟩ ⟨_,hx,hy⟩
    by_cases h : x = y
    · subst y
      exact local_separation F t x (pos t x hx) (d.continuousAt (nb t x hx))
        ((eventually_mem_set.mpr (nb t x hx)).mono fun p hp => reg p.1 _ hp.2)
    have cx : ContinuousAt (fun p : I × ℂ × ℂ => F p.1 p.2.1) (t,x,y) :=
      (c.continuousAt (nb t x hx)).comp (x := (t,x,y)) (g := fun p : I × ℂ => F p.1 p.2) (f := fun p : I × ℂ × ℂ => (p.1,p.2.1))
        (by fun_prop)
    have cy : ContinuousAt (fun p : I × ℂ × ℂ => F p.1 p.2.2) (t,x,y) :=
      (c.continuousAt (nb t y hy)).comp (x := (t,x,y)) (g := fun p : I × ℂ => F p.1 p.2) (f := fun p : I × ℂ × ℂ => (p.1,p.2.2))
        (by fun_prop)
    have ne : F t x ≠ F t y := fun a => h (inj t hx hy a)
    have ev := (cx.sub cy).eventually (isClosed_singleton.isOpen_compl.eventually_mem
      (show F t x - F t y ∈ ({0} : Set ℂ)ᶜ from sub_ne_zero.mpr ne))
    exact ev.mono fun _ hd eq => (hd (sub_eq_zero.mpr eq)).elim
  rw [isCompact_univ.nhdsSet_prod_eq (cp.prod cp),cp.nhdsSet_prod_eq cp] at sep
  obtain ⟨T,hT,L,hL,sep'⟩ := Filter.mem_prod_iff.mp sep
  obtain ⟨B,hB,D,hD,bd⟩ := Filter.mem_prod_iff.mp hL
  let P : Set (I × ℂ) := {p | F p.1 p.2 ∈ W ∧ 0 < (fderiv ℝ (F p.1) p.2).det}
  have nv : P ∈ 𝓝ˢ ((univ : Set I) ×ˢ K) := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro ⟨t,x⟩ ⟨_,hx⟩
    exact ((c.continuousAt (nb t x hx)).eventually (ow.eventually_mem (target t hx))).and
      ((ContinuousLinearMap.continuous_det.continuousAt.comp (d.continuousAt (nb t x hx))).eventually
        (lt_mem_nhds (chartPositive_iff.mp (pos t x hx)).2))
  rw [isCompact_univ.nhdsSet_prod_eq cp] at nv
  obtain ⟨R,hR,E,hE,pe⟩ := Filter.mem_prod_iff.mp nv
  obtain ⟨U,uo,ku,us⟩ := mem_nhdsSet_iff_exists.mp
    (inter_mem (op.mem_nhdsSet.mpr sub) (inter_mem hE (inter_mem hB hD)))
  have uv : U ⊆ V := us.trans inter_subset_left
  have pU (t : I) (x : ℂ) (hx : x ∈ U) : (t,x) ∈ P :=
    pe ⟨subset_of_mem_nhdsSet hR (mem_univ t),(us hx).2.1⟩
  have positive (t : I) (x : ℂ) (hx : x ∈ U) : ChartPositive (F t) x :=
    chartPositive_iff.mpr ⟨reg t _ (uv hx),(pU t x hx).2⟩
  have inject (t : I) : InjOn (F t) U := by
    intro x hx y hy
    exact (show (t,x,y) ∈ A from sep' ⟨subset_of_mem_nhdsSet hT (mem_univ t),
      bd ⟨(us hx).2.2.1,(us hy).2.2.2⟩⟩)
  exact ⟨U,uo,ku,uv,fun t x hx => (pU t x hx).1,positive,inject⟩

/-- It suffices to verify injectivity and the sign of the Jacobian on
the compact set itself, provided the family is C¹ in space near it. -/
theorem compact_isotopy_extension (F : I → ℂ → ℂ) {V K W : Set ℂ}
    (op : IsOpen V) (cp : IsCompact K) (sub : K ⊆ V)
    (ow : IsOpen W) (target : ∀ t, MapsTo (F t) K W)
    (pos : ∀ t, ∀ x ∈ K, ChartPositive (F t) x) (inj : ∀ t, InjOn (F t) K)
    (reg : ∀ t, ∀ x ∈ V, ContDiffAt ℝ 1 (F t) x)
    (c : ContinuousOn (fun p : I × ℂ => F p.1 p.2) (univ ×ˢ V))
    (d : ContinuousOn (fun p : I × ℂ => fderiv ℝ (F p.1) p.2) (univ ×ˢ V)) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ x, ChartPositive g x) ∧ (∀ x ∉ W, g x = x) ∧
      ∀ w ∈ K, (g ∘ F 0) =ᶠ[𝓝 w] F 1 := by
  obtain ⟨U,uo,ku,uv,pU,positive,inject⟩ :=
    common_embedding_neighborhood F op cp sub ow target pos inj reg c d
  choose a ha hs using fun t => embedding_of_positive (F t) uo (inject t) (positive t)
  have into : univ ×ˢ U ⊆ (univ : Set I) ×ˢ V := fun _ h => ⟨h.1,uv h.2⟩
  have cc : ContinuousOn (fun p : I × ℂ => a p.1 p.2) (univ ×ˢ U) := by
    simp only [ha]
    exact c.mono into
  have dd : ContinuousOn (fun p : I × ℂ => fderiv ℝ (⇑(a p.1)) p.2) (univ ×ˢ U) := by
    simp only [ha]
    exact d.mono into
  have h := smooth_isotopy_extension a uo cp ku (fun t => (hs t).symm ▸ Subset.rfl)
    (W := W) (fun t x hx => by rw [ha]; exact pU t hx)
    (fun t x hx => by rw [ha]; exact positive t x hx) cc dd
  simpa only [ha] using h


theorem embedding_near_segment (q : ℂ → ℂ)
    (pos : ∀ t ∈ Icc (0:ℝ) 1, ChartPositive q t)
    (inj : InjOn (fun t : ℝ => q t) (Icc 0 1)) :
    ∃ h : OpenPartialHomeomorph ℂ ℂ, ⇑h = q ∧ ∀ t ∈ Icc (0:ℝ) 1, (t:ℂ) ∈ h.source := by
  let K := Complex.ofReal '' Icc (0:ℝ) 1
  let V := {w | ChartPositive q w}
  have op : IsOpen V := isOpen_iff_mem_nhds.mpr fun _ h => ChartPositive.eventually h
  have sub : K ⊆ V := image_subset_iff.mpr fun _ ht => pos _ ht
  have cp : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have iq : InjOn q K := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    exact congrArg Complex.ofReal (inj hx hy h)
  have c : ContinuousOn q V := fun _ hx =>
    (show ChartPositive q _ from hx).1.continuousAt.continuousWithinAt
  have d : ContinuousOn (fderiv ℝ q) V := fun _ hx =>
    ((show ChartPositive q _ from hx).1.continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨U,uo,ku,_,_,pu,iu⟩ := common_embedding_neighborhood (fun _ => q)
    op cp sub isOpen_univ (fun _ _ _ => mem_univ _) (fun _ _ hx => sub hx)
    (fun _ => iq) (fun _ _ hx => (show ChartPositive q _ from hx).1)
    (c.comp continuous_snd.continuousOn fun _ hx => hx.2)
    (d.comp continuous_snd.continuousOn fun _ hx => hx.2)
  obtain ⟨a,ha,hs⟩ := embedding_of_positive q uo (iu 0) (pu 0)
  exact ⟨a,ha,fun _ ht => hs.symm ▸ ku (mem_image_of_mem _ ht)⟩

end Teichmuller.Gardiner
end
