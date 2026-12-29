/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.InitialRepresentative
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extending an isotopy of planar C¹ embeddings near a compact set

A short part of the isotopy is extended by multiplying the displacement in
the initial image chart by a fixed cutoff. Joint continuity of the spatial
derivative suffices to control this extension on the cutoff's compact support.
Connectedness in the parameter then yields the full extension.
-/

@[expose] public section
open Set Filter Topology Metric
open scoped Manifold ContDiff NNReal unitInterval
noncomputable section
namespace Teichmuller.Gardiner

private lemma smooth_cutoff {K V : Set ℂ} (cp : IsCompact K) (op : IsOpen V)
    (sub : K ⊆ V) : ∃ (b : ℂ → ℝ) (D : Set ℂ), ContDiff ℝ 1 b ∧ IsCompact D ∧
      D ⊆ V ∧ (∀ᶠ x in 𝓝ˢ K, b x = 1) ∧ ∀ x ∉ D, b x = 0 := by
  obtain ⟨r,hr,ht⟩ := cp.exists_cthickening_subset_open op sub
  have inside := (self_subset_thickening hr K).trans (thickening_subset_interior_cthickening r K)
  obtain ⟨b,h1,h0,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,ℂ)
    (n := 1) cp.isClosed inside
  exact ⟨b,cthickening r K,contMDiff_iff_contDiff.mp b.contMDiff,cp.cthickening,ht,h1,h0⟩

private def closeDerivative (L : ℂ →L[ℝ] ℂ) : Prop :=
  ‖L - ContinuousLinearMap.id ℝ ℂ‖ < 1 / 2 ∧ 0 < L.det

private lemma closeDerivative_id : closeDerivative (ContinuousLinearMap.id ℝ ℂ) := by
  refine ⟨by simp, ?_⟩
  change 0 < LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
  simp

private lemma closeDerivative_open : IsOpen {L | closeDerivative L} := by
  have h₁ : IsOpen {L : ℂ →L[ℝ] ℂ | ‖L - ContinuousLinearMap.id ℝ ℂ‖ < 1 / 2} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  have h₂ : IsOpen {L : ℂ →L[ℝ] ℂ | 0 < L.det} :=
    isOpen_lt continuous_const ContinuousLinearMap.continuous_det
  exact h₁.inter h₂

private lemma close_homeomorph (g : ℂ → ℂ) (hg : ContDiff ℝ 1 g)
    (h : ∀ x, closeDerivative (fderiv ℝ g x)) :
    ∃ a : ℂ ≃ₜ ℂ, ⇑a = g ∧ ∀ x, ChartPositive a x := by
  let k : ℝ≥0 := ⟨1/2, by norm_num⟩
  let e := ContinuousLinearEquiv.refl ℝ ℂ
  have dg := hg.differentiable one_ne_zero
  have ha : ApproximatesLinearOn g (e : ℂ →L[ℝ] ℂ) univ k := by
    apply LipschitzOnWith.approximatesLinearOn
    change LipschitzOnWith k (g - id) univ
    apply LipschitzWith.lipschitzOnWith
    refine lipschitzWith_of_nnNorm_fderiv_le (dg.sub differentiable_id) fun x => ?_
    rw [fderiv_sub (dg x) differentiableAt_id, fderiv_id]
    exact (h x).1.le
  have hk : k < ‖(e.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    change k < ‖ContinuousLinearMap.id ℝ ℂ‖₊⁻¹
    rw [ContinuousLinearMap.nnNorm_id, inv_one, ← NNReal.coe_lt_coe, NNReal.coe_one]
    change (1 : ℝ)/2 < 1
    norm_num
  refine ⟨ha.toHomeomorph g (.inr hk),rfl,fun x => ?_⟩
  change ChartPositive g x
  exact chartPositive_iff.mpr ⟨hg.contDiffAt,(h x).2⟩

section Parameter
variable {T : Type} [TopologicalSpace T] {V : Set ℂ}

/-- Joint continuity of the spatial derivative after tapering a family
of maps to the identity, stated locally on the region of definition. -/
private lemma derivative_cutoff {F : T → ℂ → ℂ} {b : ℂ → ℝ} (hb : ContDiff ℝ 1 b)
    (op : IsOpen V) (reg : ∀ t, ∀ x ∈ V, ContDiffAt ℝ 1 (F t) x)
    {t : T} {x : ℂ} (hx : x ∈ V)
    (c : ContinuousAt (fun p : T × ℂ => F p.1 p.2) (t,x))
    (d : ContinuousAt (fun p : T × ℂ => fderiv ℝ (F p.1) p.2) (t,x)) :
    ContinuousAt (fun p : T × ℂ => fderiv ℝ (id + b • (F p.1 - id)) p.2) (t,x) := by
  let L := ContinuousLinearMap.id ℝ ℂ
  have bc : ContinuousAt (fun p : T × ℂ => b p.2) (t,x) :=
    hb.continuous.continuousAt.comp (f := Prod.snd) continuousAt_snd
  have bd : ContinuousAt (fun p : T × ℂ => fderiv ℝ b p.2) (t,x) :=
    (hb.continuous_fderiv one_ne_zero).continuousAt.comp (f := Prod.snd) continuousAt_snd
  have c1 : ContinuousAt (fun p : T × ℂ => b p.2 • (fderiv ℝ (F p.1) p.2 - L)) (t,x) :=
    bc.smul (d.sub continuousAt_const)
  have c2 : ContinuousAt (fun p : T × ℂ =>
      (fderiv ℝ b p.2).smulRight (F p.1 p.2 - p.2)) (t,x) :=
    (((StrongDual.smulRightL ℝ ℂ ℂ).continuous.continuousAt.comp bd).clm_apply
      (c.sub continuousAt_snd))
  apply (continuousAt_const (y := L) |>.add (c1.add c2)).congr
  have ev : ∀ᶠ p : T × ℂ in 𝓝 (t,x), p.2 ∈ V :=
    continuousAt_snd.eventually (op.mem_nhds hx)
  filter_upwards [ev] with p hp
  have df := (reg p.1 p.2 hp).differentiableAt one_ne_zero
  have db := hb.differentiable one_ne_zero p.2
  rw [fderiv_add differentiableAt_id (db.smul (df.sub differentiableAt_id)),
    fderiv_smul db (df.sub differentiableAt_id), fderiv_sub df differentiableAt_id, fderiv_id]
  rfl

/-- A family through the identity can be extended locally in the
parameter, with equality on a neighborhood of any given compact set. -/
private lemma extend_near_id (F : T → ℂ → ℂ) (t : T) {K : Set ℂ}
    (op : IsOpen V) (cp : IsCompact K) (sub : K ⊆ V)
    (reg : ∀ s, ∀ x ∈ V, ContDiffAt ℝ 1 (F s) x) (eq : EqOn (F t) id V)
    (c : ∀ x ∈ V, ContinuousAt (fun p : T × ℂ => F p.1 p.2) (t,x))
    (d : ∀ x ∈ V, ContinuousAt (fun p : T × ℂ => fderiv ℝ (F p.1) p.2) (t,x)) :
    ∀ᶠ s in 𝓝 t, ∃ g : ℂ ≃ₜ ℂ, (∀ x, ChartPositive g x) ∧
      (∀ x ∉ V, g x = x) ∧ ∀ x ∈ K, ⇑g =ᶠ[𝓝 x] F s := by
  obtain ⟨b,D,hb,dc,dv,b1,b0⟩ := smooth_cutoff cp op sub
  let G (s : T) : ℂ → ℂ := id + b • (F s - id)
  have off (s : T) (x : ℂ) (hx : x ∉ D) : G s x = x := by
    change x + b x • (F s x - x) = x
    rw [b0 x hx, zero_smul, add_zero]
  have off' (s : T) (x : ℂ) (hx : x ∉ D) : G s =ᶠ[𝓝 x] id :=
    (dc.isClosed.isOpen_compl.eventually_mem hx).mono fun w hw => off s w hw
  have smooth (s : T) : ContDiff ℝ 1 (G s) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ D
    · exact contDiffAt_id.add (hb.contDiffAt.smul ((reg s x (dv hx)).sub contDiffAt_id))
    · exact contDiffAt_id.congr_of_eventuallyEq (off' s x hx)
  have Gt : G t = id := by
    funext x
    by_cases hx : x ∈ D
    · change x + b x • (F t x - x) = x
      rw [show F t x = x from eq (dv hx),sub_self,smul_zero,add_zero]
    · exact off t x hx
  have small : ∀ᶠ s in 𝓝 t, ∀ x ∈ D, closeDerivative (fderiv ℝ (G s) x) := by
    apply dc.eventually_forall_of_forall_eventually
    intro x hx
    have cd : ContinuousAt (fun p : T × ℂ => fderiv ℝ (G p.1) p.2) (t,x) :=
      derivative_cutoff hb op reg (dv hx) (c x (dv hx)) (d x (dv hx))
    apply cd.eventually
    apply closeDerivative_open.eventually_mem
    change closeDerivative (fderiv ℝ (G t) x)
    rw [Gt,fderiv_id]
    exact closeDerivative_id
  filter_upwards [small] with s hs
  have close (x : ℂ) : closeDerivative (fderiv ℝ (G s) x) := by
    by_cases hx : x ∈ D
    · exact hs x hx
    · rw [(off' s x hx).fderiv_eq,fderiv_id]
      exact closeDerivative_id
  obtain ⟨g,ge,pos⟩ := close_homeomorph (G s) (smooth s) close
  refine ⟨g,pos,?_,?_⟩
  · intro x hx
    rw [ge]
    exact off s x (fun h => hx (dv h))
  · intro x hx
    rw [ge]
    filter_upwards [b1.filter_mono (nhds_le_nhdsSet hx)] with w hw
    change w + b w • (F s w - w) = F s w
    rw [hw,one_smul,add_sub_cancel]

private def MovesGerms (K W : Set ℂ) (u v : ℂ → ℂ) : Prop :=
  ∃ g : ℂ ≃ₜ ℂ, (∀ x, ChartPositive g x) ∧ (∀ x ∉ W, g x = x) ∧
    ∀ w ∈ K, (g ∘ u) =ᶠ[𝓝 w] v

private lemma MovesGerms.symm {K W : Set ℂ} {u v : ℂ → ℂ} (h : MovesGerms K W u v) :
    MovesGerms K W v u := by
  obtain ⟨g,pos,fix,germ⟩ := h
  refine ⟨g.symm,?_,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := g.surjective x
    exact (pos y).localInverse (Eventually.of_forall g.symm_apply_apply)
  · intro x hx
    exact g.symm_apply_eq.mpr (fix x hx).symm
  · intro w hw
    filter_upwards [germ w hw] with y hy
    exact g.symm_apply_eq.mpr hy.symm

private lemma MovesGerms.trans {K W : Set ℂ} {u v w : ℂ → ℂ} (h : MovesGerms K W u v)
    (h' : MovesGerms K W v w) : MovesGerms K W u w := by
  obtain ⟨g,pos,fix,germ⟩ := h
  obtain ⟨g',pos',fix',germ'⟩ := h'
  refine ⟨g.trans g',fun x => (pos' (g x)).comp (pos x),?_,?_⟩
  · intro x hx
    rw [Homeomorph.trans_apply,fix x hx,fix' x hx]
  · intro x hx
    filter_upwards [germ x hx,germ' x hx] with y hy hy'
    exact (congrArg g' hy).trans hy'

private theorem extend_near_parameter (e : T → OpenPartialHomeomorph ℂ ℂ)
    {U K W : Set ℂ} (op : IsOpen U) (cp : IsCompact K) (sub : K ⊆ U)
    (src : ∀ t, U ⊆ (e t).source) (target : ∀ t, MapsTo (e t) U W)
    (pos : ∀ t, ∀ w ∈ U, ChartPositive (e t) w)
    (c : ContinuousOn (fun p : T × ℂ => e p.1 p.2) (univ ×ˢ U))
    (d : ContinuousOn (fun p : T × ℂ => fderiv ℝ (⇑(e p.1)) p.2) (univ ×ˢ U))
    (t : T) : ∀ᶠ s in 𝓝 t, MovesGerms K W (e t) (e s) := by
  let V := e t '' U
  let h := (e t).symm
  let F (s : T) := e s ∘ h
  have ov : IsOpen V := (e t).isOpen_image_of_subset_source op (src t)
  have vw : V ⊆ W := (target t).image_subset
  have hv (x : ℂ) (hx : x ∈ V) : x ∈ (e t).target ∧ h x ∈ U := by
    rw [show V = _ from (e t).image_eq_target_inter_inv_preimage (src t)] at hx
    exact hx
  have hp (x : ℂ) (hx : x ∈ V) : ChartPositive h x := by
    obtain ⟨w,hw,rfl⟩ := hx
    apply (pos t w hw).localInverse
    exact (op.eventually_mem hw).mono fun y hy => (e t).left_inv (src t hy)
  have reg (s : T) (x : ℂ) (hx : x ∈ V) : ContDiffAt ℝ 1 (F s) x :=
    (pos s (h x) (hv x hx).2).1.comp x (hp x hx).1
  have eq : EqOn (F t) id V := fun x hx => (e t).right_inv (hv x hx).1
  have cg (x : ℂ) (hx : x ∈ V) :
      ContinuousAt (fun p : T × ℂ => (p.1,h p.2)) (t,x) :=
    continuousAt_fst.prodMk ((hp x hx).1.continuousAt.comp (f := Prod.snd) continuousAt_snd)
  have nh (x : ℂ) (hx : x ∈ V) : (univ ×ˢ U) ∈ 𝓝 (t,h x) :=
    (isOpen_univ.prod op).mem_nhds ⟨mem_univ t,(hv x hx).2⟩
  have cf (x : ℂ) (hx : x ∈ V) : ContinuousAt (fun p : T × ℂ => F p.1 p.2) (t,x) :=
    (c.continuousAt (nh x hx)).comp (f := fun p : T × ℂ => (p.1,h p.2)) (cg x hx)
  have df (x : ℂ) (hx : x ∈ V) :
      ContinuousAt (fun p : T × ℂ => fderiv ℝ (F p.1) p.2) (t,x) := by
    have dd := (d.continuousAt (nh x hx)).comp (f := fun p : T × ℂ => (p.1,h p.2)) (cg x hx)
    have dh := ((hp x hx).1.continuousAt_fderiv one_ne_zero).comp
      (f := Prod.snd) (continuousAt_snd (p := (t,x)))
    apply (dd.clm_comp dh).congr
    have ev : ∀ᶠ p : T × ℂ in 𝓝 (t,x), p.2 ∈ V :=
      continuousAt_snd.eventually (ov.mem_nhds hx)
    filter_upwards [ev] with p hp'
    exact (fderiv_comp p.2 ((pos p.1 _ (hv p.2 hp').2).1.differentiableAt one_ne_zero)
      ((hp p.2 hp').1.differentiableAt one_ne_zero)).symm
  have ck := cp.image_of_continuousOn ((e t).continuousOn.mono (sub.trans (src t)))
  filter_upwards [extend_near_id F t ov ck (image_mono sub) reg eq cf df] with s hs
  obtain ⟨g,hg,fix,germ⟩ := hs
  refine ⟨g,hg,fun x hx => fix x (fun he => hx (vw he)),?_⟩
  intro w hw
  have ct := (e t).continuousAt (src t (sub hw))
  have ev := ct.eventually (germ _ (mem_image_of_mem _ hw))
  filter_upwards [ev,op.eventually_mem (sub hw)] with y hy hu
  exact hy.trans (congrArg (e s) ((e t).left_inv (src t hu)))

/-- A preconnected family of oriented C¹ embeddings gives an ambient
orientation-preserving C¹ diffeomorphism between any two members, as germs
at every point in `K`. It fixes the exterior of the prescribed image region. -/
theorem smooth_extension_of_preconnected [PreconnectedSpace T]
    (e : T → OpenPartialHomeomorph ℂ ℂ)
    {U K W : Set ℂ} (op : IsOpen U) (cp : IsCompact K) (sub : K ⊆ U)
    (src : ∀ t, U ⊆ (e t).source) (target : ∀ t, MapsTo (e t) U W)
    (pos : ∀ t, ∀ w ∈ U, ChartPositive (e t) w)
    (c : ContinuousOn (fun p : T × ℂ => e p.1 p.2) (univ ×ˢ U))
    (d : ContinuousOn (fun p : T × ℂ => fderiv ℝ (⇑(e p.1)) p.2) (univ ×ˢ U))
    (a b : T) : ∃ g : ℂ ≃ₜ ℂ, (∀ x, ChartPositive g x) ∧ (∀ x ∉ W, g x = x) ∧
      ∀ w ∈ K, (g ∘ e a) =ᶠ[𝓝 w] e b := by
  refine isPreconnected_univ.induction₂' (fun t s => MovesGerms K W (e t) (e s)) ?_
    (fun _ _ _ _ _ _ p q => p.trans q) (mem_univ a) (mem_univ b)
  intro t _
  have h := extend_near_parameter e op cp sub src target pos c d t
  exact (h.filter_mono nhdsWithin_le_nhds).mono fun s hs => ⟨hs,hs.symm⟩

end Parameter

/-- Extend the endpoints of a spatially C¹ planar isotopy near a compact
set. The isotopy and its spatial derivative vary continuously in both
variables. No derivative in the time variable is needed. -/
theorem smooth_isotopy_extension (e : I → OpenPartialHomeomorph ℂ ℂ)
    {U K W : Set ℂ} (op : IsOpen U) (cp : IsCompact K) (sub : K ⊆ U)
    (src : ∀ t, U ⊆ (e t).source) (target : ∀ t, MapsTo (e t) U W)
    (pos : ∀ t, ∀ w ∈ U, ChartPositive (e t) w)
    (c : ContinuousOn (fun p : I × ℂ => e p.1 p.2) (univ ×ˢ U))
    (d : ContinuousOn (fun p : I × ℂ => fderiv ℝ (⇑(e p.1)) p.2) (univ ×ˢ U)) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ x, ChartPositive g x) ∧ (∀ x ∉ W, g x = x) ∧
      ∀ w ∈ K, (g ∘ e 0) =ᶠ[𝓝 w] e 1 :=
  smooth_extension_of_preconnected e op cp sub src target pos c d 0 1

end Teichmuller.Gardiner
end
