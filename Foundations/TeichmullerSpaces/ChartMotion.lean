/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.MotionBasics

@[expose] public section
/-! # Differentiating the coordinates of a continuous marked motion

Place the four participating labels in one fixed finite patch, using
a pole outside their positions at the base parameter. In that patch the
coordinate normalized by three moving labels is a cross ratio.
-/
open Surface Thurston Thurston.Sphere Set Function Filter Topology
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Surface

namespace MotionChart

open Polynomial in
private theorem origin_shift (p : ℂ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Quadratic.shift (-p)) := by
  have rat : RationalOnSphere (Quadratic.shift (-p)) := by
    refine ⟨(Quadratic.shift (-p)).continuous,X + C (-p),1,one_ne_zero,isCoprime_one_right,?_⟩
    intro z
    simp
    rfl
  exact rat.mdifferentiable

/-- The reciprocal differences are coordinates in the chart sending p
to infinity. Their affine normalization is uniquely determined. -/
private theorem formula (a b c p z : ℂ) (h : Y ≃ₜ Y)
    (dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (ha : h (a : Y) = ((0 : ℂ) : Y)) (hb : h (b : Y) = ((1 : ℂ) : Y))
    (hc : h (c : Y) = (z : Y)) (hp : h (p : Y) = ∞) :
    a-p ≠ 0 ∧ b-p ≠ 0 ∧ c-p ≠ 0 ∧ (b-p)⁻¹ - (a-p)⁻¹ ≠ 0 ∧
      z = ((c-p)⁻¹ - (a-p)⁻¹) * ((b-p)⁻¹ - (a-p)⁻¹)⁻¹ := by
  have nz {x y : ℂ} (e : h (x : Y) = (y : Y)) : x-p ≠ 0 :=
    sub_ne_zero.mpr fun eq => OnePoint.coe_ne_infty y
      (e.symm.trans ((congrArg h (congrArg OnePoint.some eq)).trans hp))
  let k := (Quadratic.shift (-p)).trans inversion
  have dk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k :=
    inversion_rational.mdifferentiable.comp (origin_shift p)
  have kp : k (p : Y) = ∞ := by
    change fromNorth (p + -p) = _
    simp [fromNorth]
  have kx {x : ℂ} (e : x-p ≠ 0) : k (x : Y) = (((x-p)⁻¹ : ℂ) : Y) := by
    change fromNorth (x + -p) = _
    rw [← sub_eq_add_neg,fromNorth,ite_eq_right e]
  obtain ⟨u,v,_,aff⟩ := affine_at_infty (h := k.symm.trans h)
    (dh.comp (inverse_holomorphic dk)) (by
      rw [Homeomorph.trans_apply,← kp,k.symm_apply_apply,hp,kp])
  have val {x y : ℂ} (e : h (x : Y) = (y : Y)) : u*(x-p)⁻¹ + v = y := by
    apply OnePoint.coe_injective
    rw [← aff,Homeomorph.trans_apply,← kx (nz e),k.symm_apply_apply,e]
  have div : u * ((b-p)⁻¹ - (a-p)⁻¹) = 1 := by linear_combination val hb - val ha
  have nd : (b-p)⁻¹ - (a-p)⁻¹ ≠ 0 := by
    intro eq
    rw [eq,mul_zero] at div
    exact zero_ne_one div
  refine ⟨nz ha,nz hb,nz hc,nd,?_⟩
  rw [← eq_inv_of_mul_eq_one_left div]
  linear_combination val ha - val hc

private theorem ratio_data {E : Type} [TopologicalSpace E] {t : E}
    {a b c p : E → Y} {z : E → ℂ}
    (Q : (E → Y) → Prop) (P : (E → ℂ) → Prop)
    (patch : ∀ f, Q f → ∀ r : Y ≃ₜ Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) r → r (f t) ≠ ∞ →
      ∃ g : E → ℂ, P g ∧ ∀ᶠ s in 𝓝 t, (g s : Y) = r (f s))
    (da : Q a) (db : Q b) (dc : Q c) (dp : Q p)
    (realized : ∀ᶠ s in 𝓝 t, ∃ h : Y ≃ₜ Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h ∧
      h (a s) = ((0 : ℂ) : Y) ∧ h (b s) = ((1 : ℂ) : Y) ∧
      h (c s) = (z s : Y) ∧ h (p s) = ∞) :
    ∃ a' b' c' p' : E → ℂ, P a' ∧ P b' ∧ P c' ∧ P p' ∧
      ∀ᶠ s in 𝓝 t, a' s-p' s ≠ 0 ∧ b' s-p' s ≠ 0 ∧ c' s-p' s ≠ 0 ∧
        (b' s-p' s)⁻¹ - (a' s-p' s)⁻¹ ≠ 0 ∧
        z s = ((c' s-p' s)⁻¹ - (a' s-p' s)⁻¹) * ((b' s-p' s)⁻¹ - (a' s-p' s)⁻¹)⁻¹ := by
  let A := ({a t,b t,c t,p t} : Set Y)
  have finite : A.Finite := by simp [A]
  obtain ⟨q,hq⟩ := finite.exists_notMem
  obtain ⟨r,dr,eq⟩ := send_to_infty q
  have avoid (x : Y) (hx : x ∈ A) : r x ≠ ∞ := fun e =>
    hq (r.injective (e.trans eq.symm) ▸ hx)
  obtain ⟨a',d₁,e₁⟩ := patch a da r dr (avoid _ (by simp [A]))
  obtain ⟨b',d₂,e₂⟩ := patch b db r dr (avoid _ (by simp [A]))
  obtain ⟨c',d₃,e₃⟩ := patch c dc r dr (avoid _ (by simp [A]))
  obtain ⟨p',d₄,e₄⟩ := patch p dp r dr (avoid _ (by simp [A]))
  let U := (a' - p')⁻¹
  let V := (b' - p')⁻¹
  let W := (c' - p')⁻¹
  have data : ∀ᶠ s in 𝓝 t, a' s-p' s ≠ 0 ∧ b' s-p' s ≠ 0 ∧ c' s-p' s ≠ 0 ∧
      V s - U s ≠ 0 ∧ z s = (W s - U s) * (V s - U s)⁻¹ := by
    filter_upwards [realized,e₁,e₂,e₃,e₄] with s h ha hb hc hp
    obtain ⟨g,dg,x,y,k,l⟩ := h
    exact formula _ _ _ _ _ (r.symm.trans g) (dg.comp (inverse_holomorphic dr))
      (by rw [Homeomorph.trans_apply,ha,r.symm_apply_apply,x])
      (by rw [Homeomorph.trans_apply,hb,r.symm_apply_apply,y])
      (by rw [Homeomorph.trans_apply,hc,r.symm_apply_apply,k])
      (by rw [Homeomorph.trans_apply,hp,r.symm_apply_apply,l])
  exact ⟨a',b',c',p',d₁,d₂,d₃,d₄,data⟩

private theorem continuous_ratio {E : Type} [TopologicalSpace E] {t : E}
    {a b c p : E → Y} {z : E → ℂ}
    (da : ContinuousAt a t) (db : ContinuousAt b t)
    (dc : ContinuousAt c t) (dp : ContinuousAt p t)
    (realized : ∀ᶠ s in 𝓝 t, ∃ h : Y ≃ₜ Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h ∧
      h (a s) = ((0 : ℂ) : Y) ∧ h (b s) = ((1 : ℂ) : Y) ∧
      h (c s) = (z s : Y) ∧ h (p s) = ∞) :
    ContinuousAt z t := by
  have patch (f : E → Y) (h : ContinuousAt f t) (r : Y ≃ₜ Y)
      (_ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) r) (ne : r (f t) ≠ ∞) :
      ∃ g : E → ℂ, ContinuousAt g t ∧ ∀ᶠ s in 𝓝 t, (g s : Y) = r (f s) := by
    have cf := r.continuous.continuousAt.comp h
    have mem : r (f t) ∈ south.source := by rw [south_source]; exact ne
    exact ⟨south ∘ r ∘ f,(south.continuousAt mem).comp (f := r ∘ f) cf,
      (cf.eventually (south.open_source.eventually_mem mem)).mono fun _ hs => south.left_inv hs⟩
  obtain ⟨a',b',c',p',d₁,d₂,d₃,d₄,data⟩ :=
    ratio_data (fun f => ContinuousAt f t) (fun g => ContinuousAt g t) patch da db dc dp realized
  let U := (a' - p')⁻¹
  let V := (b' - p')⁻¹
  let W := (c' - p')⁻¹
  obtain ⟨na,nb,nc,nd,_⟩ := data.self_of_nhds
  have dU : ContinuousAt U t := (d₁.sub d₄).inv₀ na
  have dV : ContinuousAt V t := (d₂.sub d₄).inv₀ nb
  have dW : ContinuousAt W t := (d₃.sub d₄).inv₀ nc
  exact ((dW.sub dU).mul ((dV.sub dU).inv₀ nd)).congr_of_eventuallyEq
    (data.mono fun _ h => h.2.2.2.2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {t : E}

private theorem finite_patch (f : E → Y) (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) f t)
    (b : Y ≃ₜ Y) (db : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) b) (avoid : b (f t) ≠ ∞) :
    ∃ g : E → ℂ, DifferentiableAt ℂ g t ∧ ∀ᶠ s in 𝓝 t, (g s : Y) = b (f s) := by
  have c := (mdifferentiable_chart («I» := 𝓘(ℂ)) ((0 : ℂ) : Y)).1
  rw [chart_coe] at c
  have mem : b (f t) ∈ south.source := by rw [south_source]; exact avoid
  have nh := south.open_source.mem_nhds mem
  have dx := (db _).comp t hf
  exact ⟨south ∘ b ∘ f,mdifferentiableAt_iff_differentiableAt.mp
    ((c.mdifferentiableAt nh).comp t dx),
    (dx.continuousAt.eventually nh).mono fun s hs => south.left_inv hs⟩


/-- Differentiable motion of four points gives a differentiable normalized
coordinate, even if some positions before normalization include infinity. -/
theorem cross_ratio {a b c p : E → Y} {z : E → ℂ}
    (da : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) a t) (db : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) b t)
    (dc : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) c t) (dp : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) p t)
    (realized : ∀ᶠ s in 𝓝 t, ∃ h : Y ≃ₜ Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h ∧
      h (a s) = ((0 : ℂ) : Y) ∧ h (b s) = ((1 : ℂ) : Y) ∧
      h (c s) = (z s : Y) ∧ h (p s) = ∞) :
    DifferentiableAt ℂ z t := by
  obtain ⟨a',b',c',p',d₁,d₂,d₃,d₄,data⟩ := ratio_data
    (fun f => MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) f t)
    (fun g => DifferentiableAt ℂ g t) finite_patch da db dc dp realized
  let U := (a' - p')⁻¹
  let V := (b' - p')⁻¹
  let W := (c' - p')⁻¹
  obtain ⟨na,nb,nc,nd,_⟩ := data.self_of_nhds
  have dU : DifferentiableAt ℂ U t := (d₁.sub d₄).inv na
  have dV : DifferentiableAt ℂ V t := (d₂.sub d₄).inv nb
  have dW : DifferentiableAt ℂ W t := (d₃.sub d₄).inv nc
  exact ((dW.sub dU).mul ((dV.sub dU).inv nd)).congr_of_eventuallyEq
    (data.mono fun _ h => h.2.2.2.2)

end MotionChart

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]

/-- The normalized label coordinates vary continuously for any family
whose point evaluations do, even before continuity of the family in
Teichmüller space has been established. -/
theorem continuous_positions (F : ThurstonMap S) (hp : 3 ≤ F.P.ncard) {E : Type}
    [TopologicalSpace E] {t : E} (a : E → SphereMarking S)
    (cont : ∀ x : S, ContinuousAt (fun w => (a w).val x) t) :
    letI := teichMetric F
    letI := teichAtlas F
    let u := markedPoint F ∘ a
    ContinuousAt (fun w => chartAt (LabelSpace F) (u w) (u w)) t := by
  let := teichMetric F
  let := teichAtlas F
  intro u
  apply continuousAt_pi.mpr
  intro i
  obtain ⟨x,y,p,l,_,_,_,_,repr⟩ := normalized_charts F hp
  refine MotionChart.continuous_ratio (cont x) (cont y) (cont (l i)) (cont p) ?_
  apply Eventually.of_forall
  intro s
  obtain ⟨m,hm,h,ex,ey,ep,el⟩ := repr (u s) (u s) (mem_chart_source _ _)
  change TeichmullerSpace.mk ((a s).property.marked F.P) = TeichmullerSpace.mk (hm.marked F.P) at h
  obtain ⟨g,dg,_,H,_⟩ := TeichmullerSpace.mk_eq_mk.mp h
  let := (hm.marked F.P).topology
  have fix (k : F.P) : g ((a s).val k) = m k :=
    (H.eq_fst 1 k.property).symm.trans (H.apply_one k)
  exact ⟨g,dg,(fix x).trans ex,(fix y).trans ey,(fix (l i)).trans (el i),(fix p).trans ep⟩

/-- Marked coordinates of a continuous family are holomorphic at any
parameter where all the individual label positions are holomorphic. -/
theorem chart_motion (F : ThurstonMap S) (hp : 3 ≤ F.P.ncard) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {t : E}
    (a : E → SphereMarking S) (base : TeichmullerSpace S F.P) :
    letI := teichMetric F
    letI := teichAtlas F
    let u := markedPoint F ∘ a
    u t ∈ (chartAt (LabelSpace F) base).source → ContinuousAt u t →
      (∀ x : S, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) (fun w => (a w).val x) t) →
      ∀ i, DifferentiableAt ℂ (fun w => chartAt (LabelSpace F) base (u w) i) t := by
  let := teichMetric F
  let := teichAtlas F
  let e := chartAt (LabelSpace F) base
  intro u mem cont hol i
  obtain ⟨x,y,p,l,_,_,_,_,repr⟩ := normalized_charts F hp
  refine MotionChart.cross_ratio (hol x) (hol y) (hol (l i)) (hol p) ?_
  filter_upwards [cont.eventually (e.open_source.mem_nhds mem)] with s hs
  obtain ⟨m,hm,h,ex,ey,ep,el⟩ := repr base (u s) hs
  change TeichmullerSpace.mk ((a s).property.marked F.P) = TeichmullerSpace.mk (hm.marked F.P) at h
  obtain ⟨g,dg,_,H,_⟩ := TeichmullerSpace.mk_eq_mk.mp h
  let := (hm.marked F.P).topology
  have fix (k : F.P) : g ((a s).val k) = m k :=
    (H.eq_fst 1 k.property).symm.trans (H.apply_one k)
  exact ⟨g,dg,(fix x).trans ex,(fix y).trans ey,(fix (l i)).trans (el i),(fix p).trans ep⟩

end Surface
end
