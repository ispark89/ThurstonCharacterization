/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.LocalAdmissible
public import Foundations.RiemannSurfaces.Cylinders.StripInverse
public import Foundations.Quasiconformal.Rings.QuasiconformalLift
public import Foundations.Quasiconformal.Rings.ConjugateRing
public import Foundations.Quasiconformal.Beltrami.BeltramiCoeff

@[expose] public section
open Quasiconformal.Rings RiemannSurface.Cylinders Surface Surface.FiniteType
/-! # Passing a tensor bound to the change of cylinder parameter -/
open Surface Thurston Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace Quasiconformal.Tensor
open Surface.Beltrami Weyl

private theorem post_bound {T f w : ℂ → ℂ} {k : ℝ} {z : ℂ}
    (e : f =ᶠ[𝓝 z] w ∘ T) (h : DifferentiableAt ℂ w (T z))
    (bt : bound k T z) : bound k f z := by
  let b := deriv w (T z)
  let M := fderiv ℝ T z
  have d : HasFDerivAt w (scale b) (T z) := h.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have df : HasFDerivAt f ((scale b).comp M) z :=
    (d.comp z bt.1.hasFDerivAt).congr_of_eventuallyEq e
  have parts : dz ((scale b).comp M) = dz M * b ∧ dbar ((scale b).comp M) = dbar M * b := by
    have app (x : ℂ) : ((scale b).comp M) x = M x * b := rfl
    simp only [dz,dbar,app]
    constructor <;> ring
  refine ⟨df.differentiableAt,?_⟩
  rw [df.fderiv,parts.1,parts.2,norm_mul,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right bt.2 (norm_nonneg _)

variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z]
  [IsManifold 𝓘(ℂ) ω Z] {μ : Ball X} {g : X ≃ₜ Z}

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] [T2Space Z] [IsManifold 𝓘(ℂ) ω Z] in
private theorem tensor_patch {U : Set ℂ} (op : IsOpen U) {u : ℂ → X}
    (du : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u U) (inj : InjOn u U)
    (sol : Solves μ g) {k : ℝ} (mk : ‖μ.val‖ ≤ k)
    (y : Z) (ran : ∀ z ∈ U, g (u z) ∈ (chartAt ℂ y).source) :
    ∀ᵐ z : ℂ, z ∈ U → bound k (chartAt ℂ y ∘ g ∘ u) z := by
  let p : Param X := ⟨U,op,u,du,fun x => Set.Subsingleton.finite
    fun _ h _ l => inj h.1 l.1 ((show u _ = x from h.2).trans (show u _ = x from l.2).symm)⟩
  filter_upwards [sol.2 p y,ae_bound (μ.val p)] with z hz hn hu
  obtain ⟨d,e⟩ := hz hu (ran z hu)
  refine ⟨d,?_⟩
  change ‖dbar (fderiv ℝ (chartAt ℂ y ∘ g ∘ p.f) z)‖ ≤ _
  rw [e,norm_mul]
  exact mul_le_mul_of_nonneg_right (hn.trans ((μ.val.norm_coe_le_norm p).trans mk)) (norm_nonneg _)

def PatchBound (k : ℝ) (g : X ≃ₜ Z) : Prop :=
  ∀ (U : Set ℂ), IsOpen U → ∀ (u : ℂ → X), MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u U →
    InjOn u U → ∀ (y : Z), (∀ z ∈ U, g (u z) ∈ (chartAt ℂ y).source) →
    ∀ᵐ z : ℂ, z ∈ U → bound k (chartAt ℂ y ∘ g ∘ u) z

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] [T2Space Z] [IsManifold 𝓘(ℂ) ω Z] in
theorem Solves.patch_bound (sol : Solves μ g) {k : ℝ} (mk : ‖μ.val‖ ≤ k) : PatchBound k g :=
  fun _ op _ du inj => tensor_patch op du inj sol mk

variable [SecondCountableTopology Z]

/-- Local inverse charts on both cylinders carry the equation over to
the *forward* parameter change. The inverse is only assumed continuous. -/
theorem strip_admissible {H L k : ℝ} {u : ℂ → X} {φ f : ℂ → ℂ}
    (bd : PatchBound k g) (qual : ∃ K, RingQC K g)
    (du : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (strip H))
    (emb : ∀ z ∈ strip H, ∀ w ∈ strip H, u z = u w ↔ ∃ n : ℤ, z = w + n)
    (c : ContinuousOn φ (strip L)) (b : BijOn φ (strip L) (strip H))
    (step : ∀ z ∈ strip L, φ (z+1) = φ z + 1)
    (dv : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g ∘ u ∘ φ) (strip L))
    (inv : InvOn f φ (strip L) (strip H)) :
    Admissible (strip H) f ∧ ∀ᵐ z, z ∈ strip H →
      ‖dbar (fderiv ℝ f z)‖ ≤ k * ‖dz (fderiv ℝ f z)‖ := by
  let v := g ∘ u ∘ φ
  have ev : ∀ z ∈ strip L, ∀ w ∈ strip L, v z = v w ↔ ∃ n : ℤ, z = w + n := by
    simpa only [v,Function.comp_apply,Complex.ofReal_one,mul_one] using deck_relation emb g b step
  have oH : IsOpen (strip H) := isOpen_lt Complex.continuous_im.abs continuous_const
  have oL : IsOpen (strip L) := isOpen_lt Complex.continuous_im.abs continuous_const
  have bf := b.symm inv.symm
  apply admissible_of_local_bound oH
  intro x hx
  let y := f x
  have hy : y ∈ strip L := bf.mapsTo hx
  have py : φ y = x := inv.2 hx
  obtain ⟨W,ow,xw,wi,iu⟩ := deck_local emb hx
  obtain ⟨V,ov,yv,vi,iv⟩ := deck_local ev hy
  obtain ⟨w,wr,cw,ww⟩ := local_strip_inverse ov yv (dv.mono vi) iv
  let a := chartAt ℂ (v y)
  let T := a ∘ g ∘ u
  have xy : v y = g (u x) := by simp only [v,Function.comp_apply,py]
  have tx : a (v y) = T x := congrArg a xy
  have mem : v y ∈ a.source := mem_chart_source _ _
  have xm : g (u x) ∈ a.source := xy ▸ mem
  have cu := g.continuous.continuousAt.comp (du.continuousOn.continuousAt (oH.mem_nhds hx))
  have ct : ContinuousAt T x := (a.continuousAt xm).comp (f := g ∘ u) cu
  change w (a (v y)) = y at wr
  change ContinuousAt w (a (v y)) at cw
  change ∀ᶠ t in 𝓝 (a (v y)), DifferentiableAt ℂ w t ∧ a (v (w t)) = t at ww
  rw [tx] at wr cw ww
  have wt : Tendsto (w ∘ T) (𝓝 x) (𝓝 y) := by
    simpa only [Function.comp_apply,wr] using (cw.comp ct).tendsto
  have cp : Tendsto φ (𝓝 y) (𝓝 x) := by
    simpa only [py] using (c.continuousAt (oL.mem_nhds hy)).tendsto
  have cv : ContinuousAt v y := dv.continuousOn.continuousAt (oL.mem_nhds hy)
  have near : ∀ᶠ z in 𝓝 x, z ∈ W ∧ g (u z) ∈ a.source ∧
      DifferentiableAt ℂ w (T z) ∧ a (v (w (T z))) = T z ∧ f z = w (T z) := by
    filter_upwards [ow.mem_nhds xw,cu.eventually (a.open_source.eventually_mem xm),
      ct.eventually ww,wt.eventually (oL.eventually_mem hy),
      (cp.comp wt).eventually (ow.eventually_mem xw),
      (cv.tendsto.comp wt).eventually (a.open_source.eventually_mem mem)]
      with z zw zm dz zl pz vz
    refine ⟨zw,zm,dz.1,dz.2,?_⟩
    have eq : φ (w (T z)) = z := iu pz zw (g.injective (a.injOn vz zm dz.2))
    exact (congrArg f eq).symm.trans (inv.1 zl)
  obtain ⟨U,e,op,m⟩ := mem_nhds_iff.mp near
  have sub : U ⊆ W := fun _ h => (e h).1
  have inc := sub.trans wi
  have ran : ∀ z ∈ U, g (u z) ∈ a.source := fun _ h => (e h).2.1
  have eq : EqOn f (w ∘ T) U := fun _ h => (e h).2.2.2.2
  obtain ⟨K,q⟩ := qual
  obtain ⟨r,ctu,_⟩ := q.patch (du.mono inc) (iu.mono sub) (v y) ran
  have dw : DifferentiableOn ℂ w (T '' U) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (e hz).2.2.1.differentiableWithinAt
  have left : LeftInvOn (a ∘ v) w (T '' U) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (e hz).2.2.2.1
  have rr : RingOn K U f := by
    refine ⟨q.1,fun A i => ?_⟩
    rw [image_congr (eq.mono i)]
    exact (r.post dw left.injOn).2 A i
  have cf : ContinuousOn f U := (dw.continuousOn.comp ctu (mapsTo_image T U)).congr eq
  refine ⟨U,op,m,inc,rr.admissible op cf (bf.injOn.mono inc),?_⟩
  filter_upwards [bd U op u (du.mono inc) (iu.mono sub) (v y) ran] with z hz hu
  exact post_bound ((op.eventually_mem hu).mono fun _ h => eq h) (e hu).2.2.1 (hz hu)
end Quasiconformal.Tensor
end
