/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.SharpPrincipal
public import Foundations.TeichmullerSpaces.Gardiner.SmoothRepresentative
public import Foundations.Quasiconformal.Tensor.SharpDilatation
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

open Quasiconformal.Tensor RiemannSurface.Cylinders Surface Surface.FiniteType
open scoped Manifold

theorem smooth_strip {g : ℂ ≃ₜ ℂ} {H L k : ℝ} {u φ f : ℂ → ℂ}
    (cg : ContDiff ℝ 1 g) (bd : ∀ z, bound k g z)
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
  have all (x) (hx : x ∈ strip H) : ContDiffAt ℝ 1 f x ∧ bound k f x := by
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
    have hu : AnalyticAt ℂ u x := by
      apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      filter_upwards [oH.eventually_mem hx] with z hz
      exact mdifferentiableAt_iff_differentiableAt.mp (du.mdifferentiableAt (oH.mem_nhds hz))
    have hw : AnalyticAt ℂ w (g (u x)) :=
      Complex.analyticAt_iff_eventually_differentiableAt.mpr (ww.mono fun _ h => h.1)
    have ef : f =ᶠ[𝓝 x] w ∘ g ∘ u := near.mono fun _ h => h.2.2.2.2
    exact Teichmuller.Gardiner.smooth_bound_chain hu hw cg.contDiffAt (bd _) ef
  exact ⟨admissible_of_contDiffOn oH (fun z hz => (all z hz).1.contDiffWithinAt),
    ae_of_all volume fun z hz => (all z hz).2.2⟩

theorem smooth_modulus {g : ℂ ≃ₜ ℂ} {k : ℝ} (cg : ContDiff ℝ 1 g)
    (bd : ∀ z, bound k g z) (kn : 0 ≤ k) (kl : k < 1)
    (A B : Cylinder (∅ : Set ℂ)) (im : B.region = g '' A.region) :
    A.modulus / ((1+k)/(1-k)) ≤ B.modulus ∧ B.modulus ≤ ((1+k)/(1-k))*A.modulus := by
  obtain ⟨u,du,iu,emb⟩ := unit_param A
  obtain ⟨v,dv,iv,embv⟩ := unit_param B
  have pos : 0 < A.modulus := div_pos A.hpos A.cpos
  have p : 0 < B.modulus := div_pos B.hpos B.cpos
  obtain ⟨φ,c,b,step,hol⟩ := AnnulusLift.change
    (⟨p,v,dv,embv⟩ : AnnulusLift.Chart B.modulus)
    (⟨pos,u,du,emb⟩ : AnnulusLift.Chart A.modulus) g
    (show v '' strip B.modulus = g '' (u '' strip A.modulus) by rw [iv,iu,im])
  let f := Function.invFunOn φ (strip B.modulus)
  have inv : InvOn f φ (strip B.modulus) (strip A.modulus) := b.invOn_invFunOn
  have bf := b.symm inv.symm
  have sf : ∀ z ∈ strip A.modulus, f (z + 1) = f z + 1 := by
    intro z hz
    have hz' : z + 1 ∈ strip A.modulus := by simpa [strip] using hz
    apply b.injOn (bf.mapsTo hz') (by simpa [strip] using bf.mapsTo hz)
    rw [step _ (bf.mapsTo hz),inv.2 hz',inv.2 hz]
  obtain ⟨ad,bd⟩ := smooth_strip cg bd du emb c b step hol inv
  obtain ⟨lo,hi⟩ := strip_heights pos p ad c bf inv.2 sf kn kl bd
  exact ⟨(div_le_iff₀' (div_pos (by linarith) (by linarith))).mpr lo,hi⟩
end Quasiconformal.AhlforsBers
end
