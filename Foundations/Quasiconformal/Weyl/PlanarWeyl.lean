/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.SurfaceEquation
public import Foundations.Quasiconformal.Rings.RingArea
public import Foundations.Quasiconformal.Weyl.EnergyBound
public import Foundations.Quasiconformal.Weyl.WeylFactor
public import Foundations.RiemannSurfaces.Cylinders.RegularLocus

@[expose] public section
open Quasiconformal.Rings RiemannSurface.Cylinders
/-! # From the planar univalent Weyl lemma to global branched factorization -/
open Surface Thurston Set Filter MeasureTheory Topology
open scoped Manifold ContDiff
noncomputable section
namespace Surface
open Beltrami
namespace FiniteType

/-- Use only the overlap of the two preferred coordinates. -/
def LocalEq {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] (f : X → Z) (x : X) (μ : ℂ → ℂ) : Prop :=
  let c := chartAt ℂ x
  let d := chartAt ℂ (f x)
  let w := d ∘ f ∘ c.symm
  ∀ᵐ z : ℂ ∂volume, z ∈ c.target → f (c.symm z) ∈ d.source →
    DifferentiableAt ℝ w z ∧
      Surface.Beltrami.dbar (fderiv ℝ w z) = μ z * Surface.Beltrami.dz (fderiv ℝ w z)


end FiniteType

/-- The a.e. Beltrami equations of two continuous ring embeddings
force their transition map to be holomorphic. Both local L² bounds
are deduced from the ring hypotheses. -/
theorem External.planar_weyl {D : Set ℂ} (op : IsOpen D) {f g w : ℂ → ℂ}
    {K L : ℝ} (qf : Quasiconformal.Rings.RingOn K D f) (cf : ContinuousOn f D) (injf : InjOn f D)
    (qg : Quasiconformal.Rings.RingOn L D g) (cg : ContinuousOn g D) (injg : InjOn g D)
    (comp : EqOn (w ∘ g) f D) {μ : ℂ → ℂ}
    (eq : ∀ᵐ z : ℂ, z ∈ D → ‖μ z‖ < 1 ∧ DifferentiableAt ℝ f z ∧
      dbar (fderiv ℝ f z) = μ z * dz (fderiv ℝ f z) ∧ DifferentiableAt ℝ g z ∧
      dbar (fderiv ℝ g z) = μ z * dz (fderiv ℝ g z)) :
    ∀ z ∈ D, DifferentiableAt ℂ w (g z) := by
  have hf : Weyl.Admissible D f :=
    ⟨cf,eq.mono fun _ e hz => (e hz).2.1,
      Weyl.localEnergy_of_osc op cf injf (qf.oscillation op cf injf)⟩
  have hg : Weyl.Admissible D g :=
    ⟨cg,eq.mono fun _ e hz => (e hz).2.2.2.1,
      Weyl.localEnergy_of_osc op cg injg (qg.oscillation op cg injg)⟩
  exact Weyl.factor op hf hg injg (fun ou inc => qg.open_image op ou inc) comp (μ := μ)
    (eq.mono fun _ e hz => ⟨(e hz).1, (e hz).2.2.1, (e hz).2.2.2.2⟩)



/-- Quasiregular factorization in arbitrary Riemann surfaces. A finite
exceptional set is removable since the composite is continuous there. -/
theorem External.qc_weyl {X Z U V : Type}
    [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    [TopologicalSpace U] [T2Space U] [ChartedSpace ℂ U] [IsManifold 𝓘(ℂ) ω U]
    [TopologicalSpace V] [T2Space V] [ChartedSpace ℂ V] [IsManifold 𝓘(ℂ) ω V]
    {u : Z ≃ₜ U} {v : X ≃ₜ V} {R : X → Z}
    (qu : ∃ K, Surface.FiniteType.RingQC K u) (qv : ∃ K, Surface.FiniteType.RingQC K v)
    (r : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) R) (fin : ∀ w, (R ⁻¹' {w}).Finite)
    (eq : ∀ᶠ x in cofinite, ∃ μ : ℂ → ℂ, (∀ᵐ z : ℂ ∂volume, ‖μ z‖ < 1) ∧
      Surface.FiniteType.LocalEq (u ∘ R) x μ ∧ Surface.FiniteType.LocalEq v x μ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (u ∘ R ∘ v.symm) := by
  let G := u ∘ R ∘ v.symm
  have cont : Continuous G := u.continuous.comp (r.continuous.comp v.symm.continuous)
  apply RiemannSurface.Cylinders.extend_regular r fin v cont
  filter_upwards [eq] with x ex h
  obtain ⟨μ,bnd,a,b⟩ := ex
  obtain ⟨D,od,xd,inj⟩ := h
  obtain ⟨K,Q⟩ := qu
  obtain ⟨L,P⟩ := qv
  let c := chartAt ℂ x
  let d := chartAt ℂ (u (R x))
  let e := chartAt ℂ (v x)
  have xc : x ∈ c.source := mem_chart_source _ _
  have xd' : u (R x) ∈ d.source := mem_chart_source _ _
  have xe : v x ∈ e.source := mem_chart_source _ _
  have t : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    simpa only [c.left_inv xc] using (c.continuousAt_symm (c.map_source xc)).tendsto
  have ev : ∀ᶠ z in 𝓝 (c x), z ∈ c.target ∧ c.symm z ∈ D ∧
      u (R (c.symm z)) ∈ d.source ∧ v (c.symm z) ∈ e.source := by
    exact (c.open_target.eventually_mem (c.map_source xc)).and
      ((t.eventually (od.eventually_mem xd)).and
        (((u.continuous.tendsto _ |>.comp ((r.continuous.tendsto _).comp t)).eventually
          (d.open_source.eventually_mem xd')).and
        ((v.continuous.tendsto _ |>.comp t).eventually (e.open_source.eventually_mem xe))))
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp ev
  have ic : InjOn c.symm U := c.symm.injOn.mono fun _ hz => (sub hz).1
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  have dc : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) c.symm U :=
    (mdifferentiable_chart (I := 𝓘(ℂ)) x).2.mono fun _ hz => (sub hz).1
  obtain ⟨qf,cf,if'⟩ := Q.patch (r.comp_mdifferentiableOn dc)
    (inj.comp ic (fun _ hz => (sub hz).2.1)) (u (R x)) (fun _ hz => (sub hz).2.2.1)
  obtain ⟨qg,cg,ig⟩ := P.patch dc ic (v x) (fun _ hz => (sub hz).2.2.2)
  let w := d ∘ G ∘ e.symm
  have dw : DifferentiableAt ℂ w (e (v x)) := by
    have s := External.planar_weyl op qf cf if' qg cg ig (w := w) (μ := μ)
    have comp : EqOn (w ∘ (e ∘ v ∘ c.symm)) (d ∘ u ∘ R ∘ c.symm) U := by
      intro z hz
      simp only [w,G,Function.comp_apply,e.left_inv (sub hz).2.2.2,Homeomorph.symm_apply_apply]
    have eq' := s comp (by
      filter_upwards [bnd,a,b] with z wz az bz hz
      exact ⟨wz,(az (sub hz).1 (sub hz).2.2.1).1,(az (sub hz).1 (sub hz).2.2.1).2,
        bz (sub hz).1 (sub hz).2.2.2⟩) _ mem
    change DifferentiableAt ℂ w (e (v (c.symm (c x)))) at eq'
    rwa [c.left_inv xc] at eq'
  exact (inCharts (f := G) (p := v x) (q := u (R x)) xe (by
    change u (R (v.symm (v x))) ∈ d.source
    rwa [Homeomorph.symm_apply_apply])).mpr ⟨cont.continuousAt,dw⟩

end Surface
end
