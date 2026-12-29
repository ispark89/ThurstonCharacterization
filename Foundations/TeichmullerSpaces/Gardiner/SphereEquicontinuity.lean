/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SphereCompactness
public import Foundations.TeichmullerSpaces.Gardiner.DiskCoverEquicontinuity
public import TeichmullerSpace.NormalForm
public import Foundations.Quasiconformal.Beltrami.AEFamily

@[expose] public section
open Set Filter Topology Function Surface Surface.FiniteType Thurston Thurston.Sphere
open scoped Uniformity Manifold ContDiff Thurston.Sphere OnePoint
noncomputable section

namespace Teichmuller.Gardiner
open Teichmuller.Extremal Quasiconformal.Rings Surface.Beltrami

/-- The converse compact-family step needed here: a compact subset of
the compact-open function space on a locally compact domain is
equicontinuous. This uses continuity of joint evaluation and the tube
lemma, not the existence of extremal maps. -/
theorem equicontinuous_of_compact_family {X Z : Type} [TopologicalSpace X]
    [LocallyCompactSpace X] [UniformSpace Z] {L : Set C(X,Z)} (cp : IsCompact L) :
    Equicontinuous (fun f : L => ⇑f.val) := by
  intro x U hU
  have near (f : C(X,Z)) (hf : f ∈ L) :
      ∀ᶠ z : X × C(X,Z) in 𝓝 (x,f), (z.2 x,z.2 z.1) ∈ U := by
    have cont : Continuous (fun z : X × C(X,Z) => (z.2 x,z.2 z.1)) :=
      (continuous_snd.eval_const x).prodMk (continuous_snd.eval continuous_fst)
    have h : (f x,f x) ∈ interior U := refl_mem_uniformity (interior_mem_uniformity hU)
    exact (cont.continuousAt.eventually (isOpen_interior.eventually_mem h)).mono
      fun _ hz => interior_subset hz
  filter_upwards [cp.eventually_forall_of_forall_eventually (P := fun y f => (f x,f y) ∈ U) near] with y hy
  exact fun i => hy i.val i.property

/-- The entire normalized K-ring-QC family on the Riemann sphere is
equicontinuous. The coefficient bound and compact solution envelope
were previously proved using the MRMT. -/
theorem normalized_ringQC_equicontinuous {ι : Type} {K : ℝ} (one : 1 ≤ K)
    (g : ι → Y ≃ₜ Y) (ng : ∀ i, Normalized (g i))
    (qc : ∀ i, SphereQuadratic.RingQC K (g i)) :
    letI : UniformSpace Y := uniformSpaceOfCompactR1
    Equicontinuous (fun i (z : Y) => g i z) := by
  let : UniformSpace Y := uniformSpaceOfCompactR1
  obtain ⟨k,kn,kl,h⟩ := uniform_parameters one
  obtain ⟨L,cp,inside⟩ := normalizedSolution_compact_envelope kn kl
  have mem (i : ι) : (g i).toContinuousMap ∈ L := by
    obtain ⟨μ,b,e⟩ := h (g i) (ng i) (qc i)
    rw [e]
    exact inside μ b
  exact (equicontinuous_of_compact_family cp).comp (fun i => ⟨(g i).toContinuousMap,mem i⟩)

/-- A biholomorphic chart change has ring constant one. -/
theorem holomorphic_ring_one {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] {h : X ≃ₜ Z}
    (dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) : RingQC 1 h := by
  refine ⟨le_rfl,fun A => ?_⟩
  obtain ⟨B,e,v⟩ := patch_cylinder dh.mdifferentiableOn h.injective.injOn A (subset_univ _)
  exact ⟨B,e,by rw [v,div_one],by rw [v,one_mul]⟩

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S} {M N : MarkedRiemannSurface S P} {K : ℝ}

/-- Equicontinuity of all marked representatives between conformal
spheres with three distinct marked points. The maps need not initially
be normalized, since fixed conformal coordinate changes normalize them
all simultaneously. -/
theorem equiRepresentatives_of_spherical (sph : Spherical S ∅)
    (three : ∃ p ∈ P, ∃ x ∈ P, ∃ y ∈ P, p ≠ x ∧ p ≠ y ∧ x ≠ y)
    (one : 1 ≤ K) : EquiRepresentatives M N K := by
  classical
  let := N.f.compactSpace
  let : UniformSpace N.X := uniformSpaceOfCompactR1
  let : UniformSpace Y := uniformSpaceOfCompactR1
  obtain ⟨p,hp,x,hx,y,hy,px,py,xy⟩ := three
  obtain ⟨a₀,da₀,ia₀⟩ := (Surface.External.spherical_uniformization finite_empty
    (M.remark ∅)) sph
  obtain ⟨b₀,db₀,ib₀⟩ := (Surface.External.spherical_uniformization finite_empty
    (N.remark ∅)) sph
  obtain ⟨c,dc,c0,c1,c2⟩ := normalize
    ((M.f.trans a₀).injective.ne px) ((M.f.trans a₀).injective.ne py)
    ((M.f.trans a₀).injective.ne xy)
  obtain ⟨d,dd,d0,d1,d2⟩ := normalize
    ((N.f.trans b₀).injective.ne px) ((N.f.trans b₀).injective.ne py)
    ((N.f.trans b₀).injective.ne xy)
  let a : M.X ≃ₜ Y := a₀.trans c
  let b : N.X ≃ₜ Y := b₀.trans d
  have da : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) a := dc.comp da₀
  have db : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) b := dd.comp db₀
  have ia : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) a.symm := ia₀.comp (inverse_holomorphic dc)
  have ib : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) b.symm := ib₀.comp (inverse_holomorphic dd)
  choose g eq qc pos iso using fun i : Representatives M N K => i.property
  let F (i : Representatives M N K) := (a.symm.trans (g i)).trans b
  have marks (i : Representatives M N K) (z : S) (hz : z ∈ P) :
      g i (M.f z) = N.f z := eqOn_of_isotopic (iso i) hz
  have fixed (i : Representatives M N K) (z : S) (hz : z ∈ P) :
      F i (a (M.f z)) = b (N.f z) := by
    change b (g i (a.symm (a (M.f z)))) = _
    rw [a.symm_apply_apply,marks i z hz]
  have normf (i : Representatives M N K) : Normalized (F i) := by
    have f0 := fixed i p hp
    have f1 := fixed i x hx
    have f2 := fixed i y hy
    change F i (c (a₀ (M.f p))) = d (b₀ (N.f p)) at f0
    change F i (c (a₀ (M.f x))) = d (b₀ (N.f x)) at f1
    change F i (c (a₀ (M.f y))) = d (b₀ (N.f y)) at f2
    rw [show c (a₀ (M.f p)) = (∞ : Y) from c0,show d (b₀ (N.f p)) = (∞ : Y) from d0] at f0
    rw [show c (a₀ (M.f x)) = ((0:ℂ):Y) from c1,show d (b₀ (N.f x)) = ((0:ℂ):Y) from d1] at f1
    rw [show c (a₀ (M.f y)) = ((1:ℂ):Y) from c2,show d (b₀ (N.f y)) = ((1:ℂ):Y) from d2] at f2
    exact ⟨f1,f2,f0⟩
  have qa := holomorphic_ring_one ia
  have qb := holomorphic_ring_one db
  have af := positive_of_biholomorph M a da ia
  have qF (i : Representatives M N K) : SphereQuadratic.RingQC K (F i) := by
    let G : MarkedRiemannSurface S P := { N with f := M.f.trans (g i), orientation := pos i }
    have bf : PositiveMarking ((M.f.trans (g i)).trans b) :=
      positive_of_biholomorph G b db ib
    have p := (Positive.of_marking af).symm.trans (Positive.of_marking bf)
    have e : (M.f.trans a).symm.trans ((M.f.trans (g i)).trans b) = F i := by
      ext z
      change b (g i (M.f (M.f.symm (a.symm z)))) = _
      rw [M.f.apply_symm_apply]
      rfl
    rw [e] at p
    apply SphereQuadratic.RingQC.ofFT _ p.marking
    simpa only [F,one_mul,mul_one] using (qa.trans (qc i)).trans qb
  have equi := normalized_ringQC_equicontinuous one F normf qF
  intro z U hU
  have unif : UniformContinuous b.symm := CompactSpace.uniformContinuous_of_continuous b.symm.continuous
  have pre : (fun t : Y × Y => (b.symm t.1,b.symm t.2)) ⁻¹' U ∈ 𝓤 Y :=
    unif hU
  filter_upwards [a.continuous.continuousAt.eventually (equi (a z) _ pre)] with w hw
  intro i
  have e := hw i
  change (b.symm (F i (a z)),b.symm (F i (a w))) ∈ U at e
  have val (t : M.X) : b.symm (F i (a t)) = i.val t := by
    change b.symm (b (g i (a.symm (a t)))) = _
    rw [a.symm_apply_apply,b.symm_apply_apply]
    exact congrArg (fun f : C(M.X,N.X) => f t) (eq i)
  rwa [val z,val w] at e

end Teichmuller.Gardiner
end
