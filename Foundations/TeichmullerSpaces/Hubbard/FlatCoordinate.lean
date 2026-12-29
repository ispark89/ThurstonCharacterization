/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.GlobalPieces
public import Foundations.TeichmullerSpaces.Hubbard.Horizontal
public import Foundations.Quasiconformal.Weyl.RingRegularity

@[expose] public section
open Surface Surface.FiniteType Thurston Set Filter Topology MeasureTheory Complex Function
open Surface.Weyl RiemannSurface.Flat Quasiconformal.Rings
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Hubbard

variable {S X Z : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
  {P : Set X} {q : QuadraticDifferential P} {K L : ℝ} {g h : X ≃ₜ Z} {pos : 0 < K}
  {D : Set ℂ} {f : ℂ → X}

namespace StretchAtlas
variable (C : StretchAtlas q h pos)

/-- The competitor in a source natural parameter and a flat target chart. -/
def pull (i : ℕ) (g : X ≃ₜ Z) (f : ℂ → X) : ℂ → ℂ :=
  invFunOn (C.g i) (C.E i) ∘ g ∘ f

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] [T2Space Z] [IsManifold 𝓘(ℂ) ω Z] in
theorem pull_spec (i : ℕ) {z : ℂ} (hz : g (f z) ∈ C.g i '' C.E i) :
    C.pull i g f z ∈ C.E i ∧ C.g i (C.pull i g f z) = g (f z) :=
  invFunOn_pos hz

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] [T2Space Z] [IsManifold 𝓘(ℂ) ω Z] in
theorem open_pull (i : ℕ) (g : X ≃ₜ Z) (op : IsOpen D) (nf : NaturalDevelopment q D f) :
    IsOpen (D ∩ (g ∘ f) ⁻¹' (C.g i '' C.E i)) :=
  (g.continuous.comp_continuousOn nf.hol.continuousOn).isOpen_inter_preimage op (C.target_open i)

variable [SecondCountableTopology Z]

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem pull_admissible (i : ℕ) (qc : RingQC L g) (op : IsOpen D)
    (nf : NaturalDevelopment q D f) (inj : InjOn f D) :
    Admissible (D ∩ (g ∘ f) ⁻¹' (C.g i '' C.E i)) (C.pull i g f) := by
  let U := D ∩ (g ∘ f) ⁻¹' (C.g i '' C.E i)
  have maps : MapsTo (g ∘ f) U (C.g i '' C.E i) := fun _ hz => hz.2
  have di := (parameter_inverse (C.open_E i) (C.hol i) (C.target_inj i)).2.1
  have ji := invFunOn_injOn_image (C.g i) (C.E i)
  have ring : RingOn L U (C.pull i g f) := by
    refine ⟨qc.1,?_⟩
    intro A sub
    obtain ⟨B,rb,mb⟩ := patch_cylinder nf.hol inj A (sub.trans inter_subset_left)
    obtain ⟨M,rm,lo,hi⟩ := qc.2 B
    have inc : M.region ⊆ C.g i '' C.E i := by
      rw [rm,rb,image_image]
      exact (maps.mono_left sub).image_subset
    obtain ⟨N,rn,mn⟩ := patch_cylinder di ji M inc
    rw [mb] at lo hi
    refine ⟨N,?_,mn.symm ▸ lo,mn.symm ▸ hi⟩
    rw [rn,rm,rb,image_image,image_image]; rfl
  exact ring.admissible (C.open_pull i g op nf)
    (di.continuousOn.comp ((g.continuous.comp_continuousOn nf.hol.continuousOn).mono inter_subset_left) maps)
    (ji.comp (g.injective.comp_injOn (inj.mono inter_subset_left)) maps)

end StretchAtlas

variable [SecondCountableTopology Z] [CompactSpace X] [CompactSpace Z]
  {C : StretchAtlas (opposite q) h pos} {H : X → ℝ}

/-- In flat coordinates the Euclidean speed of the real-direction derivative
of the competitor is precisely the horizontal comparison field. -/
theorem HorizontalSpeed.ae_pull (speed : HorizontalSpeed C g H)
    (b : S ≃ₜ X) (bs : IsOrientationPreservingMarking b)
    (orient : IsOrientationPreservingMarking (b.trans g)) (qc : RingQC L g)
    (op : IsOpen D) (nf : NaturalDevelopment (opposite q) D f) (i : ℕ) :
    ∀ᵐ z : ℂ, z ∈ D ∩ (g ∘ f) ⁻¹' (C.g i '' C.E i) →
      ‖fderiv ℝ (C.pull i g f) z 1‖ = H (f z) := by
  let V (y : Z) := (chartAt ℂ y).source
  obtain ⟨s,cov⟩ := isCompact_univ.elim_finite_subcover V (fun y => (chartAt ℂ y).open_source)
    (fun y _ => mem_iUnion.mpr ⟨y,mem_chart_source _ _⟩)
  filter_upwards [ae_all_iff.mpr (fun j : ↥s => speed.ae_parameter b bs orient qc op nf j.val)]
    with z all m
  obtain ⟨y,hy,src⟩ := mem_iUnion₂.mp (cov (mem_univ (g (f z))))
  obtain ⟨dw,eq⟩ := all ⟨y,hy⟩ m.1 src
  let a := chartAt ℂ y
  let w := a ∘ g ∘ f
  have patch : w z ∈ C.patch y i := by
    refine ⟨a.map_source src,?_⟩
    change a.symm (a (g (f z))) ∈ C.g i '' C.E i
    rw [a.left_inv src]; exact m.2
  have germ : C.pull i g f =ᶠ[𝓝 z] C.flatCoord y i ∘ w := by
    have ct := g.continuous.comp_continuousOn nf.hol.continuousOn
    filter_upwards [ct.continuousAt (op.mem_nhds m.1) (a.open_source.mem_nhds src)] with t ht
    exact congrArg (invFunOn (C.g i) (C.E i)) (a.left_inv ht).symm
  have df := (C.flatCoord_diff patch).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have db := (df.comp z dw.hasFDerivAt).congr_of_eventuallyEq germ
  change C.targetLength y (w z) * ‖fderiv ℝ w z 1‖ = H (f z) at eq
  rw [db.fderiv,← eq,C.targetLength_eq patch]
  change ‖fderiv ℝ w z 1 * deriv (C.flatCoord y i) (w z)‖ = _
  rw [norm_mul,mul_comm]

end Teichmuller.Hubbard
