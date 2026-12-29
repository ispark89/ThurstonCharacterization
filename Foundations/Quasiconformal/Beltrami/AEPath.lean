/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.AEConvergence
public import Foundations.TeichmullerSpaces.InfinitesimalInput
public import Foundations.TeichmullerSpaces.Deformation.SharpAtlas
public import Foundations.TeichmullerSpaces.Extremal.AscoliExtremal
public import Foundations.Quasiconformal.Beltrami.TentCoefficients
public import Foundations.SurfaceTopology.Isotopy.MotionPaths
@[expose] public section
open Quasiconformal.Rings Teichmuller.Deformation
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Manifold Thurston.Sphere OnePoint unitInterval
noncomputable section
namespace Surface.Beltrami

private def seg (μ ν : Disk) (t : I) : Disk :=
  ⟨(1 - (t:ℝ)) • μ.val + (t:ℝ) • ν.val, (convex_ball (0:Coeff) 1)
    μ.property ν.property (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)⟩

private theorem seg0 (μ ν : Disk) : seg μ ν 0 = μ := Subtype.ext (by simp [seg])
private theorem seg1 (μ ν : Disk) : seg μ ν 1 = ν := Subtype.ext (by simp [seg])

variable {a : ℕ → Disk} {μ : Disk} {k : ℝ}

private theorem seg_ae (conv : ∀ᵐ z : ℂ, Tendsto (fun n => (a n).val z) atTop (𝓝 (μ.val z)))
    (t : ℕ → I) :
    ∀ᵐ z : ℂ, Tendsto (fun n => (seg μ (a n) (t n)).val z) atTop (𝓝 (μ.val z)) := by
  have p (n : ℕ) : ∀ᵐ z : ℂ, (seg μ (a n) (t n)).val z =
      (1-(t n:ℝ)) • μ.val z + (t n:ℝ) • (a n).val z := by
    filter_upwards [Lp.coeFn_add ((1-(t n:ℝ)) • μ.val) ((t n:ℝ) • (a n).val),
      Lp.coeFn_smul (1-(t n:ℝ)) μ.val,Lp.coeFn_smul (t n:ℝ) (a n).val] with z h g e
    exact h.trans (congrArg₂ (· + ·) g e)
  filter_upwards [conv,ae_all_iff.mpr p] with z h e
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (tendsto_iff_norm_sub_tendsto_zero.mp h)
  intro n
  simp only [e,sub_smul,one_smul,sub_add_eq_add_sub]
  rw [show μ.val z + (t n:ℝ) • (a n).val z - (t n:ℝ) • μ.val z - μ.val z =
    (t n:ℝ) • ((a n).val z - μ.val z) by rw [smul_sub]; abel,norm_smul,
    Real.norm_of_nonneg (t n).property.1]
  exact mul_le_of_le_one_left (norm_nonneg _) (t n).property.2

private theorem tent_ring {ι : Type} [Fintype ι] (p : ι → ℂ) {R : ℝ} (hr : 0 < R)
    {J : ℝ} (j : 1 < J) :
    ∀ᶠ d in 𝓝 (0 : ι → ℂ), Surface.FiniteType.RingQC J (Tent.maps p R d) := by
  obtain ⟨m,hm,center,ev⟩ := tent_coefficients_center (Homeomorph.refl Y)
    (SphereQuadratic.RingQC.ofFT (Surface.FiniteType.RingQC.refl _) positiveId) p hr
    (t := (0 : ι → ℂ)) (d := id) rfl (Eventually.of_forall fun _ => differentiableAt_id)
  have zero : (m 0).val = 0 := by
    have e : affine (Homeomorph.refl Y) = id := by ext z; simp [affine]
    rw [e] at center
    apply Lp.ext
    filter_upwards [center,Lp.coeFn_zero ℂ ⊤ (volume : Measure ℂ)] with z hz he
    rw [he]
    simpa [dbar,dz,Complex.I_mul_I] using hz.symm
  have t : Tendsto (fun d => (m d).val) (𝓝 0) (𝓝 0) := by simpa only [zero] using hm.self_of_nhds.continuousAt.tendsto
  filter_upwards [ev,t.eventually (Teichmuller.Deformation.small_distortion _ (sub_pos.mpr j))] with d hd q
  rw [show inDisk (m d).val = m d from Subtype.ext (inDisk_val (m d).property),
      add_sub_cancel] at q
  let g := (solution (m d)).val.symm.trans ((Homeomorph.refl Y).trans (Tent.maps p R d))
  have r : Surface.FiniteType.RingQC 1 g := by
    refine ⟨le_rfl,fun A => ?_⟩
    obtain ⟨B,e,v⟩ := Quasiconformal.Rings.patch_cylinder hd.mdifferentiableOn g.injective.injOn A (subset_univ _)
    exact ⟨B,e,by rw [v,div_one],by rw [v,one_mul]⟩
  have e : (solution (m d)).val.trans g = Tent.maps p R d := by ext; simp [g]
  simpa only [e,mul_one] using q.trans r

private theorem all_times {P : ℕ → I → Prop} (h : ∀ t : ℕ → I, ∀ᶠ n in atTop, P n (t n)) :
    ∀ᶠ n in atTop, ∀ t, P n t := by
  classical
  have select (n : ℕ) : ∃ t, P n t → ∀ u, P n u := by
    by_cases b : ∀ t, P n t
    · exact ⟨0,fun _ => b⟩
    push Not at b
    obtain ⟨u,bu⟩ := b
    exact ⟨u,fun hu => (bu hu).elim⟩
  choose t st using select
  exact (h t).mono st

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S] {P : Set S}

omit [CompactSpace S] in
private theorem by_motion (A B : SphereMarking S) (g : Y ≃ₜ Y)
    {J : ℝ} (q : Surface.FiniteType.RingQC J g) (pos : PositiveMarking g)
    (iso : SurfaceIsotopicRel (A.val.trans g).toContinuousMap B.val.toContinuousMap P) :
    Surface.FiniteType.RepresentsQC (A.property.marked P) (B.property.marked P) J :=
  ⟨g,q,((Positive.of_marking A.property).trans (Positive.of_marking pos)).marking.oriented,iso⟩

private def diffAt {ι : Type} (y : ι → ℂ) (μ ν : Disk) (t : I) (i : ι) :=
  planeSolution (seg μ ν t) (y i) - planeSolution μ (y i)

private theorem tent_move {ι : Type} [Fintype ι] (y : ι → ℂ) (μ ν : Disk)
    {R : ℝ} (sep : ∀ i j, i ≠ j → R ≤ dist (planeSolution μ (y i)) (planeSolution μ (y j)))
    (t : I) (small : Tent.size (diffAt y μ ν t) < R) (i : ι) :
    Tent.maps (fun i => planeSolution μ (y i)) R (diffAt y μ ν t)
      ((solution μ).val (y i)) = (solution (seg μ ν t)).val (y i) := by
  have w (b : Disk) : (solution b).val (y i) = (planeSolution b (y i) : Y) :=
    (south.left_inv (finite_image (normalized b).2.2 (y i))).symm
  rw [w μ,w (seg μ ν t)]
  have e := Tent.place (p := fun j => planeSolution μ (y j)) sep small i
  simp only [diffAt,add_sub_cancel] at e
  exact e

end Surface.Beltrami
end
