/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SurfaceCoordinate
public import Foundations.Quasiconformal.AhlforsBers.GlobalDependence
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section
open Set Filter Topology MeasureTheory Surface Surface.FiniteType Function Thurston Thurston.Sphere Surface.SphereQuadratic
open scoped Manifold ContDiff ComplexConjugate OnePoint
noncomputable section
namespace Teichmuller.Gardiner
open Quasiconformal.Tensor
open Surface.Beltrami

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The domain of a holomorphic covering is allowed infinitely many sheets.
Each chart of the lift, however, is a finite parameter of the original surface. -/
structure CoverParameters (D : Set ℂ) (p : ℂ → X) where
  param : ℕ → Param X
  subset : ∀ i, (param i).U ⊆ D
  agrees : ∀ i, EqOn (param i).f p (param i).U
  cover : D ⊆ ⋃ i, (param i).U

theorem cover_parameters_of_local {D : Set ℂ} {p : ℂ → X}
    (locally : ∀ z ∈ D, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ⊆ D ∧ InjOn p U)
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p D) :
    Nonempty (CoverParameters D p) := by
  classical
  have loc (z : ℂ) : ∃ a : Param X, a.U ⊆ D ∧ EqOn a.f p a.U ∧ (z ∈ D → z ∈ a.U) := by
    by_cases hz : z ∈ D
    · obtain ⟨U,ou,vm,sub,iz⟩ := locally z hz
      refine ⟨⟨U,ou,p,hol.mono sub,?_⟩,sub,(fun _ _ => rfl),fun _ => vm⟩
      intro x
      apply Set.Subsingleton.finite
      intro a ha b hb
      exact iz ha.1 hb.1 (ha.2.trans hb.2.symm)
    · exact ⟨⟨∅,isOpen_empty,p,hol.mono (empty_subset _),fun _ => by simp⟩,
        empty_subset _,(fun _ _ => rfl),fun h => (hz h).elim⟩
  choose a sub eq mem using loc
  obtain ⟨n,hn⟩ := (HereditarilyLindelofSpace.isLindelof D).indexed_countable_subcover
    (fun z => (a z).U) (fun z => (a z).op) (fun z hz => mem_iUnion.mpr ⟨z,mem z hz⟩)
  exact ⟨⟨a ∘ n,fun i => sub (n i),fun i => eq (n i),hn⟩⟩

theorem cover_parameters {D : Set ℂ} {p : ℂ → X}
    (op : IsOpen D) (cov : IsCoveringMap (D.domRestrict p))
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p D) :
    Nonempty (CoverParameters D p) := by
  apply cover_parameters_of_local _ hol
  intro z hz
  obtain ⟨V,vo,vm,vi⟩ := cov.isLocalHomeomorph.isLocallyInjective ⟨z,hz⟩
  let U := Subtype.val '' V
  refine ⟨U,op.isOpenMap_subtypeVal _ vo,⟨⟨z,hz⟩,vm,rfl⟩,
    (fun _ ⟨v,_,e⟩ => e ▸ v.property),?_⟩
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ e
  exact congrArg Subtype.val (vi hv hw e)

namespace CoverParameters
variable {D : Set ℂ} {p : ℂ → X} (C : CoverParameters D p)

private theorem same (η : tensors X) (a b : Param X)
    (eq : EqOn a.f b.f (a.U ∩ b.U)) :
    ∀ᵐ z : ℂ, z ∈ a.U ∩ b.U → η.val a z = η.val b z := by
  have h := η.property.2 a b (a.U ∩ b.U) (a.op.inter b.op) inter_subset_left
    id differentiableOn_id inter_subset_right eq
  simpa only [id_eq,deriv_id,map_one,mul_one,div_one] using h

/-- A zero-extended lift is characterized by all the local parameters. -/
def Matches (η : tensors X) (μ : Coeff) : Prop :=
  (∀ᵐ z : ℂ, z ∉ D → μ z = 0) ∧
  ∀ i, ∀ᵐ z : ℂ, z ∈ (C.param i).U → μ z = η.val (C.param i) z

theorem matches_unique {η : tensors X} {μ ν : Coeff}
    (hm : C.Matches η μ) (hn : C.Matches η ν) : μ = ν := by
  apply Lp.ext
  filter_upwards [hm.1,hn.1,ae_all_iff.mpr hm.2,ae_all_iff.mpr hn.2] with z m n a b
  by_cases hz : z ∈ D
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (C.cover hz)
    exact (a i hi).trans (b i hi).symm
  · rw [m hz,n hz]

theorem exists_matches (η : tensors X) : ∃ μ : Coeff, C.Matches η μ ∧ ‖μ‖ ≤ ‖η‖ := by
  classical
  let U (i : ℕ) := (C.param i).U
  let V := disjointed U
  have mv (i : ℕ) : MeasurableSet (V i) := by
    rw [show V = disjointed U from rfl,disjointed_apply,Finset.sup_eq_iSup]
    exact (C.param i).op.measurableSet.diff (MeasurableSet.iUnion
      fun j => MeasurableSet.iUnion fun _ => (C.param j).op.measurableSet)
  have cover : (⋃ i, V i) = D := by
    rw [show V = disjointed U from rfl,iUnion_disjointed]
    exact Subset.antisymm (iUnion_subset C.subset) C.cover
  have sv (i : ℕ) : V i ⊆ U i := disjointed_subset U i
  obtain ⟨g,mg,eq⟩ := exists_measurable_piecewise V mv (fun i => ⇑(η.val (C.param i)))
    (fun i => (Lp.stronglyMeasurable (η.val (C.param i))).measurable) (by
      intro i j ne z hz
      exact (Set.disjoint_left.mp (disjoint_disjointed U ne) hz.1 hz.2).elim)
  let f := (⋃ i, V i).indicator g
  have mf : Measurable f := mg.indicator (.iUnion mv)
  have on_piece (i : ℕ) (z : ℂ) (hz : z ∈ V i) : f z = η.val (C.param i) z :=
    (indicator_of_mem (mem_iUnion.mpr ⟨i,hz⟩) g).trans (eq i hz)
  have hb : ∀ᵐ z : ℂ, ‖f z‖ ≤ ‖η‖ := by
    filter_upwards [ae_all_iff.mpr (fun i => ae_bound (η.val (C.param i)))] with z h
    by_cases hz : z ∈ ⋃ i, V i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      rw [on_piece i z hi]
      exact (h i).trans (η.val.norm_coe_le_norm _)
    · rw [show f z = 0 from indicator_of_notMem hz _,norm_zero]
      exact norm_nonneg _
  have lp : MemLp f ⊤ volume := memLp_top_of_bound mf.aestronglyMeasurable _ hb
  refine ⟨lp.toLp f,⟨?_,?_⟩,?_⟩
  · filter_upwards [lp.coeFn_toLp] with z hz out
    rw [hz,show f z = 0 from indicator_of_notMem (by rwa [cover]) _]
  · intro i
    have e (j : ℕ) := same η (C.param j) (C.param i)
      (fun z h => (C.agrees j h.1).trans (C.agrees i h.2).symm)
    filter_upwards [lp.coeFn_toLp,ae_all_iff.mpr e] with z hz h hi
    obtain ⟨j,hj⟩ := mem_iUnion.mp (show z ∈ ⋃ j, V j by rw [cover]; exact C.subset i hi)
    rw [hz,on_piece j z hj,h j ⟨sv j hj,hi⟩]
  · apply Lp.norm_le_of_ae_bound_top (norm_nonneg η)
    filter_upwards [lp.coeFn_toLp,hb] with z hz b using hz.symm ▸ b

def liftFun (η : tensors X) : Coeff := (C.exists_matches η).choose
theorem lift_matches (η : tensors X) : C.Matches η (C.liftFun η) :=
  (C.exists_matches η).choose_spec.1
theorem lift_bound (η : tensors X) : ‖C.liftFun η‖ ≤ ‖η‖ :=
  (C.exists_matches η).choose_spec.2

def liftLinear : tensors X →ₗ[ℂ] Coeff where
  toFun := C.liftFun
  map_add' η ξ := by
    apply C.matches_unique (C.lift_matches (η+ξ))
    obtain ⟨a,b⟩ := C.lift_matches η
    obtain ⟨c,d⟩ := C.lift_matches ξ
    constructor
    · filter_upwards [a,c,Lp.coeFn_add (C.liftFun η) (C.liftFun ξ)] with z a c e hz
      rw [e,Pi.add_apply,a hz,c hz,add_zero]
    · intro i
      filter_upwards [b i,d i,Lp.coeFn_add (C.liftFun η) (C.liftFun ξ),
        Lp.coeFn_add (η.val (C.param i)) (ξ.val (C.param i))] with z b d e h hz
      rw [e,Pi.add_apply,b hz,d hz]
      exact h.symm
  map_smul' t η := by
    apply C.matches_unique (C.lift_matches (t • η))
    obtain ⟨a,b⟩ := C.lift_matches η
    constructor
    · filter_upwards [a,Lp.coeFn_smul t (C.liftFun η)] with z a e hz
      simp only [RingHom.id_apply]
      rw [e,Pi.smul_apply,a hz,smul_zero]
    · intro i
      filter_upwards [b i,Lp.coeFn_smul t (C.liftFun η),
        Lp.coeFn_smul t (η.val (C.param i))] with z b e h hz
      simp only [RingHom.id_apply]
      rw [e,Pi.smul_apply,b hz]
      exact h.symm

/-- Lift the intrinsic tensor to the covering plane, extending by zero
outside the chosen domain. The map is complex-linear and contractive. -/
def lift : tensors X →L[ℂ] Coeff :=
  C.liftLinear.mkContinuous 1 (fun η => by rw [one_mul]; exact C.lift_bound η)

theorem lift_contracts (η : tensors X) : ‖C.lift η‖ ≤ ‖η‖ := C.lift_bound η

theorem lift_local (η : tensors X) (a : Param X) (sub : a.U ⊆ D) (eq : EqOn a.f p a.U) :
    ∀ᵐ z : ℂ, z ∈ a.U → C.lift η z = η.val a z := by
  have h (i : ℕ) := same η (C.param i) a (fun z hz => (C.agrees i hz.1).trans (eq hz.2).symm)
  filter_upwards [ae_all_iff.mpr (C.lift_matches η).2,ae_all_iff.mpr h] with z a₁ b hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (C.cover (sub hz))
  exact (a₁ i hi).trans (b i ⟨hi,hz⟩)

/-- The lift satisfies the Beltrami transformation rule for every
holomorphic injective symmetry of the covering map. -/
theorem lift_equivariant (η : tensors X) (op : IsOpen D)
    {h : ℂ → ℂ} (hol : DifferentiableOn ℂ h D) (inj : InjOn h D)
    (maps : MapsTo h D D) (deck : EqOn (p ∘ h) p D) :
    ∀ᵐ z : ℂ, z ∈ D → C.lift η z =
      C.lift η (h z) * conj (deriv h z) / deriv h z := by
  let U (i : ℕ) := (C.param i).U
  let V (i j : ℕ) := U i ∩ (h ⁻¹' U j ∩ D)
  have sub (i j : ℕ) : V i j ⊆ D := fun _ hz => hz.2.2
  have ov (i j : ℕ) : IsOpen (V i j) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem ((C.param i).op.mem_nhds hz.1)
      (inter_mem ((hol.differentiableAt (op.mem_nhds hz.2.2)).continuousAt
        ((C.param j).op.mem_nhds hz.2.1)) (op.mem_nhds hz.2.2))
  have e (i j : ℕ) := η.property.2 (C.param i) (C.param j) (V i j) (ov i j)
    inter_subset_left h (hol.mono (sub i j)) (fun _ hz => hz.2.1) (fun z hz =>
      (C.agrees i hz.1).trans ((deck hz.2.2).symm.trans (C.agrees j hz.2.1).symm))
  have reg : ∀ z ∈ D, deriv h z ≠ 0 := by
    intro z hz
    exact Surface.SphereQuadratic.derivative_of_injective
      (hol.analyticAt (op.mem_nhds hz)) (op.mem_nhds hz) inj
  have ae (j : ℕ) : ∀ᵐ z : ℂ, z ∈ D → h z ∈ U j →
      C.lift η (h z) = η.val (C.param j) (h z) := by
    have a := (C.lift_matches η).2 j
    filter_upwards [ae_preimage_on_regular h (ae_iff.mp a)] with z hz zd zj
    exact (not_not.mp (hz ⟨_,(hol.analyticAt (op.mem_nhds zd)).hasStrictDerivAt,reg z zd⟩)) zj
  filter_upwards [ae_all_iff.mpr (C.lift_matches η).2,
    ae_all_iff.mpr ae,ae_all_iff.mpr (fun i => ae_all_iff.mpr (e i))] with z a b c hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (C.cover hz)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (C.cover (maps hz))
  have e₁ : C.lift η z = η.val (C.param i) z := a i hi
  rw [e₁,b j hz hj,c i j ⟨hi,hj,hz⟩]

open Quasiconformal.AhlforsBers in
theorem lift_motion_analytic (η : tensors X) (small : ‖η‖ < 1) (w : ℂ) :
    AnalyticAt ℂ (fun v : tensors X => actualSolution (C.lift v) w) η :=
  (actualSolution_analytic (C.lift η) ((C.lift_contracts η).trans_lt small) w).comp
    (C.lift.analyticAt η)

open Quasiconformal.AhlforsBers in
theorem lift_motion_derivative (η : tensors X) (w : ℂ) :
    fderiv ℂ (fun v : tensors X => actualSolution (C.lift v) w) 0 η =
      rayVelocity (C.lift η) w := by
  have dz := (actualSolution_analytic (0:Surface.Beltrami.Coeff) (by simp) w).hasStrictFDerivAt
  have dz' : HasStrictFDerivAt (fun ν => actualSolution ν w)
      (fderiv ℂ (fun ν => actualSolution ν w) 0) (C.lift 0) := by simpa using dz
  have d := dz'.comp (0 : tensors X) C.lift.hasStrictFDerivAt
  rw [d.hasFDerivAt.fderiv]
  exact actualSolution_fderiv_zero_apply w (C.lift η)

def liftDisk (η : tensors X) (small : ‖η‖ < 1) : Disk :=
  ⟨C.lift η,mem_ball_zero_iff.mpr ((C.lift_contracts η).trans_lt small)⟩

/-- The deformed deck maps are holomorphic on the image of the covering
domain. This is the analytic part of the conjugacy construction. -/
theorem lift_deck_holomorphic (η : tensors X) (small : ‖η‖ < 1) (op : IsOpen D)
    {h : ℂ → ℂ} (hol : DifferentiableOn ℂ h D) (inj : InjOn h D)
    (maps : MapsTo h D D) (deck : EqOn (p ∘ h) p D) :
    let u := planeSolution (C.liftDisk η small)
    DifferentiableOn ℂ (u ∘ h ∘ u.symm) (u '' D) :=
  affine_change op hol inj (C.lift_equivariant η op hol inj maps deck)

theorem lift_holomorphic_off (η : tensors X) (small : ‖η‖ < 1) {E : Set ℂ}
    (op : IsOpen E) (sub : E ⊆ Dᶜ) :
    DifferentiableOn ℂ (planeSolution (C.liftDisk η small)) E := by
  let ν : Disk := ⟨0,mem_ball_zero_iff.mpr (by simp)⟩
  have zero : planeSolution ν = Homeomorph.refl ℂ := by
    ext1 z
    change affine (solutionMap 0).val z = z
    rw [Quasiconformal.AhlforsBers.zero_solution_map]
    simp [affine]
  have eq : ∀ᵐ z : ℂ, z ∈ E → ν.val z =
      (C.liftDisk η small).val (id z) * conj (deriv id z) / deriv id z := by
    filter_upwards [Lp.coeFn_zero ℂ ⊤ (volume : Measure ℂ), (C.lift_matches η).1] with z a b hz
    change (0 : Coeff) z = C.liftFun η (id z) * _ / _
    rw [a, id_eq,b (sub hz),zero_mul,zero_div]
    rfl
  have h := affine_change (μ := ν) (ν := C.liftDisk η small) op differentiableOn_id
    (injOn_id E) eq
  rw [zero,Homeomorph.refl_symm] at h
  change DifferentiableOn ℂ (planeSolution (C.liftDisk η small)) (id '' E) at h
  simpa only [image_id] using h

end CoverParameters
end Teichmuller.Gardiner
end
