/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Deformation.ModuliContinuity
public import Foundations.TeichmullerSpaces.Deformation.RelativeMetricSmall
@[expose] public section
open Surface Surface.FiniteType Thurston Thurston.Sphere Set Function Filter Topology
open scoped Manifold Thurston.Sphere OnePoint unitInterval
noncomputable section
namespace Teichmuller.Deformation
open SphereQuadratic Surface.Beltrami
open Quasiconformal.AhlforsBers (actualSolution actualSolution_analytic normalizedSolution_joint_continuous)
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}


theorem moduli_of_order (fin : P.Finite) (sphere : Nonempty (S ≃ₜ Y)) (o : LabelOrder P) :
    letI := metric fin (Or.inl sphere)
    ∃ z : TeichmullerSpace S P → Model 0 P, IsLocalHomeomorph z ∧
      ∀ x, ∃ A, o.Presents A x (z x) := by
  let := metric fin (Or.inl sphere)
  have pres (x : TeichmullerSpace S P) : ∃ z A, o.Presents A x z := by
    obtain ⟨A,rfl⟩ := frame_exists fin sphere x
    obtain ⟨B,z,h⟩ := normalize_frame o A
    exact ⟨z,B,h⟩
  choose z A H using pres
  have read (x : TeichmullerSpace S P) (μ : Coeff) :
      z (sphereProjection P (A x) μ) = movedLabels o (A x) μ :=
    same_labels (H _) (moved_spec (H x) μ)
  have cf : Continuous z := by
    apply continuous_iff_continuousAt.mpr
    intro x U nu
    change ∀ᶠ y in 𝓝 x, z y ∈ U
    have t : Tendsto (movedLabels o (A x)) (𝓝 0) (𝓝 (z x)) := by
      have a := (movedLabels_continuousAt (μ := 0) (H x) (by simp)).tendsto
      rwa [moved_origin (H x)] at a
    have l := small_lift fin (A x) (t.eventually (show ∀ᶠ y in 𝓝 (z x), y ∈ U from nu))
    rw [← (H x).1] at l
    filter_upwards [l] with y h
    obtain ⟨μ,rfl,hμ⟩ := h
    rw [read]; exact hμ
  have op : IsOpenMap z := by
    intro V ov
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨R,rp,sep,h0,h1⟩ := small_radius (H x)
    have cp := projection_of_small_distortion fin small_distortion (A x)
    have ct := tent_continuous fin (A x) (z x) rp cp
    have tx : tentPoint (A x) (z x) R 0 = x := by
      refine Eq.trans ?_ (H x).1.symm
      apply point_eq (A := tentFrame (A x) (z x) R 0) (B := A x)
      rw [tent_zero]
      exact ⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => (A x).a.isHomeomorph⟩
    have sub : Tendsto (fun w => w - z x) (𝓝 (z x)) (𝓝 0) := by
      have c : Continuous (fun w => w - z x) := by fun_prop
      simpa only [sub_self] using c.tendsto (z x)
    have near : Tendsto (fun w => tentPoint (A x) (z x) R (w - z x)) (𝓝 (z x)) (𝓝 x) := by
      have e := ct.tendsto.comp sub
      rwa [tx] at e
    have sm : ∀ᶠ w in 𝓝 (z x), Tent.size (w - z x) < R :=
      (Tent.cont_size.continuousAt.tendsto.comp sub).eventually
        (gt_mem_nhds (by simpa [Tent.size] using rp))
    filter_upwards [near (ov.mem_nhds hx),sm] with w hw sw
    exact ⟨_,hw,same_labels (H _) (tent_spec (H x) sep h0 h1 sw)⟩
  refine ⟨z,isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr ?_,fun x => ⟨A x,H x⟩⟩
  intro x
  obtain ⟨R,rp,sep,h0,h1⟩ := small_radius (H x)
  have ev : ∀ᶠ y in 𝓝 x, y = tentPoint (A x) (z x) R (z y - z x) := by
    have l := small_lift fin (A x) (moved_tent (H x) rp sep h0 h1)
    rw [← (H x).1] at l
    filter_upwards [l] with y h
    obtain ⟨μ,rfl,e⟩ := h
    rw [read]
    exact e
  obtain ⟨D,sub,od,hx⟩ := mem_nhds_iff.mp ev
  refine ⟨D,od.mem_nhds hx,IsOpenEmbedding.of_continuous_injective_isOpenMap
    (cf.comp continuous_subtypeVal) ?_ (op.comp od.isOpenMap_subtypeVal)⟩
  intro y w e
  apply Subtype.ext
  have a : y.val = _ := sub y.property
  have b : w.val = _ := sub w.property
  change z y.val = z w.val at e
  rw [e] at a
  exact a.trans b.symm

theorem moduli_exists (fin : P.Finite) (sphere : Nonempty (S ≃ₜ Y)) :
    letI := metric fin (Or.inl sphere)
    ∃ z : TeichmullerSpace S P → Model 0 P, IsLocalHomeomorph z ∧
      (3 ≤ P.ncard → ∃ o : LabelOrder P, ∀ x, ∃ A, o.Presents A x (z x)) := by
  let := metric fin (Or.inl sphere)
  by_cases hp : 3 ≤ P.ncard
  · obtain ⟨o⟩ := order_exists fin hp
    obtain ⟨z,l,h⟩ := moduli_of_order fin sphere o
    exact ⟨z,l,fun _ => ⟨o,h⟩⟩
  let : Subsingleton (TeichmullerSpace S P) := sphere_subsingleton fin sphere (by omega)
  have sub : Subsingleton (Model 0 P) := by
    unfold Model
    rw [show dim 0 P.ncard = 0 by simp [dim]; omega]
    infer_instance
  refine ⟨fun _ => 0,?_,fun h => False.elim (hp h)⟩
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  refine ⟨univ,univ_mem,IsOpenEmbedding.of_continuous_injective_isOpenMap
    continuous_const (fun _ _ _ => Subsingleton.elim _ _) ?_⟩
  intro U _
  rcases U.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp
  have e : (fun _ : ↥(univ : Set (TeichmullerSpace S P)) => (0:Model 0 P)) '' U = univ :=
    eq_univ_of_forall (fun _ => ⟨i,hi,sub.elim _ _⟩)
  exact e.symm ▸ isOpen_univ

end Teichmuller.Deformation
end
