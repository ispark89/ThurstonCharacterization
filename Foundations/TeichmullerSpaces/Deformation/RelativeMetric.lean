/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Deformation.RelativeMetricComposition
@[expose] public section
open Set Filter Topology Function Surface Surface.FiniteType Surface.Beltrami
open Thurston Thurston.Sphere Surface.SphereQuadratic
open scoped Manifold ContDiff Thurston.Sphere
noncomputable section
namespace Teichmuller.Deformation
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}


private theorem disk_eq (μ : Disk) : inDisk μ.val = μ := Subtype.ext (inDisk_val μ.property)

omit [CompactSpace S] in
private theorem projection_eq (A : Frame S) (μ : Disk) :
    sphereProjection P A μ.val =
      TeichmullerSpace.mk ((deform ⟨A.a,A.pos⟩ μ).property.marked P) :=
  congrArg (fun u : Disk => TeichmullerSpace.mk ((deform ⟨A.a,A.pos⟩ u).property.marked P))
    (disk_eq μ)

/-- Sharp relative ring distortion gives the local upper Lipschitz estimate. -/
theorem relative_upper (fin : P.Finite) (A : Frame S) :
    letI := metric fin (Or.inl ⟨A.a⟩)
    ∀ b : ℝ, 1 < b → ∀ᶠ q : Coeff × Coeff in 𝓝 (0,0),
    dist (sphereProjection P A q.1) (sphereProjection P A q.2) ≤ b * dist q.1 q.2 := by
  let := metric fin (Or.inl ⟨A.a⟩)
  intro b hb
  let k (q : Coeff × Coeff) := max ‖q.1‖ ‖q.2‖
  let den (q : Coeff × Coeff) := 1 - k q ^ 2 - dist q.1 q.2
  have ck : Continuous k := by unfold k; fun_prop
  have cd : Continuous den := by unfold den; fun_prop
  have near : ∀ᶠ q in 𝓝 ((0,0) : Coeff × Coeff), 1 < b * den q :=
    (continuous_const.mul cd).continuousAt.eventually
      (lt_mem_nhds (show 1 < b * den (0,0) by simpa [den,k] using hb))
  filter_upwards [near,ck.continuousAt.eventually
    (gt_mem_nhds (show k (0,0) < 1 by simp [k]))] with q lt kl
  have k1 : ‖q.1‖ ≤ k q := le_max_left _ _
  have k2 : ‖q.2‖ ≤ k q := le_max_right _ _
  let μ : Disk := ⟨q.1,mem_ball_zero_iff.mpr (k1.trans_lt kl)⟩
  let ν : Disk := ⟨q.2,mem_ball_zero_iff.mpr (k2.trans_lt kl)⟩
  have kn := (norm_nonneg q.1).trans k1
  have sp : 0 < 1 - k q ^ 2 := by nlinarith
  have hp : 0 < den q := pos_of_mul_pos_right (zero_lt_one.trans lt) (by linarith)
  let t := dist q.1 q.2 / (1 - k q ^ 2)
  have tl : t < 1 := (div_lt_one sp).mpr (sub_pos.mp hp)
  have tr : ‖ν.val - μ.val‖ / (1-k q^2) = t := by
    rw [norm_sub_rev]
    exact congrArg (· / (1-k q^2)) (dist_eq_norm q.1 q.2).symm
  have qc := relative_ring μ ν kn kl k1 k2 (tr.symm ▸ tl)
  rw [tr] at qc
  let B := deform ⟨A.a,A.pos⟩ μ
  let C := deform ⟨A.a,A.pos⟩ ν
  let g := (solution μ).val.symm.trans (solution ν).val
  have eq : B.val.trans g = C.val := by ext x; simp [B,C,g,deform]
  have iso : SurfaceIsotopicRel (B.val.trans g).toContinuousMap C.val.toContinuousMap P := by
    rw [eq]
    exact ⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => C.val.isHomeomorph⟩
  have le := (External.finite_extremal fin (Or.inl ⟨A.a⟩)
    (B.property.marked P) (C.property.marked P)).1 _ g qc iso
  change Real.exp (2 * distance _ _) ≤ (1+t)/(1-t) at le
  rw [← metric_dist fin (Or.inl ⟨A.a⟩)] at le
  change dist (sphereProjection P A μ.val) (sphereProjection P A ν.val) ≤ _
  rw [projection_eq,projection_eq]
  have l := (Real.add_one_le_exp _).trans le
  have l' : (1+t)/(1-t) ≤ 2 * (b * dist q.1 q.2) + 1 := by
    apply (div_le_iff₀ (sub_pos.mpr tl)).mpr
    dsimp only [t]
    field_simp
    unfold den at lt
    nlinarith [mul_le_mul_of_nonneg_right lt.le (dist_nonneg (x := q.1) (y := q.2))]
  exact le_of_mul_le_mul_left (le_of_add_le_add_right (l.trans l')) (by norm_num : (0:ℝ)<2)

private theorem tanh_bound (d : ℝ) (dn : 0 ≤ d) :
    (Real.exp (2*d)-1)/(Real.exp (2*d)+1) ≤ Real.exp (2*d) * d := by
  have l := Real.add_one_le_exp (-(2*d))
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at l
  have e : 1 ≤ Real.exp (2*d) := Real.one_le_exp_iff.mpr (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < Real.exp (2*d)+1)]
  nlinarith [mul_le_mul_of_nonneg_left e (show 0 ≤ Real.exp (2*d)*d by positivity)]

omit [CompactSpace S] in
private theorem compose_projection (A : Frame S) (μ ν : Disk) :
    let B := deform ⟨A.a,A.pos⟩ μ
    ∃ ρ : Disk, sphereProjection P A ρ.val =
      sphereProjection P ⟨B.val,B.property⟩ ν.val ∧
      ‖ρ.val - μ.val‖ ≤ ‖ν.val‖ * (1 + ‖μ.val‖) := by
  let g := (solution μ).val.trans (solution ν).val
  have p := ((Positive.of_marking (solution μ).property).trans
    (Positive.of_marking (solution ν).property)).marking
  have fix (x : Y) (a : (solution μ).val x = x) (b : (solution ν).val x = x) :
      g x = x := by rw [Homeomorph.trans_apply,a,b]
  have m := normalized μ
  have n := normalized ν
  have h : Normalized g := ⟨fix _ m.1 n.1,fix _ m.2.1 n.2.1,fix _ m.2.2 n.2.2⟩
  obtain ⟨ρ,e⟩ := normalized_representation g p h ((solution_ring μ).trans (solution_ring ν))
  refine ⟨ρ,?_,solution_comp_bound μ ν ρ e⟩
  rw [projection_eq,projection_eq]
  apply congrArg (fun a : SphereMarking S => TeichmullerSpace.mk (a.property.marked P))
  exact Subtype.ext (congrArg (fun v => A.a.trans v) e)

/-- Lift the first point near the origin. A normalized distortion minimizer
from that point to the second gives a nearby lift of the second point. -/
theorem relative_lift (fin : P.Finite) (A : Frame S) :
    letI := metric fin (Or.inl ⟨A.a⟩)
    ∀ b : ℝ, 1 < b → ∀ V ∈ 𝓝 (0 : Coeff),
      ∀ᶠ q : TeichmullerSpace S P × TeichmullerSpace S P in
        𝓝 (sphereProjection P A 0,sphereProjection P A 0),
      ∃ u ∈ V, ∃ v ∈ V, sphereProjection P A u = q.1 ∧ sphereProjection P A v = q.2 ∧
        dist u v ≤ b * dist q.1 q.2 := by
  let := metric fin (Or.inl ⟨A.a⟩)
  intro b hb V hv
  obtain ⟨ε,ep,ve⟩ := Metric.mem_nhds_iff.mp hv
  let o := TeichmullerSpace.mk (A.pos.marked P)
  let K (x : TeichmullerSpace S P) := Real.exp (2 * dist o x)
  let r (x : TeichmullerSpace S P) := (K x - 1)/(K x + 1)
  have cr : ContinuousAt r o := by unfold r K; fun_prop (disch := positivity)
  have r0 : r o = 0 := by simp [r,K]
  let D (q : TeichmullerSpace S P × TeichmullerSpace S P) := dist q.1 q.2
  have cD : Continuous D := by unfold D; fun_prop
  have l : ContinuousAt (fun q => Real.exp (2 * D q) * (1 + r q.1)) (o,o) :=
    (continuous_const.mul cD).rexp.continuousAt.mul
      (continuousAt_const.add (cr.comp (f := Prod.fst) (x := (o,o)) continuousAt_fst))
  have l' : ContinuousAt (fun q => b * D q + r q.1) (o,o) :=
    (continuous_const.mul cD).continuousAt.add (cr.comp (f := Prod.fst) (x := (o,o)) continuousAt_fst)
  rw [sphere_origin]
  filter_upwards [l.eventually (gt_mem_nhds (show Real.exp (2*D (o,o)) * (1+r o) < b by
    simpa [D,r0] using hb)),l'.eventually (gt_mem_nhds (show b * D (o,o) + r o < ε by
    simpa [D,r0] using ep))] with q h h'
  obtain ⟨μ,px,hμ⟩ := sharp_lift fin A q.1
  change ‖μ.val‖ ≤ r q.1 at hμ
  let B := deform ⟨A.a,A.pos⟩ μ
  obtain ⟨ν,py,hν⟩ := sharp_lift fin ⟨B.val,B.property⟩ q.2
  have orig : TeichmullerSpace.mk (B.property.marked P) = q.1 :=
    (projection_eq A μ).symm.trans px
  change ‖ν.val‖ ≤ (Real.exp (2 * dist (TeichmullerSpace.mk (B.property.marked P)) q.2) - 1) /
    (Real.exp (2 * dist (TeichmullerSpace.mk (B.property.marked P)) q.2) + 1) at hν
  rw [orig] at hν
  obtain ⟨ρ,pz,hρ⟩ := compose_projection (P := P) A μ ν
  have dn : 0 ≤ D q := dist_nonneg
  have le : ‖ρ.val - μ.val‖ ≤ b * D q := calc
    _ ≤ ‖ν.val‖ * (1 + ‖μ.val‖) := hρ
    _ ≤ (Real.exp (2 * D q) * D q) * (1 + r q.1) :=
      mul_le_mul (hν.trans (tanh_bound _ dn)) (add_le_add_right hμ 1) (by positivity) (by positivity)
    _ ≤ _ := by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right h.le dn
  have hn : 0 ≤ b * D q := mul_nonneg (by linarith) dn
  refine ⟨μ.val,ve (mem_ball_zero_iff.mpr (hμ.trans_lt ((le_add_of_nonneg_left hn).trans_lt h'))),
    ρ.val,ve (mem_ball_zero_iff.mpr ?_),px,pz.trans py,?_⟩
  · exact (norm_le_norm_sub_add ρ.val μ.val).trans_lt ((add_le_add le hμ).trans_lt h')
  · rw [dist_comm,dist_eq_norm]; exact le

end Teichmuller.Deformation
end
