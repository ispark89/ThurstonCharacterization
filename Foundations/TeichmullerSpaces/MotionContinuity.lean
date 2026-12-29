/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.CyclicMaximum
public import Foundations.HyperbolicSurfaces.CoveringLines
@[expose] public section
/-! # Joint continuity for holomorphic families omitting three values

Lift each parameter slice to the disk on one common parameter ball.
Schwarz's lemma bounds the displacement independently of the slice.
Openness of the disk projection then gives joint continuity at the
center as soon as the central slice is continuous.
-/
open Surface Thurston Thurston.Sphere Set Function Filter Topology Metric
open scoped Thurston.Sphere Manifold ContDiff
noncomputable section
namespace Surface.Motion
open Collar Collar.Polar Collar.Holonomy
variable {E T X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ) ω T]
  [TopologicalSpace X] {z : E} {x : X}

/-- A holomorphic map to a hyperbolic surface lifts on each parameter
ball with a specified initial point. The image has diameter at most two
in the disk, giving a uniform Schwarz estimate. -/
theorem lift_bound {r : ℝ} (hr : 0 < r) {p : ℂ → T}
    (cover : IsCoveringMap (disk.domRestrict p))
    (hp : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p disk)
    {q : E → T} (hq : MDifferentiableOn 𝓘(ℂ,E) 𝓘(ℂ) q (ball z r))
    {c : ℂ} (hc : c ∈ disk) (start : p c = q z)
    {t : E} (ht : t ∈ ball z r) :
    ∃ b ∈ disk, p b = q t ∧ dist b c ≤ 2 / r * dist t z := by
  classical
  let B := ball z r
  have hz : z ∈ B := mem_ball_self hr
  have op : IsOpen B := isOpen_ball
  let := (convex_ball z r).contractibleSpace ⟨z,hz⟩
  let := op.locallyPathConnectedSpace
  let u : ContinuousMap B T := ⟨_, hq.continuousOn.domRestrict⟩
  obtain ⟨F, ⟨init, lift⟩, _⟩ :=
    cover.existsUnique_continuousMap_lifts u ⟨z,hz⟩ ⟨c,hc⟩ start
  have check (w : B) : p (F w) = q w := congrFun lift w
  let v := fun w : E => if hw : w ∈ B then (F ⟨w,hw⟩).val else 0
  have eq (w : E) (hw : w ∈ B) : v w = (F ⟨w,hw⟩).val := dite_eq_left hw
  have into : MapsTo v B disk := fun w hw => (eq w hw).symm ▸ (F ⟨w,hw⟩).property
  have lifts (w) (hw : w ∈ B) : p (v w) = q w := (congrArg _ (eq w hw)).trans (check _)
  have cv : ContinuousOn v B := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtypeVal.comp F.continuous).congr (fun w => (eq w w.property).symm)
  have dv : DifferentiableOn ℂ v B := by
    apply mdifferentiableOn_iff_differentiableOn.mp
    intro w hw
    have nh := op.mem_nhds hw
    obtain ⟨b, db, inv⟩ := disk_inverse cover hp _ (into hw)
    rw [lifts w hw] at db
    apply MDifferentiableAt.mdifferentiableWithinAt
    apply (db.comp w (hq.mdifferentiableAt nh)).congr_of_eventuallyEq
    filter_upwards [nh, (cv.continuousAt nh).eventually inv] with u hu ih
    rw [Function.comp_apply, ← lifts _ hu, ih]
  have bound : MapsTo v B (closedBall (v z) 2) := by
    intro w hw
    have d : dist (v w) 0 < 1 := into hw
    have e : dist (v z) 0 < 1 := into hz
    exact mem_closedBall.mpr (by linarith [dist_triangle (v w) 0 (v z),dist_comm (v z) 0])
  have init' : v z = c := (eq z hz).trans (congrArg Subtype.val init)
  exact ⟨v t,into ht,lifts t ht,by rw [← init'];exact Complex.dist_le_div_mul_dist_of_mapsTo_ball dv bound ht⟩

theorem joint (C : Cover T) {f : E → X → T} (base : ContinuousAt (f z) x)
    (hol : ∀ᶠ p in 𝓝 (z,x), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) (fun w => f w p.2) p.1) :
    ContinuousAt (fun p : E × X => f p.1 p.2) (z,x) := by
  obtain ⟨a,ha,ea⟩ := C.onto (f z x)
  let p := C.proj ∘ uncay a
  obtain ⟨cov,hp⟩ := LiftLines.centered C ha
  have zero : p 0 = f z x := by simpa [p,uncay] using ea
  obtain ⟨A,hA,V,hV,h⟩ := mem_nhds_prod_iff.mp hol
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hA
  have slices (y : X) (hy : y ∈ V) : MDifferentiableOn 𝓘(ℂ,E) 𝓘(ℂ) (fun w => f w y) (ball z r) :=
    fun t ht => (show MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) (fun w => f w y) t from
      h (a := (t,y)) ⟨sub ht,hy⟩).mdifferentiableWithinAt
  intro U hU
  change U ∈ 𝓝 (f z x) at hU
  rw [← zero] at hU
  have openDisk : IsOpen disk := isOpen_ball
  have u : p ⁻¹' U ∈ 𝓝 (0:ℂ) := (hp.continuousOn.continuousAt (openDisk.mem_nhds origin)) hU
  obtain ⟨ε,pos,s⟩ := Metric.mem_nhds_iff.mp u
  let D := {c : disk | dist c.val 0 < ε / 2}
  have good : D ∈ 𝓝 (⟨0,origin⟩ : disk) :=
    (continuous_subtypeVal.continuousAt) (ball_mem_nhds _ (half_pos pos))
  have near : (disk.domRestrict p) '' D ∈ 𝓝 (f z x) := by
    rw [← zero]
    exact cov.isOpenMap.image_mem_nhds good
  have far : ∀ᶠ t in 𝓝 z, 2 / r * dist t z < ε / 2 := by
    have c : Continuous (fun t => 2 / r * dist t z) := by fun_prop
    exact c.continuousAt.eventually (gt_mem_nhds (by simp; positivity : 2 / r * dist z z < ε / 2))
  have t : ∀ᶠ t in 𝓝 z, t ∈ ball z r ∧ 2 / r * dist t z < ε / 2 :=
    inter_mem (ball_mem_nhds _ hr) far
  have y : ∀ᶠ y in 𝓝 x, y ∈ V ∧ f z y ∈ (disk.domRestrict p) '' D :=
    inter_mem hV (base near)
  apply mem_of_superset (t.prodMk_nhds y)
  rintro ⟨w,y⟩ ⟨⟨hw,lt⟩,hy,c,hc,ec⟩
  obtain ⟨b,_,eb,d⟩ := lift_bound hr cov hp (slices y hy) c.property ec hw
  have close : dist c.val 0 < ε / 2 := hc
  have small : b ∈ ball (0:ℂ) ε := mem_ball.mpr (by
    change 2 / r * dist w z < ε / 2 at lt
    linarith [dist_triangle b c.val 0])
  change f w y ∈ U
  rw [← eb]
  exact s small

attribute [local instance] UniformizedSurface.topology UniformizedSurface.hausdorff
  UniformizedSurface.charted UniformizedSurface.analytic

/-- Three omitted values suffice for joint continuity near a given
point, without any global compactness assumption on the label space. -/
theorem normal_continuous {f : E → X → Y} {P : Set Y} (fin : P.Finite)
    (hp : 3 ≤ P.ncard) (base : ContinuousAt (f z) x)
    (hol : ∀ᶠ t in 𝓝 z, ∀ y, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) (fun w => f w y) t)
    (avoid : ∀ᶠ p in 𝓝 (z,x), f p.1 p.2 ∉ P) :
    ContinuousAt (fun p : E × X => f p.1 p.2) (z,x) := by
  obtain ⟨A,ca,⟨D⟩⟩ := External.hyperbolic_uniformization fin
    (Or.inl ⟨⟨Homeomorph.refl Y⟩,hp⟩) (positiveId.marked P)
  let j (x : A.X) : Y := (A.mark x).val
  have emb : IsOpenEmbedding j :=
    fin.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp A.mark.isOpenEmbedding
  have hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j := ca
  let : Nonempty A.X := ⟨A.mark.symm ⟨_,avoid.self_of_nhds⟩⟩
  let k := invFun j
  have eq (y) (hy : y ∈ Pᶜ) : j (k y) = y :=
    invFun_eq ⟨A.mark.symm ⟨y,hy⟩,congrArg Subtype.val (A.mark.apply_symm_apply _)⟩
  have hk : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) k Pᶜ :=
    holomorphic_lift_on emb hA fin.isClosed.isOpen_compl mdifferentiableOn_id eq
  have d (y) (hy : y ∈ Pᶜ) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) k y :=
    hk.mdifferentiableAt (fin.isClosed.isOpen_compl.mem_nhds hy)
  have key : ContinuousAt (fun p : E × X => k (f p.1 p.2)) (z,x) := by
    apply joint D (f := fun w y => k (f w y)) ((d _ avoid.self_of_nhds).continuousAt.comp base)
    filter_upwards [avoid,continuous_fst.continuousAt.eventually hol] with p hp dh
    exact (d _ hp).comp p.1 (dh p.2)
  apply (emb.continuous.continuousAt.comp key).congr
  filter_upwards [avoid] with p hp
  exact eq _ hp

end Surface.Motion
end
