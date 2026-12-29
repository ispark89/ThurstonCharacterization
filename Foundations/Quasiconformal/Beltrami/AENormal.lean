/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.PlaneSolution
public import Foundations.SurfaceTopology.Covering.Peripheral
public import Foundations.TeichmullerSpaces.MotionContinuity
public import Foundations.HyperbolicSurfaces.CoveringLines
@[expose] public section
open Surface Thurston Thurston.Sphere Set Function Filter Topology Metric
open scoped Thurston.Sphere Manifold ContDiff
noncomputable section
namespace Surface.Motion
open Collar Collar.Polar Collar.Holonomy
variable {E T X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ) ω T]
  [TopologicalSpace X] {z : E} {x : X}

private theorem disk_bound {r : ℝ} (hr : 0 < r) {p : ℂ → T}
    (cover : IsCoveringMap (disk.domRestrict p))
    (hp : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p disk)
    {q : E → T} (hq : MDifferentiableOn 𝓘(ℂ,E) 𝓘(ℂ) q (ball z r))
    {c : ℂ} (hc : c ∈ disk) (start : p c = q z)
    {t : E} (ht : t ∈ ball z r) :
    ∃ b ∈ disk, p b = q t ∧ dist b c ≤ (1 + ‖c‖) / r * dist t z := by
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
  have init' : v z = c := (eq z hz).trans (congrArg Subtype.val init)
  have bound : MapsTo v B (closedBall (v z) (1+‖c‖)) := by
    intro w hw
    have d : dist (v w) 0 < 1 := into hw
    rw [mem_closedBall,init']
    exact (dist_triangle _ (0:ℂ) _).trans (add_le_add d.le (dist_zero_left c).le)
  refine ⟨v t,into ht,lifts t ht,?_⟩
  simpa only [init'] using Complex.dist_le_div_mul_dist_of_mapsTo_ball dv bound ht

theorem compact_slices (C : Cover T) (a : T) {k : ℝ} (_kn : 0 ≤ k) (kl : k < 1) :
    ∃ V ∈ 𝓝 a, ∃ K : Set T, IsCompact K ∧
      ∀ q : E → T, MDifferentiableOn 𝓘(ℂ,E) 𝓘(ℂ) q (ball 0 1) →
        q 0 ∈ V → ∀ t, ‖t‖ ≤ k → q t ∈ K := by
  obtain ⟨b,hb,eb⟩ := C.onto a
  let p := C.proj ∘ uncay b
  obtain ⟨cov,hp⟩ := LiftLines.centered C hb
  have zero : p 0 = a := by simpa [p,uncay] using eb
  let δ := (1-k)/4
  let r := (1+k)/2
  have pos : 0 < δ := by unfold δ; linarith
  let D := {c : disk | dist c.val 0 < δ}
  have good : D ∈ 𝓝 (⟨0,origin⟩ : disk) :=
    (continuous_subtypeVal.continuousAt) (ball_mem_nhds _ pos)
  have near : (disk.domRestrict p) '' D ∈ 𝓝 a := by
    rw [← zero]
    exact cov.isOpenMap.image_mem_nhds good
  have sub : closedBall (0:ℂ) r ⊆ disk :=
    closedBall_subset_ball (by unfold r; linarith)
  refine ⟨_,near,_,(isCompact_closedBall (0:ℂ) r).image_of_continuousOn
    (hp.continuousOn.mono sub),?_⟩
  rintro q hq ⟨c,hc,ec⟩ t ht
  obtain ⟨w,_,ew,lt⟩ := disk_bound one_pos cov hp hq c.property ec
    (mem_ball_zero_iff.mpr (ht.trans_lt kl))
  refine ⟨w,mem_closedBall.mpr ?_,ew⟩
  change dist c.val 0 < δ at hc
  rw [dist_zero_right] at hc
  rw [div_one,dist_zero_right] at lt
  have m := lt.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  apply (dist_triangle _ c.val _).trans
  rw [dist_zero_right]
  unfold δ at hc
  unfold r
  nlinarith [mul_le_of_le_one_right (norm_nonneg c.val) kl.le]
attribute [local instance] UniformizedSurface.topology UniformizedSurface.hausdorff
  UniformizedSurface.charted UniformizedSurface.analytic

theorem omitted_compact {P : Set Y} (fin : P.Finite) (hp : 3 ≤ P.ncard)
    {y : Y} (hy : y ∉ P) {k : ℝ} (kn : 0 ≤ k) (kl : k < 1) :
    ∃ V ∈ 𝓝 y, ∃ K : Set Y, IsCompact K ∧ K ⊆ Pᶜ ∧
      ∀ q : E → Y, MDifferentiableOn 𝓘(ℂ,E) 𝓘(ℂ) q (ball 0 1) →
        MapsTo q (ball 0 1) Pᶜ → q 0 ∈ V → ∀ t, ‖t‖ ≤ k → q t ∈ K := by
  obtain ⟨A,ca,⟨D⟩⟩ := External.hyperbolic_uniformization fin
    (Or.inl ⟨⟨Homeomorph.refl Y⟩,hp⟩) (positiveId.marked P)
  let j (x : A.X) : Y := (A.mark x).val
  have emb : IsOpenEmbedding j :=
    fin.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp A.mark.isOpenEmbedding
  have hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j := ca
  let : Nonempty A.X := ⟨A.mark.symm ⟨_,hy⟩⟩
  let u := invFun j
  have eq (y) (hy : y ∈ Pᶜ) : j (u y) = y :=
    invFun_eq ⟨A.mark.symm ⟨y,hy⟩,congrArg Subtype.val (A.mark.apply_symm_apply _)⟩
  have hk : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u Pᶜ :=
    holomorphic_lift_on emb hA fin.isClosed.isOpen_compl mdifferentiableOn_id eq
  obtain ⟨V,v,K,c,h⟩ := compact_slices (E := E) D (u y) kn kl
  refine ⟨_,(hk.continuousOn.continuousAt (fin.isClosed.isOpen_compl.mem_nhds hy)) v,
    _,c.image emb.continuous,image_subset_iff.mpr (fun x _ => (A.mark x).property),?_⟩
  intro q dq ran hv t ht
  exact ⟨_,h (u ∘ q) (hk.comp dq ran) hv t ht,eq _ (ran (mem_ball_zero_iff.mpr (ht.trans_lt kl)))⟩

private theorem flip_line {t : E} {r : ℝ} (hr : 0 < r) (rl : r < 1) (ht : ‖t‖ ≤ r) :
    ∃ u : ℂ → E, DifferentiableOn ℂ u (ball 0 1) ∧ MapsTo u (ball 0 1) (ball 0 1) ∧
      u 0 = t ∧ u r = 0 := by
  let a (z : ℂ) := ((r:ℂ)-z)/(1-r*z)
  have key {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : ‖(r:ℂ)-z‖ < ‖1-(r:ℂ)*z‖ := by
    have n := mem_ball_zero_iff.mp hz
    have u : 0 < (1-r^2)*(1-‖z‖^2) := by
      apply mul_pos <;> nlinarith [norm_nonneg z]
    have e : ‖1-(r:ℂ)*z‖^2 - ‖(r:ℂ)-z‖^2 = (1-r^2)*(1-‖z‖^2) := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,
        Complex.one_im]
      ring
    nlinarith [norm_nonneg ((r:ℂ)-z),norm_nonneg (1-(r:ℂ)*z)]
  have pos {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :=
    lt_of_le_of_lt (norm_nonneg _) (key hz)
  refine ⟨fun z => a z • ((r:ℂ)⁻¹ • t),?_,?_,?_,?_⟩
  · exact (DifferentiableOn.div (by fun_prop) (by fun_prop)
      (fun _ hz => norm_pos_iff.mp (pos hz))).smul (differentiableOn_const _)
  · intro z hz
    have b : ‖(r:ℂ)⁻¹ • t‖ ≤ 1 := by
      rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      exact (inv_mul_le_iff₀ hr).mpr (by simpa)
    rw [mem_ball_zero_iff,norm_smul]
    apply lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) b)
    unfold a
    rw [norm_div,div_lt_one (pos hz)]
    exact key hz
  · simpa [a] using smul_inv_smul₀ (show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne') t
  · simp [a]

/-- Slices starting near an omitted point stay near that same point,
uniformly on any prescribed strictly smaller parameter ball. -/
theorem omitted_cusp {P : Set Y} (fin : P.Finite) (hp : 3 ≤ P.ncard)
    {x : Y} (hx : x ∈ P) {k : ℝ} (kn : 0 ≤ k) (kl : k < 1) {W : Set Y} (hw : W ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∀ q : E → Y, MDifferentiableOn 𝓘(ℂ,E) 𝓘(ℂ) q (ball 0 1) →
      MapsTo q (ball 0 1) Pᶜ → q 0 = y → ∀ t, ‖t‖ ≤ k → q t ∈ W := by
  have h : (P \ {x})ᶜ ∈ 𝓝 x := (fin.sdiff.isClosed.isOpen_compl.mem_nhds (by simp))
  obtain ⟨U,op,has,sub⟩ := (isCompact_singleton (x := x)).exists_isOpen_closure_subset (by rw [nhdsSet_singleton]; exact inter_mem hw h)
  have hu := singleton_subset_iff.mp has
  have outside (z : Y) (hz : z ∈ frontier U) : z ∉ P := by
    intro e
    have v : z ≠ x := by rintro rfl; exact hz.2 (op.interior_eq.symm ▸ hu)
    exact (sub hz.1).2 ⟨e,v⟩
  let r := (1+k)/2
  have kr : k ≤ r := by unfold r; linarith
  have pos : 0 < r := by unfold r; linarith
  have small : r < 1 := by unfold r; linarith
  choose V nv K ck out ctrl using fun z hz =>
    omitted_compact (E := ℂ) fin hp (outside z hz) pos.le small
  obtain ⟨s,cover⟩ := (isClosed_frontier (s := U)).isCompact.elim_nhds_subcover' V nv
  have near : ∀ᶠ y in 𝓝 x, ∀ z ∈ s, y ∉ K z.val z.property := by
    exact (eventually_all_finset s).mpr fun z _ =>
      (ck z.val z.property).isClosed.isOpen_compl.eventually_mem
        (fun e => out _ z.property e hx)
  filter_upwards [near,op.eventually_mem hu] with y hy yu q dq ran e t ht
  have sub' : closedBall (0:E) k ⊆ ball 0 1 := closedBall_subset_ball kl
  have avoid (w : E) (hw : w ∈ closedBall (0:E) k) : q w ∉ frontier U := by
    intro b
    obtain ⟨z,hz,mem⟩ := mem_iUnion₂.mp (cover b)
    obtain ⟨u,du,into,h0,hr⟩ :=
      flip_line pos small ((mem_closedBall_zero_iff.mp hw).trans kr)
    have inside := ctrl z.val z.property (q ∘ u)
      (dq.comp (mdifferentiableOn_iff_differentiableOn.mpr du) into)
      (ran.comp into) (by simpa only [comp_apply,h0]) r (by simp [abs_of_pos pos])
    exact hy z hz (by simpa [hr,e] using inside)
  have c := (convex_closedBall (0:E) k).isPreconnected.image q
    (dq.continuousOn.mono sub')
  have union : q '' closedBall (0:E) k ⊆ U ∪ (closure U)ᶜ := by
    rintro _ ⟨w,b,rfl⟩
    exact or_iff_not_imp_left.mpr fun h h' => avoid w b ⟨h',fun j => h (interior_subset j)⟩
  apply (fun hh => (sub hh).1)
  by_contra ne
  obtain ⟨z,_,u,n⟩ := c _ _ op isClosed_closure.isOpen_compl union
    ⟨y,⟨0,mem_closedBall_self kn,e⟩,yu⟩ ⟨q t,⟨t,mem_closedBall_zero_iff.mpr ht,rfl⟩,ne⟩
  exact n (subset_closure u)

end Surface.Motion

end
