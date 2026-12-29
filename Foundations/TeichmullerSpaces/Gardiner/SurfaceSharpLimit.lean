/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.SharpLimit
public import Foundations.Quasiconformal.Tensor.LocalAdmissible
public import Foundations.Quasiconformal.Weyl.SurfaceSobolev
public import Foundations.TeichmullerSpaces.Gardiner.SharpTensor

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
noncomputable section
namespace Quasiconformal.Tensor
open Surface.Weyl
variable {S X Z : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

omit [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℂ) ω X] [SecondCountableTopology Z] [IsManifold 𝓘(ℂ) ω Z] in
/-- On compact subsets mapped inside a target chart, compact-open
convergence gives uniform convergence in the chart, without requiring
a global metric on either surface. -/
theorem chart_uniform_of_compactOpen {F : ℕ → X ≃ₜ Z} {g : X ≃ₜ Z}
    (lim : Tendsto (fun n => (F n).toContinuousMap) atTop (𝓝 g.toContinuousMap))
    {p : ℂ → X} {s : Set ℂ} (cp : IsCompact s) (c : ContinuousOn p s) (y : Z)
    (m : MapsTo (g ∘ p) s (chartAt ℂ y).source) :
    TendstoUniformlyOn (fun n => chartAt ℂ y ∘ F n ∘ p) (chartAt ℂ y ∘ g ∘ p) atTop s := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  let : CompactSpace s := isCompact_iff_compactSpace.mp cp
  let d := chartAt ℂ y
  let v : C(X,Z) × s → Z := fun t => t.1 (p t.2)
  have cv : Continuous v := continuous_fst.eval (c.domRestrict.comp continuous_snd)
  let w : C(X,Z) × s → ℂ := fun t => d (v t)
  let l : s → ℂ := fun z => d (g (p z))
  have cl : Continuous l := (d.continuousOn.comp (g.continuous.comp_continuousOn c) m).domRestrict
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  have ev : ∀ᶠ t in 𝓝 g.toContinuousMap, ∀ z : s, dist (w (t,z)) (l z) < ε := by
    have h := (isCompact_univ : IsCompact (univ : Set s)).eventually_forall_of_forall_eventually
      (x₀ := g.toContinuousMap) (P := fun t z => dist (w (t,z)) (l z) < ε) (by
        intro z _
        have mv : v (g.toContinuousMap,z) ∈ d.source := m z.property
        have cw : ContinuousAt w (g.toContinuousMap,z) :=
          (d.continuousOn.continuousAt (d.open_source.mem_nhds mv)).comp cv.continuousAt
        have hdist := cw.dist (cl.comp continuous_snd).continuousAt
        exact hdist.eventually (gt_mem_nhds (show dist (w (g.toContinuousMap,z)) (l z) < ε by
          change dist (l z) (l z) < ε
          simpa using ep)))
    exact h.mono fun t ht z => ht z trivial
  exact (lim.eventually ev).mono fun n hn z hz => by
    simpa [w,v,l,d,dist_comm] using hn ⟨z,hz⟩

/-- Eventual hypotheses are sufficient for the sharp local planar limit. -/
theorem sharp_bound_of_eventual_patch {D : Set ℂ} {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (op : IsOpen D) (cg : ContinuousOn g D) (ig : InjOn g D)
    (og : ∀ {U : Set ℂ}, IsOpen U → U ⊆ D → IsOpen (g '' U))
    (lim : ∀ s : Set ℂ, IsCompact s → s ⊆ D → TendstoUniformlyOn F g atTop s)
    {K : ℝ} (one : 1 ≤ K)
    (q : ∀ᶠ n in atTop, Quasiconformal.Rings.RingOn K D (F n) ∧ ContinuousOn (F n) D ∧ InjOn (F n) D ∧
      (∀ᵐ z : ℂ, z ∈ D → 0 ≤ jac (fderiv ℝ (F n) z)))
    (pos : ∀ᵐ z : ℂ, z ∈ D → 0 ≤ jac (fderiv ℝ g z)) :
    Admissible D g ∧ ∀ᵐ z : ℂ, z ∈ D → bound ((K-1)/(K+1)) g z := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp q
  have l (s : Set ℂ) (cp : IsCompact s) (sub : s ⊆ D) :
      TendstoUniformlyOn (fun n => F (n+N)) g atTop s := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε ep
    exact (tendsto_add_atTop_nat N).eventually (Metric.tendstoUniformlyOn_iff.mp (lim s cp sub) ε ep)
  obtain ⟨a,h⟩ := sharp_bound_of_ring_limit op cg ig og l one
    (fun n => hN (n+N) (Nat.le_add_left _ _)) pos
  exact ⟨a,by filter_upwards [a.2.1,h] with z dz hz zd; exact ⟨dz zd,hz zd⟩⟩

omit [SecondCountableTopology X] [SecondCountableTopology Z] in
/-- The sharp preferred-chart estimates of a positively marked
homeomorphic limit. Arbitrary genus and any marked set are allowed.
Orientation of the limit is a separate topological input. -/
theorem preferred_sharp_limit (b : S ≃ₜ X) (bp : IsOrientationPreservingMarking b)
    {F : ℕ → X ≃ₜ Z} {g : X ≃ₜ Z} {K : ℝ} (one : 1 ≤ K)
    (q : ∀ n, RingQC K (F n)) (pos : ∀ n, IsOrientationPreservingMarking (b.trans (F n)))
    (lim : Tendsto (fun n => (F n).toContinuousMap) atTop (𝓝 g.toContinuousMap))
    (gp : IsOrientationPreservingMarking (b.trans g)) :
    ∀ (x : X) (y : Z),
      let a := chartAt ℂ x
      let d := chartAt ℂ y
      let V := a.target ∩ (g ∘ a.symm) ⁻¹' d.source
      Admissible V (d ∘ g ∘ a.symm) ∧
        ∀ᵐ z : ℂ, z ∈ V → bound ((K-1)/(K+1)) (d ∘ g ∘ a.symm) z := by
  intro x y
  let a := chartAt ℂ x
  let d := chartAt ℂ y
  let V := a.target ∩ (g ∘ a.symm) ⁻¹' d.source
  have op : IsOpen V := (g.continuous.comp_continuousOn a.symm.continuousOn).isOpen_inter_preimage
    a.open_target d.open_source
  have cg : ContinuousOn (d ∘ g ∘ a.symm) V :=
    d.continuousOn.comp (g.continuous.comp_continuousOn (a.symm.continuousOn.mono inter_subset_left))
      (fun _ h => h.2)
  have ig : InjOn (d ∘ g ∘ a.symm) V :=
    d.injOn.comp (g.injective.comp_injOn (a.symm.injOn.mono inter_subset_left)) (fun _ h => h.2)
  have og {U : Set ℂ} (ou : IsOpen U) (sub : U ⊆ V) : IsOpen ((d ∘ g ∘ a.symm) '' U) := by
    rw [image_comp,image_comp]
    exact d.isOpen_image_of_subset_source
      (g.isOpenMap _ (a.symm.isOpen_image_of_subset_source ou (sub.trans inter_subset_left)))
      (by rintro _ ⟨w,⟨z,hz,rfl⟩,rfl⟩; exact (sub hz).2)
  have loc : ∀ z ∈ V, ∃ U, IsOpen U ∧ z ∈ U ∧ U ⊆ V ∧
      Admissible U (d ∘ g ∘ a.symm) ∧
      ∀ᵐ w : ℂ, w ∈ U → bound ((K-1)/(K+1)) (d ∘ g ∘ a.symm) w := by
    intro z hz
    obtain ⟨r,rp,inc⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hz)
    let U := ball z r
    have sub : U ⊆ V := ball_subset_closedBall.trans inc
    have ct : IsCompact (closedBall z r) := isCompact_closedBall _ _
    have si := inc.trans (show V ⊆ a.target from inter_subset_left)
    have ev := ContinuousMap.tendsto_nhds_compactOpen.mp lim (a.symm '' closedBall z r)
      (ct.image_of_continuousOn (a.symm.continuousOn.mono si)) d.source d.open_source
      (by rintro _ ⟨v,hv,rfl⟩; exact (inc hv).2)
    refine ⟨U,isOpen_ball,mem_ball_self rp,sub,?_⟩
    apply sharp_bound_of_eventual_patch isOpen_ball (cg.mono sub) (ig.mono sub)
      (fun ou s => og ou (s.trans sub)) (fun s cp sU =>
        chart_uniform_of_compactOpen lim cp (a.symm.continuousOn.mono
          (sU.trans (sub.trans inter_subset_left))) y (fun _ h => (sub (sU h)).2)) one
    · filter_upwards [ev] with n hn
      have mp : MapsTo (F n ∘ a.symm) U d.source :=
        fun w hw => hn (mem_image_of_mem _ (ball_subset_closedBall hw))
      obtain ⟨rr,c,i⟩ := (q n).patch
        ((localParam x).hol.mono (sub.trans inter_subset_left))
        (a.symm.injOn.mono (sub.trans inter_subset_left)) y mp
      refine ⟨rr,c,i,Eventually.of_forall fun w hw => ?_⟩
      exact (orientation_jac ((isOpen_ball.eventually_mem hw).mono fun _ h => c.continuousAt
        (isOpen_ball.mem_nhds h))).2
        (preferred_orientation b bp (F n) (pos n) x y w (sub hw).1 (mp hw))
    · exact Eventually.of_forall fun w hw =>
        (orientation_jac ((op.eventually_mem (sub hw)).mono fun _ h => cg.continuousAt
          (op.mem_nhds h))).2 (preferred_orientation b bp g gp x y w (sub hw).1 (sub hw).2)
  obtain ⟨ad,ratio⟩ := admissible_of_local_bound op loc
  exact ⟨ad,by filter_upwards [ad.2.1,ratio] with z dz b hz; exact ⟨dz hz,b hz⟩⟩

/-- Once qualitative quasiconformality and the topological orientation
are available, the original geometric constant is recovered exactly. -/
theorem ring_sharp_limit_of_qualitative (b : S ≃ₜ X) (bp : IsOrientationPreservingMarking b)
    {F : ℕ → X ≃ₜ Z} {g : X ≃ₜ Z} {K : ℝ} (one : 1 ≤ K)
    (q : ∀ n, RingQC K (F n)) (pos : ∀ n, IsOrientationPreservingMarking (b.trans (F n)))
    (lim : Tendsto (fun n => (F n).toContinuousMap) atTop (𝓝 g.toContinuousMap))
    (gp : IsOrientationPreservingMarking (b.trans g)) (qual : ∃ J, RingQC J g) :
    RingQC K g := by
  let k := (K-1)/(K+1)
  have kp : 0 < K+1 := by linarith
  have kn : 0 ≤ k := div_nonneg (sub_nonneg.mpr one) kp.le
  have kl : k < 1 := (div_lt_iff₀ kp).mpr (by linarith)
  obtain ⟨J,hJ⟩ := qual
  obtain ⟨μ,bd,sol⟩ := fixed_tensor_of_preferred_bounds g hJ kn kl (by
    intro x y
    exact ((preferred_sharp_limit b bp one q pos lim gp x y).2).mono
      fun z h hx hy => h ⟨hx,hy⟩)
  have e : (1+k)/(1-k) = K := by
    dsimp [k]
    field_simp
    ring
  rw [← e]
  exact sol.ring_of_norm_le bd kl

omit [SecondCountableTopology X] [SecondCountableTopology Z] in
/-- Any holomorphic injective parameter is open, using the already
available open-image lemma for one ring homeomorphism. -/
theorem param_open_of_ring {p : ℂ → X} {D : Set ℂ}
    (dp : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p D) (ip : InjOn p D)
    {u : X ≃ₜ Z} {K : ℝ} (q : RingQC K u)
    {U : Set ℂ} (ou : IsOpen U) (sub : U ⊆ D) : IsOpen (p '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  let d := chartAt ℂ (u (p z))
  let W := U ∩ (u ∘ p) ⁻¹' d.source
  have ow : IsOpen W := (u.continuous.comp_continuousOn (dp.continuousOn.mono sub)).isOpen_inter_preimage ou d.open_source
  have zw : z ∈ W := ⟨hz,mem_chart_source _ _⟩
  have wo : W ⊆ U := inter_subset_left
  obtain ⟨r,c,i⟩ := q.patch (dp.mono (wo.trans sub)) (ip.mono (wo.trans sub))
    (u (p z)) (fun _ h => h.2)
  have im := r.open_image ow ow Subset.rfl
  have image_sub : (d ∘ u ∘ p) '' W ⊆ d.target := by
    rintro _ ⟨w,hw,rfl⟩
    exact d.map_source hw.2
  have oi := d.symm.isOpen_image_of_subset_source im image_sub
  have e : d.symm '' ((d ∘ u ∘ p) '' W) = (u ∘ p) '' W := by
    rw [image_image]
    exact image_congr (fun w hw => d.left_inv hw.2)
  rw [e,image_comp] at oi
  have oj := u.symm.isOpenMap _ oi
  have ee : u.symm '' (u '' (p '' W)) = p '' W := by
    ext w
    constructor
    · rintro ⟨v,⟨x,hx,rfl⟩,rfl⟩; simpa using hx
    · intro hw; exact ⟨u w,mem_image_of_mem _ hw,u.symm_apply_apply w⟩
  rw [ee] at oj
  exact mem_of_superset (oj.mem_nhds ⟨z,zw,rfl⟩) (image_mono wo)

omit [SecondCountableTopology X] [SecondCountableTopology Z] in
/-- Qualitative quasiconformality of the limit is obtained from the
already formalized weak-Sobolev characterization, not assumed.
The orientation of the limit remains a separate topological input. -/
theorem surface_sobolev_sharp_limit (b : S ≃ₜ X) (bp : IsOrientationPreservingMarking b)
    {F : ℕ → X ≃ₜ Z} {g : X ≃ₜ Z} {K : ℝ} (one : 1 ≤ K)
    (q : ∀ n, RingQC K (F n)) (pos : ∀ n, IsOrientationPreservingMarking (b.trans (F n)))
    (lim : Tendsto (fun n => (F n).toContinuousMap) atTop (𝓝 g.toContinuousMap))
    (gp : IsOrientationPreservingMarking (b.trans g)) : SurfaceSobolevQC g := by
  let k := (K-1)/(K+1)
  have kp : 0 < K+1 := by linarith
  have kn : 0 ≤ k := div_nonneg (sub_nonneg.mpr one) kp.le
  have kl : k < 1 := (div_lt_iff₀ kp).mpr (by linarith)
  refine ⟨k,kn,kl,?_⟩
  intro D op conn p dp ip
  let P : Param X := ⟨D,op,p,dp,fun w => Set.Subsingleton.finite (by
    rintro z ⟨hz,hz'⟩ v ⟨hv,hv'⟩
    exact ip hz hv (hz'.trans hv'.symm))⟩
  have bd := param_bounds g (k := k) (by
    intro x y
    exact ((preferred_sharp_limit b bp one q pos lim gp x y).2).mono
      fun z h hx hy => h ⟨hx,hy⟩) P
  refine ⟨false,?_⟩
  intro y
  let d := chartAt ℂ y
  let V := D ∩ (g ∘ p) ⁻¹' d.source
  have oV : IsOpen V := (g.continuous.comp_continuousOn dp.continuousOn).isOpen_inter_preimage op d.open_source
  have cg : ContinuousOn (d ∘ g ∘ p) V :=
    d.continuousOn.comp (g.continuous.comp_continuousOn (dp.continuousOn.mono inter_subset_left)) (fun _ h => h.2)
  have ig : InjOn (d ∘ g ∘ p) V :=
    d.injOn.comp (g.injective.comp_injOn (ip.mono inter_subset_left)) (fun _ h => h.2)
  have og {U : Set ℂ} (ou : IsOpen U) (sub : U ⊆ V) : IsOpen ((d ∘ g ∘ p) '' U) := by
    rw [image_comp,image_comp]
    exact d.isOpen_image_of_subset_source
      (g.isOpenMap _ (param_open_of_ring dp ip (q 0) ou (sub.trans inter_subset_left)))
      (by rintro _ ⟨w,⟨z,hz,rfl⟩,rfl⟩; exact (sub hz).2)
  have loc : ∀ z ∈ V, ∃ U, IsOpen U ∧ z ∈ U ∧ U ⊆ V ∧
      Admissible U (d ∘ g ∘ p) ∧ ∀ᵐ w : ℂ, w ∈ U → bound k (d ∘ g ∘ p) w := by
    intro z hz
    obtain ⟨r,rp,inc⟩ := nhds_basis_closedBall.mem_iff.mp (oV.mem_nhds hz)
    let U := ball z r
    have sub : U ⊆ V := ball_subset_closedBall.trans inc
    have ct : IsCompact (closedBall z r) := isCompact_closedBall _ _
    have si := inc.trans (show V ⊆ D from inter_subset_left)
    have ev := ContinuousMap.tendsto_nhds_compactOpen.mp lim (p '' closedBall z r)
      (ct.image_of_continuousOn (dp.continuousOn.mono si)) d.source d.open_source
      (by rintro _ ⟨v,hv,rfl⟩; exact (inc hv).2)
    refine ⟨U,isOpen_ball,mem_ball_self rp,sub,?_,(bd y).mono fun w hw h => hw (sub h).1 (sub h).2⟩
    apply admissible_of_ring_limit isOpen_ball (cg.mono sub) (ig.mono sub)
      (fun ou s => og ou (s.trans sub)) (fun s cp sU =>
        chart_uniform_of_compactOpen lim cp (dp.continuousOn.mono
          (sU.trans (sub.trans inter_subset_left))) y (fun _ h => (sub (sU h)).2)) one
    filter_upwards [ev] with n hn
    have mp : MapsTo (F n ∘ p) U d.source :=
      fun w hw => hn (mem_image_of_mem _ (ball_subset_closedBall hw))
    exact (q n).patch (dp.mono (sub.trans inter_subset_left))
      (ip.mono (sub.trans inter_subset_left)) y mp
  obtain ⟨ad,ratio⟩ := admissible_of_local_bound oV loc
  exact ⟨_,_,ad.sobolev oV,ratio⟩

/-- Sharp ring-distortion stability on arbitrary Riemann surfaces,
conditional only on orientation of the homeomorphic limit. -/
theorem ring_sharp_limit (b : S ≃ₜ X) (bp : IsOrientationPreservingMarking b)
    {F : ℕ → X ≃ₜ Z} {g : X ≃ₜ Z} {K : ℝ} (one : 1 ≤ K)
    (q : ∀ n, RingQC K (F n)) (pos : ∀ n, IsOrientationPreservingMarking (b.trans (F n)))
    (lim : Tendsto (fun n => (F n).toContinuousMap) atTop (𝓝 g.toContinuousMap))
    (gp : IsOrientationPreservingMarking (b.trans g)) : RingQC K g :=
  ring_sharp_limit_of_qualitative b bp one q pos lim gp
    (surface_sobolev_sharp_limit b bp one q pos lim gp).ring

end Quasiconformal.Tensor
end
