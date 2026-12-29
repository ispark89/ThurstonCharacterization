/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FinitePieces

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {D E : Set ℂ} {f g : ℂ → X} {A : Set X}
theorem horizontal_period (nf : NaturalDevelopment q D f)
    (od : IsOpen D) {x a b c : ℝ} (ab : a ≤ b) (bc : b < c)
    (seg : ∀ t ∈ Icc a c, xy t x ∈ D)
    (hit : f (xy b x) = f (xy c x)) :
    f (xy a x) = f (xy (a+(c-b)) x) := by
  let z := fun t => xy t x
  have ev := horizontal_translation nf od bc (fun t ht => seg t ⟨ab.trans ht.1,ht.2⟩) hit
  let τ := fun w : ℂ => z c+(1:ℂ)*(w-z b)
  have action (t : ℝ) : τ (z t) = z (t+(c-b)) := by
    simp [τ,z,xy]
    ring
  have eq : f =ᶠ[𝓝 (z b)] (f ∘ τ) := by simpa only [τ,z,one_mul] using ev
  let K := z '' Icc a b
  have hK : IsPreconnected K := isPreconnected_Icc.image z (by unfold z xy; fun_prop)
  have sub : K ⊆ D := image_subset_iff.mpr (fun t ht => seg t ⟨ht.1,ht.2.trans bc.le⟩)
  have map : MapsTo τ K D := by
    rintro _ ⟨t,ht,rfl⟩
    rw [action]
    exact seg _ ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have eqa : f (z a) = f (τ (z a)) :=
    (nf.propagate_affine_germ od (s := 1) (v := z c) (by simp) eq hK
      (mem_image_of_mem z ⟨ab,le_rfl⟩) sub map (mem_image_of_mem z ⟨le_rfl,ab⟩)).eq_of_nhds
  rwa [action] at eqa

variable {y : ℝ}
theorem late_hit (op : IsOpen D) (nf : NaturalDevelopment q D f)
    (seg : ∀ t ≥ 0, xy t y ∈ D) {x : X}
    (reg : x ∉ singularSet q) (lv : IsolatedLevel q A x)
    (ray : ∀ t ≥ 0, f (xy t y) ∈ A) :
    ∃ N ∈ 𝓝 x, ∀ t : ℝ, 1 < t → f (xy t y) ∈ N →
      ∃ s ∈ Ioo (t-1) (t+1), f (xy s y) = x := by
  obtain ⟨_,V,_,g,_,vo,_,v0,_,g0,_,_,_,_,_,ng,_⟩ := regular_local_development reg
  obtain ⟨r,rp,b⟩ := Metric.eventually_nhds_iff.mp
    ((vo.eventually_mem v0).and (lv vo ng 0 v0 g0))
  let U := Metric.ball (0:ℂ) (min r 1)
  have up := lt_min rp zero_lt_one
  have u0 := Metric.mem_ball_self (x := (0:ℂ)) up
  have sub : U ⊆ V := fun _ h => (b (Metric.ball_subset_ball (min_le_left r 1) h)).1
  refine ⟨g '' U,?_,?_⟩
  · rw [← g0,← ng.map_nhds vo v0]
    exact Filter.image_mem_map (Metric.ball_mem_nhds _ up)
  rintro t ht ⟨w,wu,e⟩
  have im := (b (Metric.ball_subset_ball (min_le_left r 1) wu)).2 (e.symm ▸ ray t (by linarith))
  rw [zero_im] at im
  have wr : (w.re:ℂ) = w := by simpa [im] using re_add_im w
  have small : |w.re| < 1 := by
    have a := (lt_min_iff.mp (Metric.mem_ball.mp wu)).2
    rw [dist_zero_right] at a
    exact (abs_re_le_norm w).trans_lt a
  obtain ⟨d,ds,ev⟩ := nf.match_germs ng op vo (seg _ (by linarith : 0 ≤ t)) (sub wu) e.symm
  let τ := fun z => w+d*(z-xy t y)
  obtain ⟨s,hs,eq⟩ : ∃ s ∈ Ioo (t-1) (t+1), τ (xy s y) = 0 := by
    rcases sq_eq_one_iff.mp ds with rfl|rfl
    · refine ⟨t-w.re,⟨by linarith [(abs_lt.mp small).2],by linarith [(abs_lt.mp small).1]⟩,?_⟩
      simp [τ,xy,wr]
    · refine ⟨t+w.re,⟨by linarith [(abs_lt.mp small).1],by linarith [(abs_lt.mp small).2]⟩,?_⟩
      simp [τ,xy,wr]
  let W := D ∩ τ ⁻¹' V
  let M := connectedComponentIn W (xy t y)
  have ct : Continuous τ := by unfold τ; fun_prop
  have mo : IsOpen M := (op.inter (vo.preimage ct)).connectedComponentIn
  have ms : M ⊆ W := connectedComponentIn_subset _ _
  have nt : NaturalDevelopment q (τ ⁻¹' V) (g ∘ τ) := by
    have a : τ = fun z => d*(z-(xy t y-d*w)) := by funext z; unfold τ; linear_combination -w*ds
    rw [a]; exact ng.affine_precomp vo ds
  have cv : Convex ℝ (τ ⁻¹' U) := by
    intro a ha c hc i j ip jp ij
    change τ (i • a + j • c) ∈ U
    rw [show τ (i • a + j • c) = i • τ a + j • τ c by
      simp only [τ,Complex.real_smul]; have e' : (i:ℂ)+j = 1 := by exact_mod_cast ij
      linear_combination (d*xy t y-w)*e']
    exact convex_ball _ _ ha hc ip jp ij
  have zs : segment ℝ (xy t y) (xy s y) ⊆ W := by
    have inc := cv.segment_subset (show xy t y ∈ τ ⁻¹' U by simpa [τ] using wu)
      (show xy s y ∈ τ ⁻¹' U from show τ _ ∈ U by rwa [eq])
    intro u hu
    refine ⟨?_,sub (inc hu)⟩
    obtain ⟨i,j,ip,jp,ij,rfl⟩ := hu
    have sp : 0 < s := by linarith [hs.1]
    have tp : 0 < t := by linarith
    convert seg (i*t+j*s) (by positivity) using 1
    apply Complex.ext <;> simp [xy]
    rw [← add_mul,ij,one_mul]
  have inM := (convex_segment _ _).isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ _ _) zs
  have e' := holomorphic_eqOn_of_eventuallyEq mo isPreconnected_connectedComponentIn
    (nf.hol.mono (ms.trans inter_subset_left)) (nt.hol.mono (ms.trans inter_subset_right))
    (inM (left_mem_segment ℝ _ _)) ev (inM (right_mem_segment ℝ _ _))
  exact ⟨s,hs,e'.trans ((congrArg g eq).trans g0)⟩

variable [CompactSpace X] [ConnectedSpace X]
theorem regular_cluster (nz : ∃ x, x ∉ q.zeroLocus)
    (op : IsOpen D) (nf : NaturalDevelopment q D f)
    (seg : ∀ t ≥ 0, xy t y ∈ D) :
    ∃ p ∉ singularSet q, MapClusterPt p atTop (fun t => f (xy t y)) := by
  let z := fun t => xy t y
  let γ := f ∘ z
  have ct : Continuous z := by unfold z xy; fun_prop
  obtain ⟨p,_,cl⟩ := isCompact_univ.exists_mapClusterPt (u := γ) (f := atTop)
    (by simp)
  by_cases ps : p ∈ singularSet q
  case neg => exact ⟨p,ps,cl⟩
  obtain ⟨C⟩ := coneCoordinate_of_nonzero nz p
  obtain ⟨U,L,uo,pu,lc,ul,src,off,_⟩ := C.compact_neighborhood
    ((singularSet_finite nz).sdiff (t := {p})).isClosed.isOpen_compl (by simp)
  have exit (a : ℝ) (ap : 0 ≤ a) : ∃ b ≥ a, γ b ∉ U := by
    by_contra! stay
    let W := D ∩ f ⁻¹' C.surfaceDomain
    have wo : IsOpen W := nf.hol.continuousOn.isOpen_inter_preimage op C.surfaceDomain_open
    let M := connectedComponentIn W (z a)
    have ms : M ⊆ W := connectedComponentIn_subset _ _
    have sub : z '' Ici a ⊆ M := (isPreconnected_Ici.image z ct.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem z le_rfl) (by
        rintro _ ⟨t,ht,rfl⟩
        exact ⟨seg t (ap.trans ht),src (ul (stay t ht))⟩)
    have ma := sub (mem_image_of_mem z (show a ∈ Ici a from le_rfl))
    have ga : C.squaredCoord (f (z a)) ≠ 0 := C.squaredCoord_ne_zero (ms ma).2
      (fun e => nf.avoids_singularSet (seg _ ap) (e.symm ▸ ps))
    obtain ⟨c,gc⟩ := ConeFan.germ_square (h := C.squaredCoord ∘ f) ga (by
      filter_upwards [wo.connectedComponentIn.mem_nhds ma] with u hu
      exact ⟨C.squaredCoord_analyticAt op nf (ms hu).1 (ms hu).2,
        C.squaredCoord_deriv_sq op nf (ms hu).1 (ms hu).2⟩)
    have eq : EqOn (C.squaredCoord ∘ f) (fun w => (w-c)^2) M := by
      apply holomorphic_eqOn_of_eventuallyEq wo.connectedComponentIn
        isPreconnected_connectedComponentIn _ _ ma gc
      · intro u hu
        exact (C.squaredCoord_analyticAt op nf (ms hu).1 (ms hu).2).differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
      · exact (show Differentiable ℂ (fun w : ℂ => (w-c)^2) by fun_prop).mdifferentiable.mdifferentiableOn
    obtain ⟨b,hb⟩ := lc.bddAbove_image (C.squaredCoord_continuousOn.norm.mono src)
    let t := max a (c.re+|b|+1)
    have ht : a ≤ t := le_max_left _ _
    have e := eq (sub (mem_image_of_mem z (show t ∈ Ici a from ht)))
    have h : ‖(C.squaredCoord ∘ f) (z t)‖ ≤ b := hb (mem_image_of_mem _ (ul (stay t ht)))
    rw [e,norm_pow] at h
    have low := le_trans (le_abs_self _) (abs_re_le_norm (z t-c))
    rw [sub_re,show (z t).re = t by simp [z,xy]] at low
    nlinarith [le_max_right a (c.re+|b|+1), le_abs_self b,abs_nonneg b,
      show c.re+|b|+1 ≤ t from le_max_right _ _]
  have cross (n : ℝ) : ∃ t ≥ n, γ t ∈ L ∩ Uᶜ := by
    obtain ⟨a,au,an,ap⟩ := ((mapClusterPt_iff_frequently.mp cl _ (uo.mem_nhds pu)).and_eventually
      ((eventually_ge_atTop n).and (eventually_ge_atTop 0))).exists
    obtain ⟨b,ab,bu⟩ := exit a ap
    have c : ContinuousOn γ (Icc a b) := nf.hol.continuousOn.comp ct.continuousOn
      (fun t ht => seg t (ap.trans ht.1))
    obtain ⟨t,ht,_,tc,tu⟩ := first_exit_interval ab c uo au bu
    exact ⟨t,an.trans ht.1.le,closure_minimal ul lc.isClosed tc,tu⟩
  choose t large mem using cross
  have td : Tendsto t atTop atTop := tendsto_atTop_mono large tendsto_id
  obtain ⟨w,⟨wl,wu⟩,wc⟩ := (lc.inter_right uo.isClosed_compl).exists_mapClusterPt
    (u := γ ∘ t) (f := atTop) (le_principal_iff.mpr (show ∀ᶠ n in atTop, γ (t n) ∈ L ∩ Uᶜ from Eventually.of_forall mem))
  refine ⟨w,fun ws => off wl ⟨ws,fun e => wu ((show w = p from e).symm ▸ pu)⟩,?_⟩
  exact mapClusterPt_iff_frequently.mpr fun V hv =>
    fun h => (mapClusterPt_iff_frequently.mp wc _ hv) (td.eventually h)

theorem isolated_ray_period [SecondCountableTopology X]
    (nz : ∃ x, x ∉ q.zeroLocus) (op : IsOpen D) (nf : NaturalDevelopment q D f)
    (seg : ∀ t ≥ 0, xy t y ∈ D)
    (ends : closure (horizontalLeaf q (f (xy 0 y))) \ horizontalLeaf q (f (xy 0 y)) ⊆ singularSet q) :
    ∃ t > 0, f (xy 0 y) = f (xy t y) := by
  let A := horizontalLeaf q (f (xy 0 y))
  have ray (t : ℝ) (ht : 0 ≤ t) : f (xy t y) ∈ A :=
    sat_run (leaf_sat _) op nf ht (fun s hs => seg _ hs.1) (leaf_self _ _)
  obtain ⟨p,pr,cl⟩ := regular_cluster nz op nf seg
  have pc : p ∈ closure A := by
    apply mem_closure_iff_nhds.mpr
    intro N hn
    obtain ⟨t,tn,tp⟩ := ((mapClusterPt_iff_frequently.mp cl _ hn).and_eventually (eventually_ge_atTop 0)).exists
    exact ⟨_,tn,ray _ tp⟩
  have pa : p ∈ A := by by_contra h; exact pr (ends ⟨pc,h⟩)
  have iso : IsolatedLevel q (horizontalLeaf q p) p := isolated_leaf pr (by rw [leaf_eq pa]; exact ends)
  rw [leaf_eq pa] at iso
  obtain ⟨N,hn,visit⟩ := late_hit op nf seg pr iso ray
  have often := mapClusterPt_iff_frequently.mp cl _ hn
  obtain ⟨a,an,ap⟩ := (often.and_eventually (eventually_gt_atTop 1)).exists
  obtain ⟨b,bn,bp⟩ := (often.and_eventually (eventually_gt_atTop (a+3))).exists
  obtain ⟨u,hu,eu⟩ := visit a ap an
  obtain ⟨v,hv,ev⟩ := visit b (by linarith) bn
  have uv : u < v := by linarith [hu.2,hv.1]
  have eq := horizontal_period nf op (show 0 ≤ u by linarith [hu.1]) uv (fun t ht => seg _ ht.1) (eu.trans ev.symm)
  exact ⟨v-u,sub_pos.mpr uv,by simpa using eq⟩
end Teichmuller.Hubbard
