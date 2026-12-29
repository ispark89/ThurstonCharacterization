/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.PrincipalIdentification
public import Foundations.Quasiconformal.Beltrami.AENormal
public import Foundations.TeichmullerSpaces.JointMotion
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section
/-! # Uniform normal-family estimates for normalized planar holomorphic motions. -/
open Set Filter Topology Metric Complex Surface Thurston Thurston.Sphere
open scoped OnePoint Manifold
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Motion

private def anchors : Set Y := {∞, ((0:ℂ):Y), ((1:ℂ):Y)}
private theorem anchors_fin : anchors.Finite := by simp [anchors]
private theorem anchors_three : 3 ≤ anchors.ncard := by simp [anchors, Set.ncard_insert_of_notMem]
private theorem coe_avoids {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : (z:Y) ∉ anchors := by
  simp [anchors,h0,h1]

/-- A family defined on the open complex unit disk, with each slice a normalized
embedding and each point evaluation holomorphic. -/
structure PlaneMotion where
  eval : ℂ → ℂ → ℂ
  start : ∀ z, eval 0 z = z
  hol : ∀ z, DifferentiableOn ℂ (fun t => eval t z) (ball 0 1)
  inj : ∀ t ∈ ball (0:ℂ) 1, Function.Injective (eval t)
  cont : ∀ t ∈ ball (0:ℂ) 1, Continuous (eval t)
  fix0 : ∀ t ∈ ball (0:ℂ) 1, eval t 0 = 0
  fix1 : ∀ t ∈ ball (0:ℂ) 1, eval t 1 = 1

variable {k : ℝ} (kn : 0 ≤ k) (kl : k < 1)

private theorem compact_range_at (kn : 0 ≤ k) (kl : k < 1) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    ∃ K : Set Y, IsCompact K ∧ K ⊆ anchorsᶜ ∧
      ∀ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 1) →
        (∀ t ∈ ball (0:ℂ) 1, q t ≠ 0 ∧ q t ≠ 1) → q 0 = z →
        ∀ t, ‖t‖ ≤ k → (q t:Y) ∈ K := by
  obtain ⟨V,nV,K,hK,sub,H⟩ := omitted_compact (E := ℂ) anchors_fin anchors_three
    (coe_avoids h0 h1) kn kl
  refine ⟨K,hK,sub,fun q dq avoid iz t ht => ?_⟩
  apply H (fun t => (q t:Y)) (fun t h => (dcoe (dq.differentiableAt (isOpen_ball.mem_nhds h))).mdifferentiableWithinAt)
    (fun t h => coe_avoids (avoid t h).1 (avoid t h).2) _ t ht
  rw [iz]
  exact mem_of_mem_nhds nV

private theorem bounded_at (kn : 0 ≤ k) (kl : k < 1) (z : ℂ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (f : PlaneMotion) t, ‖t‖ ≤ k → ‖f.eval t z‖ ≤ M := by
  by_cases h0 : z = 0
  · subst z
    exact ⟨0,le_rfl,fun f t ht => by rw [f.fix0 t (mem_ball_zero_iff.mpr (ht.trans_lt kl)),norm_zero]⟩
  by_cases h1 : z = 1
  · subst z
    exact ⟨1,zero_le_one,fun f t ht => by rw [f.fix1 t (mem_ball_zero_iff.mpr (ht.trans_lt kl)),norm_one]⟩
  obtain ⟨K,hK,sub,H⟩ := compact_range_at kn kl h0 h1
  have cs : ContinuousOn south K := south.continuousOn.mono (fun y hy => by
    rw [south_source]
    intro he
    exact sub hy (by simp [anchors,mem_singleton_iff.mp he]))
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn cs
  refine ⟨max M 0,le_max_right _ _,fun f t ht => ?_⟩
  have e := H (fun u => f.eval u z) (f.hol z) (fun u hu => ⟨
    fun e => h0 (f.inj u hu (e.trans (f.fix0 u hu).symm)),
    fun e => h1 (f.inj u hu (e.trans (f.fix1 u hu).symm))⟩) (f.start z) t ht
  simpa only [south_coe] using (hM _ e).trans (le_max_left _ 0)

/-- A slice at a parameter in the closed smaller disk. -/
def MotionSlice (k : ℝ) := {p : PlaneMotion × ℂ // ‖p.2‖ ≤ k}

def MotionSlice.map (s : MotionSlice k) : ℂ → ℂ := s.val.1.eval s.val.2

private theorem ratio_hol (f : PlaneMotion) {x c y : ℂ} (xc : x ≠ c) :
    DifferentiableOn ℂ (fun t => (f.eval t y-f.eval t x)/(f.eval t c-f.eval t x)) (ball 0 1) :=
  ((f.hol y).sub (f.hol x)).div ((f.hol c).sub (f.hol x))
    (fun t ht => sub_ne_zero.mpr (fun h => xc (f.inj t ht h).symm))

private theorem ratio_avoids (f : PlaneMotion) {x c y : ℂ} (xc : x ≠ c) (yx : y ≠ x) (yc : y ≠ c)
    (t : ℂ) (ht : t ∈ ball (0:ℂ) 1) :
    (f.eval t y-f.eval t x)/(f.eval t c-f.eval t x) ≠ 0 ∧
    (f.eval t y-f.eval t x)/(f.eval t c-f.eval t x) ≠ 1 := by
  have hn : f.eval t c-f.eval t x ≠ 0 := sub_ne_zero.mpr (fun h => xc (f.inj t ht h).symm)
  refine ⟨div_ne_zero (sub_ne_zero.mpr (fun h => yx (f.inj t ht h))) hn,?_⟩
  rw [ne_eq,div_eq_one_iff_eq hn]
  exact fun h => yc (f.inj t ht (sub_left_inj.mp h))

theorem motionSlices_equicontinuous (kn : 0 ≤ k) (kl : k < 1) : Equicontinuous (fun s : MotionSlice k => s.map) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε he
  let c := x+1
  have xc : x ≠ c := by simp [c]
  obtain ⟨M,hM,bM⟩ := bounded_at kn kl x
  obtain ⟨N,hN,bN⟩ := bounded_at kn kl c
  let L := M+N+1
  have lp : 0 < L := by dsimp [L]; positivity
  let W : Set Y := south ⁻¹' ball (0:ℂ) (ε/L)
  have nW : W ∈ 𝓝 ((0:ℂ):Y) :=
    (south.continuousAt (by rw [south_source]; exact OnePoint.coe_ne_infty _))
      (by rw [south_coe]; exact ball_mem_nhds _ (div_pos he lp))
  have near := omitted_cusp (E := ℂ) anchors_fin anchors_three
    (show ((0:ℂ):Y) ∈ anchors by simp [anchors]) kn kl nW
  have near' : ∀ᶠ y : ℂ in 𝓝 x,
      ∀ q : ℂ → Y, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q (ball 0 1) →
        MapsTo q (ball 0 1) anchorsᶜ → q 0 = (((y-x)/(c-x):ℂ):Y) →
        ∀ t, ‖t‖ ≤ k → q t ∈ W := by
    have cc : Continuous (fun y : ℂ => (((y-x)/(c-x):ℂ):Y)) :=
      OnePoint.continuous_coe.comp ((continuous_id.sub continuous_const).div_const _)
    have ct : Tendsto (fun y : ℂ => (((y-x)/(c-x):ℂ):Y)) (𝓝 x) (𝓝 ((0:ℂ):Y)) := by simpa using (cc.continuousAt (x := x)).tendsto
    exact ct.eventually near
  obtain ⟨δ,dp,sub⟩ := Metric.mem_nhds_iff.mp (near'.and (continuousAt_id.eventually_ne xc))
  refine ⟨δ,dp,fun y hy s => ?_⟩
  have ⟨H,yc⟩ := sub (mem_ball.mpr hy)
  by_cases yx : y = x
  · simpa [yx] using he
  let f := s.val.1
  let t := s.val.2
  have ht := s.property
  have hv := mem_ball_zero_iff.mpr (ht.trans_lt kl)
  let q (v : ℂ) : ℂ := (f.eval v y-f.eval v x)/(f.eval v c-f.eval v x)
  have eq0 : q 0 = (y-x)/(c-x) := by simp [q,f.start]
  have hq := H (fun v => (q v:Y)) (fun v h =>
      (dcoe ((ratio_hol f xc (y := y)).differentiableAt (isOpen_ball.mem_nhds h))).mdifferentiableWithinAt)
    (fun v h => coe_avoids (ratio_avoids f xc yx yc v h).1 (ratio_avoids f xc yx yc v h).2)
    (congrArg OnePoint.some eq0) t ht
  have qb : ‖q t‖ < ε/L := by simpa [W,mem_ball_zero_iff] using hq
  have dd : ‖f.eval t c-f.eval t x‖ ≤ L := by
    dsimp [L]
    linarith [norm_sub_le (f.eval t c) (f.eval t x), bM f t ht,bN f t ht]
  have e : q t * (f.eval t c-f.eval t x) = f.eval t y-f.eval t x :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr fun e => xc (f.inj t hv e).symm)
  change dist (f.eval t x) (f.eval t y) < ε
  rw [dist_comm]
  rw [dist_eq_norm,← e,norm_mul]
  calc
    _ ≤ ‖q t‖ * L := mul_le_mul_of_nonneg_left dd (norm_nonneg _)
    _ < ε := (lt_div_iff₀ lp).mp qb


def MotionSlice.continuousMap (kl : k < 1) (s : MotionSlice k) : C(ℂ,ℂ) :=
  ⟨s.map,s.val.1.cont s.val.2 (mem_ball_zero_iff.mpr (s.property.trans_lt kl))⟩

def motionClosure (kl : k < 1) : Set C(ℂ,ℂ) :=
  closure (range (MotionSlice.continuousMap kl))

theorem motionClosure_compact (kn : 0 ≤ k) (kl : k < 1) : IsCompact (motionClosure kl) := by
  have emb : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact (α := ℂ) (β := ℂ)) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding,?_⟩
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
  let F := MotionSlice.continuousMap kl
  have eq : Equicontinuous (fun g : range F => ⇑g.val) := by
    choose s hs using fun g : range F => g.property
    have e : (fun g : range F => ⇑g.val) = (fun s : MotionSlice k => s.map) ∘ s := by
      funext g
      exact congrArg (fun v : C(ℂ,ℂ) => ⇑v) (hs g).symm
    rw [e]
    exact (motionSlices_equicontinuous kn kl).comp s
  apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun u : C(ℂ,ℂ) => ⇑u) (fun _ h => h) emb (fun S _ => eq.equicontinuousOn S)
  intro S hS x hx
  obtain ⟨M,hM,H⟩ := bounded_at kn kl x
  refine ⟨closedBall 0 M,isCompact_closedBall _ _,?_⟩
  rintro g ⟨s,rfl⟩
  exact mem_closedBall_zero_iff.mpr (H s.val.1 s.val.2 s.property)

theorem motionClosure_anchors (kl : k < 1) {g : C(ℂ,ℂ)} (hg : g ∈ motionClosure kl) :
    g 0 = 0 ∧ g 1 = 1 := by
  constructor
  · apply closure_minimal _ (isClosed_eq (((continuous_id (X := C(ℂ,ℂ))).eval_const 0)) continuous_const) hg
    rintro _ ⟨s,rfl⟩
    exact s.val.1.fix0 _ (mem_ball_zero_iff.mpr (s.property.trans_lt kl))
  · apply closure_minimal _ (isClosed_eq (((continuous_id (X := C(ℂ,ℂ))).eval_const 1)) continuous_const) hg
    rintro _ ⟨s,rfl⟩
    exact s.val.1.fix1 _ (mem_ball_zero_iff.mpr (s.property.trans_lt kl))

theorem motionClosure_avoids (kn : 0 ≤ k) (kl : k < 1) {g : C(ℂ,ℂ)} (hg : g ∈ motionClosure kl)
    {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : g z ≠ 0 ∧ g z ≠ 1 := by
  obtain ⟨K,hK,sub,H⟩ := compact_range_at kn kl h0 h1
  have cl : IsClosed {v : C(ℂ,ℂ) | (v z:Y) ∈ K} :=
    hK.isClosed.preimage (OnePoint.continuous_coe.comp (((continuous_id (X := C(ℂ,ℂ))).eval_const z)))
  have hl : range (MotionSlice.continuousMap kl) ⊆ {v : C(ℂ,ℂ) | (v z:Y) ∈ K} := by
    rintro v ⟨s,rfl⟩
    exact H (fun t => s.val.1.eval t z) (s.val.1.hol z) (fun t ht => ⟨
      fun e => h0 (s.val.1.inj t ht (e.trans (s.val.1.fix0 _ ht).symm)),
      fun e => h1 (s.val.1.inj t ht (e.trans (s.val.1.fix1 _ ht).symm))⟩)
      (s.val.1.start z) _ s.property
  have hz : (g z:Y) ∈ K := closure_minimal hl cl hg
  have h := sub hz
  constructor
  · intro e; exact h (by simp [anchors,e])
  · intro e; exact h (by simp [anchors,e])

theorem motionClosure_injective (kn : 0 ≤ k) (kl : k < 1) {g : C(ℂ,ℂ)} (hg : g ∈ motionClosure kl) :
    Function.Injective g := by
  have fix := motionClosure_anchors kl hg
  have avoids {x : ℂ} (hx : x ≠ 0) (hy : x ≠ 1) := motionClosure_avoids kn kl hg hx hy
  intro x y e
  by_contra ne
  by_cases x0 : x = 0
  · subst x
    by_cases y1 : y = 1
    · subst y; rw [fix.1,fix.2] at e; exact zero_ne_one e
    exact (avoids (Ne.symm ne) y1).1 (e.symm.trans fix.1)
  by_cases x1 : x = 1
  · subst x
    by_cases y0 : y = 0
    · subst y; rw [fix.1,fix.2] at e; exact one_ne_zero e
    exact (avoids y0 (Ne.symm ne)).2 (e.symm.trans fix.2)
  by_cases y0 : y = 0
  · subst y; exact (avoids x0 x1).1 (e.trans fix.1)
  -- Use zero as a third label, so the normalized difference omits all three anchors.
  obtain ⟨K,hK,sub,H⟩ := compact_range_at kn kl
    (div_ne_zero (sub_ne_zero.mpr (Ne.symm ne)) (sub_ne_zero.mpr (Ne.symm x0)))
    (by rw [ne_eq,div_eq_one_iff_eq (sub_ne_zero.mpr (Ne.symm x0))]
        exact fun h => y0 (sub_left_inj.mp h))
  let Q (v : C(ℂ,ℂ)) : Y := ↑((v y-v x)/(v 0-v x))
  have qcont : ContinuousAt Q g := OnePoint.continuous_coe.continuousAt.comp
    (((((continuous_id (X := C(ℂ,ℂ))).eval_const y)).continuousAt.sub
      (((continuous_id (X := C(ℂ,ℂ))).eval_const x)).continuousAt).div
      ((((continuous_id (X := C(ℂ,ℂ))).eval_const 0)).continuousAt.sub
       (((continuous_id (X := C(ℂ,ℂ))).eval_const x)).continuousAt)
      (sub_ne_zero.mpr (fun h => (avoids x0 x1).1 (h.symm.trans fix.1))))
  have qmem : Q g ∈ K := by
    by_contra h
    have nh : Q ⁻¹' Kᶜ ∈ 𝓝 g := qcont (hK.isClosed.isOpen_compl.mem_nhds h)
    obtain ⟨v,hv,⟨s,rfl⟩⟩ := mem_closure_iff_nhds.mp hg _ nh
    apply hv
    apply H (fun t => (s.val.1.eval t y-s.val.1.eval t x)/(s.val.1.eval t 0-s.val.1.eval t x))
      (ratio_hol s.val.1 x0) (ratio_avoids s.val.1 x0 (Ne.symm ne) y0) _ _ s.property
    simp [s.val.1.start]
  have z : Q g = ((0:ℂ):Y) := by dsimp [Q]; rw [e,sub_self,zero_div]
  exact sub qmem (by simp [anchors,z])

theorem motionClosure_eventually_large (kn : 0 ≤ k) (kl : k < 1) (M : ℝ) :
    ∀ᶠ z : ℂ in Bornology.cobounded ℂ, ∀ g ∈ motionClosure kl, M ≤ ‖g z‖ := by
  let W := ((OnePoint.some : ℂ → Y) '' closedBall (0:ℂ) M)ᶜ
  have nW : W ∈ 𝓝 (∞:Y) :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds
      (by rintro ⟨z,hz,e⟩; exact OnePoint.coe_ne_infty z e)
  have near := omitted_cusp (E := ℂ) anchors_fin anchors_three
    (show (∞:Y) ∈ anchors by simp [anchors]) kn kl nW
  have ct : Tendsto (OnePoint.some : ℂ → Y) (Bornology.cobounded ℂ) (𝓝 ∞) := by
    rw [Metric.cobounded_eq_cocompact,← coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  have ne : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 ∧ z ≠ 1 :=
    (Bornology.eventually_ne_cobounded 0).and (Bornology.eventually_ne_cobounded 1)
  filter_upwards [ct.eventually near,ne] with z H hz
  intro g hg
  have cl : IsClosed {v : C(ℂ,ℂ) | M ≤ ‖v z‖} :=
    isClosed_le continuous_const (continuous_norm.comp (((continuous_id (X := C(ℂ,ℂ))).eval_const z)))
  apply closure_minimal _ cl hg
  rintro _ ⟨s,rfl⟩
  have h := H (fun t => (s.val.1.eval t z:Y)) (fun t ht =>
      (dcoe ((s.val.1.hol z).differentiableAt (isOpen_ball.mem_nhds ht))).mdifferentiableWithinAt)
    (fun t ht => coe_avoids
      (fun e => hz.1 (s.val.1.inj t ht (e.trans (s.val.1.fix0 _ ht).symm)))
      (fun e => hz.2 (s.val.1.inj t ht (e.trans (s.val.1.fix1 _ ht).symm))))
    (congrArg OnePoint.some (s.val.1.start z)) _ s.property
  exact (lt_of_not_ge (fun e => h ⟨_,mem_closedBall_zero_iff.mpr e,rfl⟩)).le


theorem motionClosure_proper (kn : 0 ≤ k) (kl : k < 1) {g : C(ℂ,ℂ)} (hg : g ∈ motionClosure kl) :
    Tendsto g (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  apply Filter.tendsto_atTop.mpr
  intro M
  exact (motionClosure_eventually_large kn kl M).mono fun z h => h g hg

end Quasiconformal.AhlforsBers
end
