/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.Holonomy
@[expose] public section
open Surface Surface.Collar Surface.Collar.Polar Surface.Collar.Holonomy
open Complex Set Function Topology Filter Metric
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Surface.Collar.Displacement
variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]

/-- Project a path from a lift to its translate. Transport along this loop acts
on every deck translate of the starting point by lifting the translated path. -/
lemma deck_action [PathConnectedSpace E] {p : E → X} (c : IsCoveringMap p)
    (a : E) (f : C(E,E)) (h : p ∘ f = p) :
    ∃ γ : FundamentalGroup X (p a), ∀ (g : C(E,E)) (hg : p ∘ g = p),
      (c.monodromyPerm (p a) γ ⟨g a,congrFun hg a⟩).val = g (f a) := by
  let b := PathConnectedSpace.somePath a (f a)
  let l : Path (p a) (p a) := (b.map c.continuous).cast rfl (congrFun h a).symm
  refine ⟨.of (.mk l),fun g hg => ?_⟩
  have r := c.monodromy_eq_apply_one (γ := l) (Γ := g.comp b.toContinuousMap)
    (e := ⟨g a,congrFun hg a⟩) (funext fun t => congrFun hg (b t))
    (show g (b 0) = g a by rw [b.source])
  exact r.trans (congrArg g b.target)

lemma deck_comm [PathConnectedSpace E] {p : E → X} (c : IsCoveringMap p)
    (a : E) (comm : ∀ x y : FundamentalGroup X (p a), x*y = y*x)
    (f g : C(E,E)) (h : p ∘ f = p) (k : p ∘ g = p) : g (f a) = f (g a) := by
  obtain ⟨u,r⟩ := deck_action c a f h
  obtain ⟨v,s⟩ := deck_action c a g k
  let b : ↥(p ⁻¹' {p a}) := ⟨a,rfl⟩
  have p1 : c.monodromyPerm (p a) u b = ⟨f a,congrFun h a⟩ :=
    Subtype.ext (r (ContinuousMap.id E) rfl)
  have p2 : c.monodromyPerm (p a) v b = ⟨g a,congrFun k a⟩ :=
    Subtype.ext (s (ContinuousMap.id E) rfl)
  rw [← r g k,← s f h,← p1,← p2]
  have e := congrArg (c.monodromyPerm (p a)) (comm u v)
  rw [map_mul,map_mul] at e
  exact congrArg (fun t : Equiv.Perm _ => (t b).val) e

variable [ChartedSpace ℂ X]
theorem centered_disk (C : Cover X) {a : ℂ} (ha : a ∈ halfPlane) :
    IsCoveringMap (disk.domRestrict (C.proj ∘ uncay a)) ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (C.proj ∘ uncay a) disk := by
  have hu : MapsTo (uncay a) disk halfPlane := fun _ h => uncay_upper ha (inside.mp h)
  have hc : MapsTo (cay a) halfPlane disk := fun _ h => inside.mpr (cay_disk ha h)
  have du : DifferentiableOn ℂ (uncay a) disk := by
    have h : ∀ z ∈ disk, 1-z ≠ 0 := fun _ hz => disk_denom (inside.mp hz)
    unfold uncay
    fun_prop (disch := assumption)
  have dc : DifferentiableOn ℂ (cay a) halfPlane := by
    have h : ∀ z ∈ halfPlane, z - conj a ≠ 0 := fun _ hz => away_conj ha hz
    unfold cay
    fun_prop (disch := assumption)
  let e : disk ≃ₜ ↥halfPlane := {
    toFun := fun z => ⟨_,hu z.property⟩
    invFun := fun z => ⟨_,hc z.property⟩
    left_inv := fun z => Subtype.ext (cay_uncay ha (inside.mp z.property))
    right_inv := fun z => Subtype.ext (uncay_cay ha z.property)
    continuous_toFun := du.continuousOn.domRestrict.subtype_mk _
    continuous_invFun := dc.continuousOn.domRestrict.subtype_mk _ }
  exact ⟨C.covering.comp_homeomorph e,C.holomorphic.comp du.mdifferentiableOn hu⟩

variable [IsManifold 𝓘(ℂ) ω X]
abbrev upper := ↥halfPlane
def proj (C : Cover X) (a : upper) := C.proj a

theorem transport (C : Cover X) (a b : upper) (h : proj C b = proj C a) :
    ∃ (r : ℂ) (_hr : normSq r = 1) (g : C(upper,upper)), proj C ∘ g = proj C ∧
      g a = b ∧ ∀ z, (g z).val = changeBase a b r z := by
  obtain ⟨s,d⟩ := centered_disk C b.property
  obtain ⟨t,e⟩ := centered_disk C a.property
  obtain ⟨r,k,m⟩ := disk_rotation s t d e (by simpa [uncay,proj] using h)
  let g : C(upper,upper) := ⟨fun z => ⟨_,changeBase_on a.property b.property k z.property⟩,
    (changeBase_diff a.property k).continuousOn.domRestrict.subtype_mk _⟩
  refine ⟨r,k,g,funext fun z => ?_,Subtype.ext (by simp [g,changeBase,cay,uncay]),fun _ => rfl⟩
  have u := m _ (inside.mpr (cay_disk a.property z.property))
  simp only [comp_apply,uncay_cay a.property z.property] at u
  exact u

/-- The squared hyperbolic sine of the displacement descends to the compact quotient. -/
theorem bounded [CompactSpace X] (C : Cover X)
    (comm : ∀ z : X, ∀ x y : FundamentalGroup X z, x*y = y*x)
    (f : C(upper,upper)) (h : proj C ∘ f = proj C) :
    ∃ M : ℝ, ∀ z : upper, quad z (f z) ≤ M := by
  have conv : Convex ℝ halfPlane := convex_halfSpace_gt Complex.imLm.isLinear 0
  let : PathConnectedSpace upper := isPathConnected_iff_pathConnectedSpace.mp
    (conv.isPathConnected ⟨I,show 0 < I.im by simp⟩)
  let q (z : upper) := quad z (f z)
  have ct : Continuous q := by
    unfold q quad
    exact (continuous_normSq.comp (continuous_subtypeVal.sub
      (continuous_subtypeVal.comp f.continuous))).div (by fun_prop)
        (fun z => mul_ne_zero (mul_ne_zero (by norm_num) z.property.ne') (f z).property.ne')
  have eq (a b : upper) (e : proj C b = proj C a) : q b = q a := by
    obtain ⟨r,k,g,d,m,t⟩ := transport C a b e
    have l := deck_comm (p := proj C) C.covering a (comm _) f g h d
    unfold q
    rw [quad_dist b.property (f b).property,quad_dist a.property (f a).property,
      ← m,← l,t,t,changeBase_dist a.property b.property k a.property (f a).property]
  have sur : Surjective (proj C) := fun x => by
    obtain ⟨z,hz,e⟩ := C.onto x
    exact ⟨⟨z,hz⟩,e⟩
  let Q := q ∘ surjInv sur
  have u : Q ∘ proj C = q := funext fun a => eq a _ (surjInv_eq sur _)
  have c : Continuous Q := (C.covering.isQuotientMap sur).continuous_iff.mpr (u.symm ▸ ct)
  obtain ⟨M,k⟩ := (isCompact_range c).bddAbove
  exact ⟨M,fun z => k ⟨proj C z,congrFun u z⟩⟩

lemma vanishes {F : ℂ → ℂ} (d : DifferentiableOn ℂ F disk) (M : ℝ)
    (b : ∀ w ∈ disk, normSq (F w) ≤ M * (1 - normSq w)) : F 0 = 0 := by
  have u (r : ℝ) (p : 0 < r) (l : r < 1) : ‖F 0‖ ≤ Real.sqrt (M*(1-r^2)) := by
    have s : closedBall (0:ℂ) r ⊆ disk := closedBall_subset_ball l
    have co : DiffContOnCl ℂ F (ball 0 r) :=
      ⟨d.mono (ball_subset_closedBall.trans s),by rw [closure_ball _ p.ne']; exact d.continuousOn.mono s⟩
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball co _
      (subset_closure (mem_ball_self p))
    rw [frontier_ball _ p.ne']
    intro z hz
    have k := b z (s (sphere_subset_closedBall hz))
    rw [normSq_eq_norm_sq,normSq_eq_norm_sq,mem_sphere_zero_iff_norm.mp hz] at k
    exact Real.le_sqrt_of_sq_le k
  have t : Tendsto (fun r : ℝ => Real.sqrt (M*(1-r^2))) (𝓝[<] 1)
      (𝓝 (Real.sqrt (M*(1-(1:ℝ)^2)))) :=
    (show Continuous (fun r : ℝ => Real.sqrt (M*(1-r^2))) by fun_prop).continuousWithinAt
  have h := ge_of_tendsto t (by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
      with r l p using u r p l)
  simpa using h

/-- Center at the starting point. The Cayley difference is holomorphic and its
squared modulus is bounded by M times the radial deficit on each circle. -/
theorem fixed_of_bounded {a b : ℂ} (ha : a ∈ halfPlane) (hb : b ∈ halfPlane)
    {r : ℂ} (hr : normSq r = 1) (M : ℝ)
    (k : ∀ z ∈ halfPlane, quad z (changeBase a b r z) ≤ M) : b = a := by
  let g := changeBase a b r
  have hu : MapsTo (uncay a) disk halfPlane := fun _ h => uncay_upper ha (inside.mp h)
  have du : DifferentiableOn ℂ (uncay a) disk := by
    have h : ∀ z ∈ disk, 1-z ≠ 0 := fun _ hz => disk_denom (inside.mp hz)
    unfold uncay
    fun_prop (disch := assumption)
  have dc : DifferentiableOn ℂ (cay a) halfPlane := by
    have h : ∀ z ∈ halfPlane, z - conj a ≠ 0 := fun _ hz => away_conj ha hz
    unfold cay
    fun_prop (disch := assumption)
  have hg : MapsTo g halfPlane halfPlane := changeBase_on ha hb hr
  let F := fun w => cay a (uncay a w) - cay a (g (uncay a w))
  have d : DifferentiableOn ℂ F disk :=
    (dc.comp du hu).sub (dc.comp ((changeBase_diff ha hr).comp du hu) (hg.comp hu))
  have h := vanishes d M (by
    intro w hw
    let z := uncay a w
    have hz : 0 < z.im := hu hw
    have hq := quad_pos hz ha
    have hw' : 1 - normSq w = 1 / (quad z a + 1) := by
      have l := cay_diff ha hz ha
      rw [show cay a z = w from cay_uncay ha (inside.mp hw),
        show cay a a = 0 by simp [cay],sub_zero,show quad a a = 0 by simp [quad]] at l
      rw [l]; field_simp; ring
    change normSq (cay a z - cay a (g z)) ≤ _
    rw [cay_diff ha hz (hg hz),hw',← div_div, mul_one_div]
    exact (div_le_self (div_nonneg (quad_pos hz (hg hz)) (by positivity))
      (le_add_of_nonneg_left (quad_pos (hg hz) ha))).trans
        (div_le_div_of_nonneg_right (k z hz) (by positivity)))
  have e : cay a a = cay a b := by simpa [F,g,changeBase,uncay,cay] using sub_eq_zero.mp h
  exact (uncay_cay ha hb).symm.trans ((congrArg (uncay a) e.symm).trans (uncay_cay ha ha))

theorem nonabelian [CompactSpace X] (C : Cover X) :
    ¬ ∀ z : X, ∀ x y : FundamentalGroup X z, x*y = y*x := by
  intro comm
  have i : Injective (proj C) := by
    intro a b e
    obtain ⟨r,k,f,h,_,u⟩ := transport C b a e
    obtain ⟨M,bnd⟩ := bounded C comm f h
    apply Subtype.ext
    apply fixed_of_bounded b.property a.property k M
    intro z hz
    rw [← show (f ⟨z,hz⟩).val = _ from u ⟨z,hz⟩]
    exact bnd ⟨z,hz⟩
  have s : Surjective (proj C) := fun x => by
    obtain ⟨z,hz,e⟩ := C.onto x
    exact ⟨⟨z,hz⟩,e⟩
  let E : upper ≃ₜ X := (IsOpenEmbedding.of_continuous_injective_isOpenMap C.covering.continuous i C.covering.isOpenMap).toHomeomorph.trans (Homeomorph.setCongr s.range_eq |>.trans (Homeomorph.Set.univ X))
  let : CompactSpace upper := E.symm.compactSpace
  have ne : (univ : Set upper).Nonempty := ⟨⟨I,show 0 < I.im by simp⟩,trivial⟩
  obtain ⟨z,_,h⟩ := isCompact_univ.exists_isMinOn ne
    (continuous_im.comp (continuous_subtypeVal (p := fun z => z ∈ halfPlane))).continuousOn
  have l : 0 < z.val.im := z.property
  let w : upper := ⟨⟨0,z.val.im/2⟩,half_pos l⟩
  exact (half_lt_self l).not_ge (h (mem_univ w))

/-- A compact quotient of the half-plane has noncommuting loops at every basepoint. -/
theorem noncommuting_loops [CompactSpace X] (C : Cover X) (x : X) :
    ∃ g h : FundamentalGroup X x, g*h ≠ h*g := by
  by_contra! h
  have convex : Convex ℝ halfPlane := convex_halfSpace_gt Complex.imLm.isLinear _
  let : PathConnectedSpace upper := isPathConnected_iff_pathConnectedSpace.mp
    (convex.isPathConnected ⟨I,show 0 < I.im by simp⟩)
  have sur : Surjective (proj C) := fun y => by
    obtain ⟨z,hz,e⟩ := C.onto y
    exact ⟨⟨z,hz⟩,e⟩
  let : PathConnectedSpace X := sur.pathConnectedSpace C.covering.continuous
  apply nonabelian C
  intro y a b
  let j := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x
  exact j.injective (by rw [map_mul,map_mul,h])
end Surface.Collar.Displacement
