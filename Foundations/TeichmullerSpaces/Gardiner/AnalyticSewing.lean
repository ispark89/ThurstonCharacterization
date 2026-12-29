/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.GenusZero
public import Foundations.Quasiconformal.Beltrami.PlaneSolution
public import TeichmullerSpace.NormalForm

@[expose] public section

/-! # Sewing along an analytic circle

Equip the topological sphere with the inside chart given by a local
homeomorphism of the plane and the usual exterior chart at infinity.
The charts overlap only where the transition is analytic. Genus-zero
uniformization, normalized to fix zero and infinity, then supplies the
two univalent functions in the sewing identity.
-/

open Set Function Filter Topology Metric Surface Thurston Thurston.Sphere
open scoped Manifold ContDiff Thurston.Sphere OnePoint
noncomputable section
namespace Teichmuller.Gardiner

private theorem analytic_reverse_transition (e : OpenPartialHomeomorph ℂ ℂ)
    (an : AnalyticOnNhd ℂ e e.source) : AnalyticOnNhd ℂ e.symm e.target := by
  intro z hz
  have eq : e ∘ e.symm =ᶠ[𝓝 z] id :=
    (e.open_target.eventually_mem hz).mono fun _ h => e.right_inv h
  refine analyticAt_lift (g := e) ?_ (an _ (e.map_target hz)) (analyticAt_id.congr eq.symm) ?_
  · exact (e.open_target.eventually_mem hz).mono fun _ h => e.continuousAt_symm h
  · filter_upwards [eq.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hn
    exact fun he => hn (hw.symm.trans (he.trans eq.self_of_nhds))

private theorem analytic_same_transition {X : Type} [TopologicalSpace X]
    (a : OpenPartialHomeomorph X ℂ) :
    AnalyticOnNhd ℂ (a.symm.trans a) (a.symm.trans a).source := by
  intro w hw
  apply (analyticAt_id (𝕜 := ℂ) (z := w)).congr
  filter_upwards [a.open_target.eventually_mem hw.1] with v hv
  exact (a.right_inv hv).symm

private theorem analytic_uniformizing_coordinate {X : Type} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {h : X ≃ₜ Y}
    (dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) {a : OpenPartialHomeomorph X ℂ}
    (ha : a ∈ atlas ℂ X) {b : OpenPartialHomeomorph Y ℂ} (hb : b ∈ atlas ℂ Y)
    {w : ℂ} (hw : w ∈ a.target) (im : h (a.symm w) ∈ b.source) :
    AnalyticAt ℂ (b ∘ h ∘ a.symm) w := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  let : IsManifold 𝓘(ℂ) 1 Y := IsManifold.of_le (n := ω) le_top
  apply analyticAt_of_eventually_diff
  have hc : ContinuousAt (h ∘ a.symm) w :=
    h.continuous.continuousAt.comp (a.continuousAt_symm hw)
  filter_upwards [a.open_target.eventually_mem hw,
    hc.eventually (b.open_source.eventually_mem im)] with z az bz
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) hb bz).comp z
      ((dh _).comp z (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) ha az)))

private theorem uniformize_two_charts {X : Type} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [CompactSpace X] [SecondCountableTopology X]
    (i : X ≃ₜ Y) (a b : OpenPartialHomeomorph X ℂ)
    (cover : ∀ x, x ∈ a.source ∨ x ∈ b.source)
    (an : AnalyticOnNhd ℂ (b.symm.trans a) (b.symm.trans a).source) :
    ∃ h : X ≃ₜ Y, h (i.symm (∞ : Y)) = (∞ : Y) ∧ h (i.symm ((0:ℂ):Y)) = ((0:ℂ):Y) ∧
      (∀ w ∈ a.target, h (a.symm w) ∈ south.source →
        AnalyticAt ℂ (south ∘ h ∘ a.symm) w) ∧
      (∀ w ∈ b.target, h (b.symm w) ∈ north.source →
        AnalyticAt ℂ (north ∘ h ∘ b.symm) w) := by
  classical
  let : ChartedSpace ℂ X := {
    atlas := {a,b}
    chartAt := fun x => if x ∈ a.source then a else b
    mem_chart_source := fun x => by split <;> grind
    chart_mem_atlas := fun x => by split <;> simp }
  have rev : AnalyticOnNhd ℂ (a.symm.trans b) (a.symm.trans b).source :=
    analytic_reverse_transition (b.symm.trans a) an
  have trans (c d : OpenPartialHomeomorph X ℂ) (hc : c ∈ atlas ℂ X) (hd : d ∈ atlas ℂ X) :
      AnalyticOnNhd ℂ (c.symm.trans d) (c.symm.trans d).source := by
    change c ∈ ({a,b} : Set _) at hc
    change d ∈ ({a,b} : Set _) at hd
    simp only [mem_insert_iff,mem_singleton_iff] at hc hd
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl
    · exact analytic_same_transition _
    · exact rev
    · exact an
    · exact analytic_same_transition _
  let : IsManifold 𝓘(ℂ) ω X := by
    apply isManifold_of_contDiffOn
    intro c d hc hd
    simpa only [mfld_simps] using
      (trans c d hc hd).contDiffOn_of_completeSpace (n := ω)
  obtain ⟨g,dg,_⟩ := External.genus_zero_uniformization (X := X) ⟨i⟩
  let k := i.symm.trans g
  obtain ⟨t,dt,tp,tq,_⟩ := normalize
    (k.injective.ne (OnePoint.infty_ne_coe (0:ℂ)))
    (k.injective.ne (OnePoint.infty_ne_coe (1:ℂ)))
    (k.injective.ne (OnePoint.coe_injective.ne zero_ne_one))
  let h := g.trans t
  have dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h := dt.comp dg
  have ha : a ∈ atlas ℂ X := Or.inl rfl
  have hb : b ∈ atlas ℂ X := Or.inr rfl
  have south_mem : south ∈ atlas ℂ Y := Or.inl rfl
  have north_mem : north ∈ atlas ℂ Y := Or.inr rfl
  exact ⟨h,tp,tq,fun _ hw him => analytic_uniformizing_coordinate dh ha south_mem hw him,
    fun _ hw him => analytic_uniformizing_coordinate dh hb north_mem hw him⟩

private theorem normalized_plane_part (h : Y ≃ₜ Y) (hi : h (∞ : Y) = (∞ : Y)) :
    ∃ H : ℂ ≃ₜ ℂ, ∀ w : ℂ, H w = south (h (w : Y)) := by
  have inv : h.symm (∞ : Y) = (∞ : Y) := h.symm_apply_eq.mpr hi.symm
  let H : ℂ ≃ₜ ℂ := {
    toFun := fun w => south (h (w : Y))
    invFun := fun w => south (h.symm (w : Y))
    left_inv := fun w => by
      change south (h.symm (south.symm (south (h (w : Y))))) = w
      rw [south.left_inv (Beltrami.finite_image hi w),h.symm_apply_apply,south_coe]
    right_inv := fun w => by
      change south (h (south.symm (south (h.symm (w : Y))))) = w
      rw [south.left_inv (Beltrami.finite_image inv w),h.apply_symm_apply,south_coe]
    continuous_toFun := Beltrami.affine_continuous hi
    continuous_invFun := Beltrami.affine_continuous inv }
  exact ⟨H,fun _ => rfl⟩

/-- Sew the closed unit disk to its exterior using a map holomorphic
near the boundary. The inside coordinate is H after the inverse chart,
and the exterior coordinate is H in reciprocal coordinates, including
the point at infinity. Both coordinates are univalent near the indicated
compact sets, since H is a homeomorphism and e is a partial homeomorphism. -/
theorem analytic_sewing (e : OpenPartialHomeomorph ℂ ℂ)
    (sub : closedBall 0 1 ⊆ e.source) (an : AnalyticOnNhd ℂ e (sphere 0 1)) :
    ∃ H : ℂ ≃ₜ ℂ, H 0 = 0 ∧ AnalyticOnNhd ℂ (H ∘ e.symm) (e '' closedBall 0 1) ∧
      AnalyticOnNhd ℂ (fun w : ℂ => (H (w⁻¹))⁻¹) (closedBall 0 1) := by
  let T := {w : ℂ | AnalyticAt ℂ e w}
  let U := ball (0:ℂ) 1 ∪ T
  let K := closedBall (0:ℂ) 1 \ T
  have topen : IsOpen T := isOpen_analyticAt ℂ e
  have uopen : IsOpen U := isOpen_ball.union topen
  have cp : IsCompact K := (isCompact_closedBall _ _).diff topen
  let V := ((OnePoint.some : ℂ → Y) '' K)ᶜ
  have vo : IsOpen V := (cp.image OnePoint.continuous_coe).isClosed.isOpen_compl
  let a := south.trans (e.restrOpen U uopen)
  let b := north.restrOpen V vo
  have inner (w : ℂ) (hw : w ∈ closedBall (0:ℂ) 1) : (w : Y) ∈ a.source := by
    have wu : w ∈ U := (mem_closedBall.mp hw).lt_or_eq.imp mem_ball.mpr
      (fun he => an w (mem_sphere.mpr he))
    refine ⟨?_,?_⟩
    · change (w : Y) ∈ south.source
      rw [south_source]; exact OnePoint.coe_ne_infty _
    · change south (w : Y) ∈ (e.restrOpen U uopen).source
      rw [south_coe]; exact ⟨sub hw,wu⟩
  have outer (w : ℂ) (hw : w ∈ closedBall (0:ℂ) 1) : north.symm w ∈ b.source := by
    refine ⟨north.map_target (show w ∈ north.target from trivial),?_⟩
    rintro ⟨y,⟨hy,hna⟩,he⟩
    by_cases h0 : w = 0
    · rw [h0,north_symm_zero] at he
      exact OnePoint.coe_ne_infty y he
    change (y : Y) = fromNorth w at he
    rw [fromNorth,ite_eq_right h0] at he
    have eq : y = w⁻¹ := OnePoint.coe_injective he
    apply hna
    apply an
    apply mem_sphere_zero_iff_norm.mpr
    refine le_antisymm (mem_closedBall_zero_iff.mp hy) ?_
    rw [eq,norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.mpr h0)).mpr (mem_closedBall_zero_iff.mp hw)
  have cover (x : Y) : x ∈ a.source ∨ x ∈ b.source := by
    induction x using OnePoint.rec with
    | infty =>
      right
      rw [← north_symm_zero]
      exact outer _ (mem_closedBall_self zero_le_one)
    | coe w =>
      by_cases m : w ∈ closedBall (0:ℂ) 1
      · exact Or.inl (inner w m)
      right
      refine ⟨fun h => m ?_,?_⟩
      · rw [OnePoint.coe_injective (show (w : Y) = ((0:ℂ):Y) from h)]
        exact mem_closedBall_self zero_le_one
      · rintro ⟨y,hy,h⟩
        exact m (OnePoint.coe_injective h ▸ hy.1)
  have transition : AnalyticOnNhd ℂ (b.symm.trans a) (b.symm.trans a).source := by
    intro w hw
    have aw : b.symm w ∈ a.source := hw.2
    have bw : b.symm w ∈ b.source := b.map_target hw.1
    have ne : w ≠ 0 := by
      intro eq
      have mn : north.symm w ∈ south.source := aw.1
      rw [eq,north_symm_zero,south_source] at mn
      exact mn rfl
    have nw : b.symm w = ((w⁻¹ : ℂ) : Y) := ite_eq_right ne
    rw [nw] at aw bw
    have wu : w⁻¹ ∈ U := by
      have m : south ((w⁻¹ : ℂ) : Y) ∈ U := aw.2.2
      rwa [south_coe] at m
    have ae : AnalyticAt ℂ e (w⁻¹) := by
      rcases wu with m|m
      · by_contra bad
        exact bw.2 ⟨w⁻¹,⟨ball_subset_closedBall m,bad⟩,rfl⟩
      · exact m
    have ai : AnalyticAt ℂ (fun v : ℂ => v⁻¹) w := analyticAt_id.inv ne
    apply (ae.comp ai).congr
    filter_upwards [isClosed_singleton.isOpen_compl.eventually_mem ne] with v hv
    change e (v⁻¹) = e (south (fromNorth v))
    rw [fromNorth,ite_eq_right (show v ≠ 0 from hv),south_coe]
  obtain ⟨h,hi,hz,ha,hb⟩ := uniformize_two_charts (Homeomorph.refl Y) a b cover transition
  change h (∞ : Y) = (∞ : Y) at hi
  change h ((0:ℂ):Y) = ((0:ℂ):Y) at hz
  obtain ⟨H,app⟩ := normalized_plane_part h hi
  have zero : H 0 = 0 := by rw [app,hz,south_coe]
  refine ⟨H,zero,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    have wa : e w ∈ a.target := by
      have t := a.map_source (inner w hw)
      change e (south (w : Y)) ∈ a.target at t
      rwa [south_coe] at t
    have eq : (H ∘ e.symm) = south ∘ h ∘ a.symm := funext fun v => app (e.symm v)
    rw [eq]
    exact ha _ wa (Beltrami.finite_image hi (e.symm (e w)))
  · have eq : (fun w : ℂ => (H (w⁻¹))⁻¹) = north ∘ h ∘ b.symm := by
      funext w
      change (H (w⁻¹))⁻¹ = north (h (north.symm w))
      by_cases h0 : w = 0
      · rw [h0,inv_zero,zero,inv_zero,north_symm_zero,hi,north_infty]
      · have nw : north.symm w = ((w⁻¹ : ℂ) : Y) := ite_eq_right h0
        rw [nw,app,← north_coe]
        exact congrArg north (south.left_inv (Beltrami.finite_image hi (w⁻¹)))
    rw [eq]
    intro w hw
    have wb : w ∈ b.target := ⟨trivial, (outer w hw).2⟩
    exact hb w wb (fun he => (outer w hw).1 (h.injective (Eq.trans he hz.symm)))

/-- In separate coordinates the sewing identity holds on a neighborhood
of each point of the unit circle. The exterior coordinate B is written
using reciprocals in both source and target. -/
theorem analytic_sewing_coordinates (e : OpenPartialHomeomorph ℂ ℂ)
    (sub : closedBall 0 1 ⊆ e.source) (an : AnalyticOnNhd ℂ e (sphere 0 1)) :
    ∃ A B : ℂ → ℂ, InjOn A e.target ∧ Injective B ∧ A (e 0) = 0 ∧ B 0 = 0 ∧
      AnalyticOnNhd ℂ A (e '' closedBall 0 1) ∧ AnalyticOnNhd ℂ B (closedBall 0 1) ∧
      ∀ x ∈ sphere (0:ℂ) 1, ∀ᶠ w in 𝓝 x, A (e w) = (B (w⁻¹))⁻¹ := by
  obtain ⟨H,zero,inside,outside⟩ := analytic_sewing e sub an
  refine ⟨H ∘ e.symm,fun w => (H (w⁻¹))⁻¹,?_,?_,?_,?_,inside,outside,?_⟩
  · intro x hx y hy eq
    exact e.symm.injOn hx hy (H.injective eq)
  · intro x y eq
    exact inv_injective (H.injective (inv_injective eq))
  · rw [comp_apply,e.left_inv (sub (mem_closedBall_self zero_le_one)),zero]
  · simp only [inv_zero,zero]
  · intro x hx
    filter_upwards [e.open_source.eventually_mem (sub (sphere_subset_closedBall hx))] with w hw
    rw [comp_apply,e.left_inv hw,inv_inv,inv_inv]

end Teichmuller.Gardiner
end
