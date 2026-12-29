/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Separation.SideIntersection

@[expose] public section
open HyperbolicSurface.Representatives Surface.Curves
/-! # A returning lift cannot separate marks on one side -/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Separation
open Pants Surface.Orientation
variable {D J : Set Y} {p q : Y}

private theorem lift_log {T : Type} [TopologicalSpace T] [SimplyConnectedSpace T]
    [LocallyPathConnectedSpace T] (f : T → ℂ) (cf : Continuous f) (nf : ∀ z, f z ≠ 0)
    (x : T) (w : ℂ) (hw : Complex.exp w = f x) :
    ∃ F : ContinuousMap T ℂ, F x = w ∧ ∀ t, Complex.exp (F t) = f t := by
  let g : ContinuousMap T {z : ℂ // z ≠ 0} :=
    ⟨fun t => ⟨f t,nf t⟩,cf.subtype_mk nf⟩
  obtain ⟨F,⟨h,eq⟩,_⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g x w
    (Subtype.ext hw)
  exact ⟨F,h,fun t => congrArg Subtype.val (congrFun eq t)⟩

private theorem same_side_log (hd : Nonempty (D ≃ₜ Circle)) (hp : p ∈ Dᶜ)
    (hq : q ∈ side D p) (F : Y → ℂ) (cf : ∀ z, z ≠ p → ContinuousAt F z)
    (nz : ∀ z, z ≠ p → z ≠ q → F z ≠ 0) :
    ∃ B : ContinuousMap Y ℂ, ∀ z ∈ D, Complex.exp (B z) = F z := by
  have other : ∃ r ∈ Dᶜ, r ∉ side D p := by
    obtain ⟨a,ha,b,hb,h⟩ := separation_of_sphere (Homeomorph.refl _) ∅ D hd (disjoint_empty _)
    by_contra! no
    apply h
    change b ∈ side D a
    rw [← same (no a ha) (mem_connectedComponentIn ha)]
    exact no b hb
  obtain ⟨r,hr,out⟩ := other
  obtain ⟨k,ck,_,ik,ball,bound⟩ := side_disk_chart hd hr
  let K := Metric.closedBall (0:ℂ) 1
  have off (x : K) : k x ∉ side D p := by
    intro h
    rcases (Metric.mem_closedBall.mp x.property).eq_or_lt with e|e
    · exact side_sub _ _ h (bound ▸ mem_image_of_mem k (Metric.mem_sphere.mpr e))
    · have m : k x ∈ side D r := ball ▸ mem_image_of_mem k (Metric.mem_ball.mpr e)
      exact out (by rw [same h m]; exact mem_connectedComponentIn hr)
  have np (x : K) : k x ≠ p := fun e => off x (e.symm ▸ mem_connectedComponentIn hp)
  have nq (x : K) : k x ≠ q := fun e => off x (e.symm ▸ hq)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : ContractibleSpace K := (convex_closedBall (0:ℂ) 1).contractibleSpace
    ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  let : LocallyPathConnectedSpace K :=
    Convex.locallyPathConnectedSpace _ (convex_closedBall (0:ℂ) 1)
  let a : K := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  let j : K → Y := k ∘ Subtype.val
  have cj : Continuous j := ck.comp continuous_subtypeVal
  obtain ⟨L,_,eq⟩ := lift_log (F ∘ j) (continuous_iff_continuousAt.mpr
    (fun x => (cf _ (np x)).comp (f := j) cj.continuousAt)) (fun x => nz _ (np x) (nq x))
    a _ (Complex.exp_log (nz _ (np a) (nq a)))
  obtain ⟨B,eqB⟩ := ContinuousMap.exists_extension'
    (cj.isClosedEmbedding (ik.comp Subtype.val_injective)) L
  refine ⟨B,?_⟩
  rw [← bound]
  rintro _ ⟨z,hz,rfl⟩
  let x : K := ⟨z,Metric.sphere_subset_closedBall hz⟩
  exact (congrArg Complex.exp (congrFun eqB x)).trans (eq x)


theorem no_round_log (e : Y ≃ₜ Y) (eq : e '' J = OnePoint.some '' Metric.sphere (0:ℂ) 1)
    (F : Y → ℂ) (cf : ContinuousOn F J)
    (expF : ∀ z ∈ J, Complex.exp (F z) = south (e z)) : False := by
  let z (t : ℝ) := e.symm ((Circle.exp t : ℂ) : Y)
  have cz : Continuous z := e.symm.continuous.comp
    (OnePoint.continuous_coe.comp (continuous_subtypeVal.comp Circle.exp.continuous))
  have mem (t : ℝ) : z t ∈ J := by
    rw [← e.injective.mem_set_image,eq]
    exact ⟨_,(Circle.exp t).property,(e.apply_symm_apply _).symm⟩
  have ex (t : ℝ) : Complex.exp (F (z t)) = Complex.exp ((t:ℂ)*Complex.I) := by
    rw [expF _ (mem t)]
    unfold z
    rw [e.apply_symm_apply,south_coe,Circle.coe_exp]
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (ex 0)
  have eq' : F ∘ z = fun t : ℝ => (t:ℂ)*Complex.I + n*period := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq (cf.comp_continuous cz mem)
      ((Complex.continuous_ofReal.mul continuous_const).add continuous_const) _ (0:ℝ) hn
    funext t
    exact Subtype.ext ((ex t).trans (exp_shift _ _).symm)
  have a := congrFun eq' (0 + 2*Real.pi)
  have b := congrFun eq' 0
  have ez : z (0 + 2*Real.pi) = z 0 := by unfold z; rw [Circle.periodic_exp]
  simp only [comp_apply] at b
  simp only [comp_apply,ez,b] at a
  have ne : (2:ℂ)*Real.pi*Complex.I ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero
  exact ne (by simpa using (add_right_cancel a).symm)


/-- If an arc returns to a single lift of D, any Jordan curve
carried by D and the arc keeps same-side marked points together.
The covering is used only via its simply connected total space. -/
theorem returning_arc_same_side {T : Type} [TopologicalSpace T] [SimplyConnectedSpace T]
    [LocallyPathConnectedSpace T] {π' : T → Y} (cπ : Continuous π')
    (np : ∀ x, π' x ≠ p) (nq : ∀ x, π' x ≠ q)
    (hd : Nonempty (D ≃ₜ Circle)) (hp : p ∈ Dᶜ) (hq : q ∈ side D p)
    {α : I → Y} (ca : Continuous α) (ia : Injective α)
    (off : ∀ t, α t ∈ D → t = 0 ∨ t = 1)
    {β : I → T} (cb : Continuous β) (proj : ∀ t, π' (β t) = α t)
    {H : Set T} (conn : IsPreconnected H) (ha : β 0 ∈ H) (hb : β 1 ∈ H)
    (sub : π' '' H ⊆ D) (hj : Nonempty (J ≃ₜ Circle)) (inc : J ⊆ D ∪ range α) :
    q ∈ side J p := by
  classical
  have out {z : Y} (h : z ∈ Dᶜ) (n : ∀ x, π' x ≠ z) : z ∈ Jᶜ := by
    intro s
    rcases inc s with m|⟨t,rfl⟩
    · exact h m
    · exact n _ (proj t)
  by_contra sep
  obtain ⟨e,eq,ep,eq'⟩ := round_sphere_poles hj (out hp np) (out (side_sub _ _ hq) nq) sep
  let F : Y → ℂ := south ∘ e
  have src (z) (h : z ≠ p) : e z ∈ south.source := by
    rw [south_source]
    exact fun m => h (e.injective ((show e z = ∞ from m).trans ep.symm))
  have cf (z) (h : z ≠ p) : ContinuousAt F z :=
    (south.continuousAt (src _ h)).comp e.continuous.continuousAt
  have nz (z) (h : z ≠ p) (h' : z ≠ q) : F z ≠ 0 := by
    intro hz
    have hq' : q ≠ p := fun m => sep (m.symm ▸ mem_connectedComponentIn (out hp np))
    apply h'
    apply e.injective
    apply south.injOn (src _ h) (src _ hq')
    rw [eq',south_coe]
    exact hz
  obtain ⟨B,be⟩ := same_side_log hd hp hq F cf nz
  obtain ⟨L,start,ex⟩ := lift_log (F ∘ π') (continuous_iff_continuousAt.mpr
    (fun x => (cf _ (np x)).comp cπ.continuousAt)) (fun x => nz _ (np x) (nq x))
    (β 0) _ (be _ (sub (mem_image_of_mem _ ha)))
  have matchH : EqOn L (B ∘ π') H := by
    refine Complex.isCoveringMap_exp.eqOn_of_comp_eqOn conn L.continuous.continuousOn
      (B.continuous.comp cπ).continuousOn ?_ ha start
    intro z hz
    exact Subtype.ext ((ex z).trans (be _ (sub (mem_image_of_mem _ hz))).symm)
  obtain ⟨G,ge⟩ := ContinuousMap.exists_extension' (ca.isClosedEmbedding ia)
    (⟨L ∘ β,L.continuous.comp cb⟩ : ContinuousMap I ℂ)
  let W := D.piecewise B G
  have wb : EqOn W B D := fun _ h => piecewise_eq_of_mem _ _ _ h
  have wg : EqOn W G (range α) := by
    rintro _ ⟨t,rfl⟩
    by_cases m : α t ∈ D
    · rw [wb m,← proj t,show G (π' (β t)) = L (β t) by rw [proj]; exact congrFun ge t]
      exact (matchH (by rcases off t m with rfl|rfl; exact ha; exact hb)).symm
    · exact piecewise_eq_of_notMem _ _ _ m
  apply no_round_log e eq W
  · exact ((B.continuous.continuousOn.congr wb).union_of_isClosed
      (G.continuous.continuousOn.congr wg) (closed_of_circle hd) (isCompact_range ca).isClosed).mono inc
  · intro z hz
    rcases inc hz with m|⟨t,rfl⟩
    · rw [wb m]; exact be _ m
    · rw [wg (mem_range_self t),show G (α t) = L (β t) from congrFun ge t,ex,comp_apply,proj]
      rfl

end Surface.Separation
end
