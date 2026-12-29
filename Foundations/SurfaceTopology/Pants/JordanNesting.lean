/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Pants.Sides
public import Foundations.SurfaceTopology.Curves.EssentialHomotopy
public import Mathlib.Analysis.SpecificLimits.RCLike

@[expose] public section
/-! # Nesting of disjoint topological circles

A finite-order sphere homeomorphism fixing two points cannot take a
circle separating these points to a disjoint circle. We use only
Jordan separation, the two-component theorem, and connectedness;
no Schoenflies theorem is assumed.
-/
open Set Function Filter Topology Thurston Thurston.Sphere
open scoped OnePoint unitInterval
noncomputable section
namespace Surface.Pants
local instance : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace ℂ Y
variable {C D : Set Y} {p q : Y}

theorem linked_of_circle (hC : Nonempty (C ≃ₜ Circle)) : IsPreconnected C := by
  let := hC.some.symm.pathConnectedSpace
  exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

theorem attached_of_circle (hC : Nonempty (C ≃ₜ Circle)) (hp : p ∈ Cᶜ) :
    (closure (side C p) ∩ C).Nonempty := by
  by_contra e
  have dis : closure (side C p) ⊆ Cᶜ := fun y hy hc => e ⟨y,hy,hc⟩
  have inside : closure (side C p) ⊆ side C p :=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hp)) dis
  have cl : IsClopen (side C p) :=
    ⟨isClosed_of_closure_subset inside,open_side_of_circle hC p⟩
  let z := hC.some.symm 1
  exact side_sub p C (by rw [cl.eq_univ ⟨p,mem_connectedComponentIn hp⟩]; trivial) z.property

/-- A side of the first circle missing the second lies in one side
of the second, together with the first circle itself. -/
theorem outside_of_circle (hC : Nonempty (C ≃ₜ Circle))
    (dis : Disjoint C D) (hp : p ∈ Cᶜ) (avoid : Disjoint (side C p) D) :
    side C p ⊆ side D p ∧ C ⊆ side D p := by
  have miss : closure (side C p) ⊆ Dᶜ := by
    intro z hz hd
    have zid : z ∈ Cᶜ := Set.disjoint_right.mp dis hd
    obtain ⟨w,hw,hp'⟩ := mem_closure_iff.mp hz _ (open_side_of_circle hC z)
      (mem_connectedComponentIn zid)
    exact Set.disjoint_left.mp avoid ((same hw hp') ▸ mem_connectedComponentIn zid) hd
  have sub := isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hp)) miss
  obtain ⟨z,hz,hzc⟩ := attached_of_circle hC hp
  have tail := (linked_of_circle hC).subset_connectedComponentIn hzc
    (show C ⊆ Dᶜ from Set.disjoint_left.mp dis)
  refine ⟨subset_closure.trans sub,?_⟩
  rw [show side D p = side D z from connectedComponentIn_eq (sub hz)]
  exact tail

/-- Disjoint circles separating the same two points have strictly
nested complementary components at either of the points. -/
theorem nested_of_separating (hC : Nonempty (C ≃ₜ Circle))
    (hD : Nonempty (D ≃ₜ Circle)) (dis : Disjoint C D)
    (hpC : p ∈ Cᶜ) (hqC : q ∈ Cᶜ) (hpD : p ∈ Dᶜ) (hqD : q ∈ Dᶜ)
    (noC : q ∉ side C p) (noD : q ∉ side D p) :
    side C p ⊂ side D p ∨ side D p ⊂ side C p := by
  have strict {A B : Set Y} (hA : Nonempty (A ≃ₜ Circle))
      (h : side A p ⊆ side B p ∧ A ⊆ side B p) :
      side A p ⊂ side B p := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨h.1,?_⟩
    intro eq
    let x := hA.some.symm 1
    exact side_sub p A (show x.val ∈ side A p from eq.symm ▸ h.2 x.property) x.property
  by_cases av : Disjoint (side C p) D
  · exact Or.inl (strict hC (outside_of_circle hC dis hpC av))
  obtain ⟨z,hz,hd⟩ := Set.not_disjoint_iff.mp av
  have sub : D ⊆ side C p := by
    have h := (linked_of_circle hD).subset_connectedComponentIn hd
      (show D ⊆ Cᶜ from Set.disjoint_right.mp dis)
    rwa [← connectedComponentIn_eq hz] at h
  have av' : Disjoint (side C q) D := by
    apply Set.disjoint_left.mpr
    intro x xq xd
    exact noC ((same xq (sub xd)) ▸ mem_connectedComponentIn hqC)
  have sub' := (outside_of_circle hC dis hqC av').2
  have av'' : Disjoint (side D p) C := by
    apply Set.disjoint_left.mpr
    intro x xp xc
    exact noD ((same (sub' xc) xp) ▸ mem_connectedComponentIn hqD)
  exact Or.inr (strict hD (outside_of_circle hD dis.symm hpD av''))

/-- A finite cyclic action on a linearly nested pair of sides cannot
strictly move one of them up or down. -/
theorem finite_order_not_nested {X : Type} [TopologicalSpace X]
    (e : X ≃ₜ X) {n : ℕ} (hn : 0 < n) (order : (e : X → X)^[n] = id)
    (B : Set X) : ¬ (B ⊂ e '' B ∨ e '' B ⊂ B) := by
  have strict {U V : Set X} (h : U ⊂ V) : e '' U ⊂ e '' V :=
    (Set.ssubset_iff_subset_ne.mpr ⟨image_mono h.le,fun eq =>
      h.ne (e.injective.image_injective eq)⟩)
  let F (k : ℕ) : Set X := ((e : X → X)^[k]) '' B
  have zero : F 0 = B := by simp [F]
  have next (k : ℕ) : F (k+1) = e '' F k := by
    change (e : X → X)^[k+1] '' B = _
    rw [Function.iterate_succ', Set.image_comp]
  have endpt : F n = B := by simp [F,order]
  intro h
  rcases h with h|h
  · have step (k : ℕ) : F k ⊂ F (k+1) := by
      induction k with
      | zero => simpa [zero,next] using h
      | succ k ih => rw [next (k+1)]; simpa only [← next k] using strict ih
    have h' := (strictMono_nat_of_lt_succ step) hn
    rw [zero,endpt] at h'
    exact lt_irrefl B h'
  · have step (k : ℕ) : F (k+1) ⊂ F k := by
      induction k with
      | zero => simpa [zero,next] using h
      | succ k ih => rw [next (k+1)]; simpa only [← next k] using strict ih
    have h' := (strictAnti_nat_of_succ_lt step) hn
    rw [zero,endpt] at h'
    exact lt_irrefl B h'

/-- A finite-order homeomorphism fixing two points cannot displace a
simple circle separating those points off itself. -/
theorem finite_order_circle_intersects (hC : Nonempty (C ≃ₜ Circle))
    (hp : p ∈ Cᶜ) (hq : q ∈ Cᶜ) (sep : q ∉ side C p)
    (e : Y ≃ₜ Y) (ep : e p = p) (eq : e q = q)
    {n : ℕ} (hn : 0 < n) (order : (e : Y → Y)^[n] = id) :
    ¬ Disjoint C (e '' C) := by
  intro dis
  let D := e '' C
  have hD : Nonempty (D ≃ₜ Circle) := ⟨(e.image C).symm.trans hC.some⟩
  have hpD : p ∈ Dᶜ := by
    rintro ⟨z,hz,h⟩
    exact hp (e.injective (h.trans ep.symm) ▸ hz)
  have hqD : q ∈ Dᶜ := by
    rintro ⟨z,hz,h⟩
    exact hq (e.injective (h.trans eq.symm) ▸ hz)
  have sides : e '' side C p = side D p := by
    rw [e.image_connectedComponentIn hp,e.image_compl,ep]
  have sepD : q ∉ side D p := by
    rw [← sides]
    rintro ⟨z,hz,h⟩
    exact sep (e.injective (h.trans eq.symm) ▸ hz)
  apply finite_order_not_nested e hn order (side C p)
  rw [sides]
  exact nested_of_separating hC hD dis hp hq hpD hqD sep sepD


/-- A loop with a nonzero logarithmic increment separates zero from
infinity. Transport a logarithm from a point far outside the loop
along a path in its complement; equality of the two endpoint lifts
would force zero winding. This direction does not need simplicity. -/
theorem winding_separates (v l : ℝ → ℂ) (cv : Continuous v)
    (cl : Continuous l) (per : Periodic v 1)
    (el : ∀ t, Complex.exp (l t) = v t) (inc : l 1 ≠ l 0) :
    (∞ : Y) ∉ side (range fun t => (v t : Y)) ((0 : ℂ) : Y) := by
  let C : Set Y := range fun t => (v t : Y)
  let U := side C ((0 : ℂ) : Y)
  have nz (t : ℝ) : v t ≠ 0 := el t ▸ Complex.exp_ne_zero (l t)
  have zero : ((0 : ℂ) : Y) ∈ Cᶜ := by
    rintro ⟨t,ht⟩
    exact nz t (OnePoint.coe_injective ht)
  have range_eq : range v = v '' Icc 0 1 := by
    refine Set.Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t,rfl⟩
    obtain ⟨s,hs⟩ := Surface.Curves.covers_I per t
    exact ⟨s,s.property,hs⟩
  have kc : IsCompact (range v) := range_eq ▸ isCompact_Icc.image cv
  have cC : IsCompact C := by
    rw [show C = OnePoint.some '' range v from (range_comp OnePoint.some v)]
    exact kc.image OnePoint.continuous_coe
  obtain ⟨B,bd⟩ := kc.isBounded.exists_norm_le
  intro inf
  have op : IsOpen U := cC.isClosed.isOpen_compl.connectedComponentIn
  let V : Set ℂ := OnePoint.some ⁻¹' U
  have ov : IsOpen V := op.preimage OnePoint.continuous_coe
  have zV : (0:ℂ) ∈ V := mem_connectedComponentIn zero
  have pc : IsPathConnected V :=
    ov.isConnected_iff_isPathConnected.mp
      ⟨⟨0,zV⟩,Thurston.Jordan.delete_infty op isPreconnected_connectedComponentIn⟩
  have tend : Tendsto (fun r : ℝ => ((r:ℂ):Y)) atBot (𝓝 (∞:Y)) := by
    apply OnePoint.tendsto_coe_infty.comp
    rw [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact]
    exact (RCLike.tendsto_ofReal_atBot_cobounded ℂ)
  obtain ⟨r,hr,rv⟩ := ((eventually_lt_atBot (-B)).and
    (tend.eventually (op.mem_nhds inf))).exists
  have path := pc.joinedIn (r:ℂ) rv 0 zV
  let a := path.somePath
  have ca : Continuous a := a.continuous
  have a0 : a 0 = (r:ℂ) := a.source
  have a1 : a 1 = 0 := a.target
  have avoid (s : I) (t : ℝ) : v t ≠ a s := by
    intro e
    have m : (a s : Y) ∈ Cᶜ := side_sub _ _ (path.somePath_mem s)
    exact m ⟨t,congrArg OnePoint.some e⟩
  have slit (t : ℝ) : v t - (r:ℂ) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    have ab := Complex.abs_re_le_norm (v t)
    have h := bd _ (mem_range_self t)
    have h' := (abs_le.mp (ab.trans h)).1
    simp only [Complex.sub_re,Complex.ofReal_re]
    linarith
  let h : ContinuousMap (I × I) {z : ℂ // z ≠ 0} :=
    ⟨fun b => ⟨v (b.2:ℝ) - a b.1,sub_ne_zero.mpr (avoid _ _)⟩,
      ((cv.comp (continuous_subtypeVal.comp continuous_snd)).sub
        (ca.comp continuous_fst)).subtype_mk _⟩
  let g : ContinuousMap I ℂ :=
    ⟨fun t => Complex.log (v (t:ℝ)-(r:ℂ)),
      continuous_iff_continuousAt.mpr (fun t =>
        ((cv.comp continuous_subtypeVal).sub continuous_const).continuousAt.clog (slit t))⟩
  have base (t : I) : h (0,t) = ⟨Complex.exp (g t),Complex.exp_ne_zero _⟩ := by
    apply Subtype.ext
    change v (t:ℝ)-a 0 = Complex.exp (Complex.log (v (t:ℝ)-(r:ℂ)))
    rw [a0,Complex.exp_log (sub_ne_zero.mpr (a0 ▸ avoid 0 _))]
  let F := Complex.isCoveringMap_exp.liftHomotopy h g base
  have lift (b : I × I) : Complex.exp (F b) = (h b).val :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts h g base) b)
  have st (t : I) : F (0,t) = g t := Complex.isCoveringMap_exp.liftHomotopy_zero h g base t
  have v10 : v 1 = v 0 := by simpa using per 0
  have loop : (fun s : I => F (s,0)) = fun s => F (s,1) := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq
      (F.continuous.comp (continuous_id.prodMk continuous_const))
      (F.continuous.comp (continuous_id.prodMk continuous_const)) ?_ 0 ?_
    · funext s
      apply Subtype.ext
      change Complex.exp (F (s,0)) = Complex.exp (F (s,1))
      rw [lift,lift]
      change v 0-a s = v 1-a s
      rw [v10]
    · rw [st,st]
      change Complex.log (v 0-(r:ℂ)) = Complex.log (v 1-(r:ℂ))
      rw [v10]
  have last (t : I) : Complex.exp (F (1,t)) = Complex.exp (l (t:ℝ)) := by
    rw [lift,el]
    change v (t:ℝ)-a 1 = v (t:ℝ)
    rw [a1,sub_zero]
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (last 0)
  have sameLift : (fun t : I => F (1,t)) =
      fun t : I => l (t:ℝ) + (k:ℂ)*(2*Real.pi*Complex.I) := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq
      (F.continuous.comp (continuous_const.prodMk continuous_id))
      ((cl.comp continuous_subtypeVal).add continuous_const) _ 0 hk
    funext t
    apply Subtype.ext
    change Complex.exp (F (1,t)) = Complex.exp (l (t:ℝ)+(k:ℂ)*(2*Real.pi*Complex.I))
    exact (last t).trans (Orientation.exp_shift (l (t:ℝ)) k).symm
  have e := congrFun loop (1:I)
  rw [congrFun sameLift 0,congrFun sameLift 1] at e
  exact inc (add_right_cancel e.symm)

end Surface.Pants
end
