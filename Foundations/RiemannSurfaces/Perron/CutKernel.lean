/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Topology.Homotopy.Product
public import Foundations.RiemannSurfaces.Perron.EntireCurve
public import Foundations.SurfaceTopology.Epstein.EpsteinBaer
public import Foundations.RiemannSurfaces.Perron.CutGenus
public import Foundations.SurfaceTopology.Epstein.EpsteinExclusion
@[expose] public section
open Surface Surface.Epstein Set Function Module Topology Filter Real
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.Cut
local instance : Fact (0 < (2*π)) := ⟨Real.two_pi_pos⟩
def turnCore (t : I) := Circle.exp (2*π*t.val)
lemma turn_zero : turnCore 0 = 1 := by simp [turnCore]
lemma turn_one : turnCore 1 = 1 := by simp [turnCore,Circle.exp_two_pi]

theorem detector_angle (g : Circle → Circle) (c : Continuous g)
    (hit : ∀ z, g z = Circle.exp π ↔ z = 1)
    (sign : ∀ᶠ z : Circle in 𝓝 1,
      (((g z : ℂ).im < 0 ↔ 0 < z.val.im) ∧ (0 < (g z : ℂ).im ↔ z.val.im < 0))) :
    ∃ v : C(I,ℝ), v 0 = -π ∧ v 1 = π ∧ ∀ t, Circle.exp (v t) = g (turnCore t) := by
  classical
  let h (t : I) := g (turnCore t)
  have ct : Continuous turnCore := by unfold turnCore; fun_prop
  have ch : Continuous (fun t => (h t : ℂ)) := continuous_subtypeVal.comp (c.comp ct)
  have neg : (g 1 : ℂ) = -1 := by rw [(hit 1).mpr rfl,Circle.coe_exp,Complex.exp_pi_mul_I]
  let v (t : I) := if t = 0 then -π else (h t : ℂ).arg
  have z : (h 0 : ℂ) = -1 := by simpa [h,turn_zero] using neg
  have o : (h 1 : ℂ) = -1 := by simpa [h,turn_one] using neg
  have cv : Continuous v := by
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases a : t = 0
    · subst t
      apply (Real.continuous_arccos.comp ch.re).neg.continuousAt.congr_of_eventuallyEq
      filter_upwards [ct.continuousAt.eventually (show ∀ᶠ w in 𝓝 (turnCore 0), _ from
        turn_zero.symm ▸ sign),continuous_subtypeVal.continuousAt.eventually
        (gt_mem_nhds (show (0:I).val < 1/2 by norm_num))] with s hs small
      change v s = -Real.arccos (h s : ℂ).re
      by_cases b : s = 0
      · simp [v,b,z]
      have sp : 0 < s.val := lt_of_le_of_ne s.property.1 (fun e => b (Subtype.ext e.symm))
      have n : (h s : ℂ).im < 0 := hs.1.mpr (by
        rw [turnCore,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
        exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos]))
      simp [v,b,Complex.arg_of_im_neg n]
    by_cases b : t = 1
    · subst t
      apply (Real.continuous_arccos.comp ch.re).continuousAt.congr_of_eventuallyEq
      filter_upwards [ct.continuousAt.eventually (show ∀ᶠ w in 𝓝 (turnCore 1), _ from
        turn_one.symm ▸ sign),continuous_subtypeVal.continuousAt.eventually
        (lt_mem_nhds (show 1/2 < (1:I).val by norm_num)),eventually_ne_nhds a] with s hs big ne
      change v s = Real.arccos (h s : ℂ).re
      by_cases u : s = 1
      · simp [v,u,o]
      have sp : s.val < 1 := lt_of_le_of_ne s.property.2 (fun e => u (Subtype.ext e))
      have n : 0 < (h s : ℂ).im := hs.2.mpr (by
        rw [turnCore,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,← Real.sin_sub_two_pi]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [pi_pos]) (by nlinarith [pi_pos]))
      simp [v,ne,Complex.arg_of_im_pos n]
    have slit : (h t : ℂ) ∈ Complex.slitPlane := by
      by_contra bad
      have eq : (h t : ℂ).arg = π := by
        simp only [Complex.mem_slitPlane_iff,not_or,not_lt,not_not] at bad
        apply Complex.arg_eq_pi_iff.mpr
        exact ⟨bad.1.lt_of_ne (fun e => Circle.coe_ne_zero (h t) (Complex.ext e bad.2)),bad.2⟩
      have u := Circle.exp_arg (h t)
      rw [eq] at u
      obtain ⟨m,r⟩ := Circle.exp_eq_one.mp ((hit _).mp u.symm)
      have A : 0 < t.val := lt_of_le_of_ne t.property.1 (fun e => a (Subtype.ext e.symm))
      have B : t.val < 1 := lt_of_le_of_ne t.property.2 (fun e => b (Subtype.ext e))
      have E : t.val = (m:ℝ) := mul_left_cancel₀ Real.two_pi_pos.ne' (r.trans (mul_comm _ _))
      rw [E] at A B
      have : (0:ℤ) < m := by exact_mod_cast A
      have : m < 1 := by exact_mod_cast B
      omega
    apply ((Complex.continuousAt_arg slit).comp (x := t) ch.continuousAt).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds a] with s hs using ite_eq_right hs
  refine ⟨⟨v,cv⟩,ite_eq_left rfl,show v 1 = π by simp [v,o],?_⟩
  intro t
  change Circle.exp (v t) = h t
  by_cases u : t = 0
  · rw [show v t = -π from ite_eq_left u,u]
    apply Subtype.ext
    rw [z,Circle.coe_exp,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
    simp
  rw [show v t = _ from ite_eq_right u,Circle.exp_arg]

variable {X : Type} [TopologicalSpace X]
theorem rim_angle (f : C(I × I,Circle)) (eq : ∀ s, f (0,s) = f (1,s))
    (v : C(I,ℝ)) (l : v 0 = -π) (r : v 1 = π) (ev : ∀ t, Circle.exp (v t) = f (t,mid)) :
    ∃ u : C(I,ℝ), u 1 - u 0 = 2*π ∧ ∀ t, Circle.exp (u t) = f (t,0) := by
  have : LocallyPathConnectedSpace I := Convex.locallyPathConnectedSpace ℝ (convex_Icc _ _)
  have : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,unitInterval.zero_mem⟩
  obtain ⟨g,⟨g0,h⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    f (0,mid) (v 0) (ev 0)
  have u : (fun t => g (t,mid)) = v := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) v.continuous _ 0 g0
    exact funext fun t => (congrFun h (t,mid)).trans (ev t).symm
  have k : (fun s => g (1,s)) = (fun s => g (0,s)+2*π) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ mid ?_
    · funext s
      simp only [comp_apply,Circle.exp_add,Circle.exp_two_pi,mul_one]
      exact (congrFun h (1,s)).trans ((eq s).symm.trans (congrFun h (0,s)).symm)
    · rw [show g (1,mid) = v 1 from congrFun u 1,g0,l,r]; ring
  exact ⟨⟨fun t => g (t,0),by fun_prop⟩,sub_eq_iff_eq_add.mpr
    ((congrFun k 0).trans (add_comm _ _)),fun t => congrFun h (t,0)⟩

theorem unit_index {x : X} (a : Path x x) (w : C(X,Circle)) (v : C(I,ℝ))
    (diff : v 1 - v 0 = 2*π) (ev : ∀ t, Circle.exp (v t) = w (a t)) :
    ∃ d : H x →ₗ[ℤ] ℤ, d (Additive.ofMul (Group.Abelianization.of
      (.of (.mk a) : FundamentalGroup X x))) = 1 := by
  let f := AddCircle.homeomorphCircle'.symm.toContinuousMap.comp w
  let l := (AddCircle.windingNumberIso (f x)).toMonoidHom.comp (FundamentalGroup.map f x)
  let d := MonoidHom.toAdditive (Group.Abelianization.lift l)
  refine ⟨((AddEquiv.additiveMultiplicative ℤ).toAddMonoidHom.comp d).toIntLinearMap,?_⟩
  change AddCircle.windingNumber (.of (.mk (a.map f.continuous))) = 1
  have u := AddCircle.windingNumber_eq_div (a.map f.continuous) v (by
    funext t
    exact AddCircle.homeomorphCircle'.eq_symm_apply.mpr (ev t))
  rw [diff,div_self Real.two_pi_pos.ne'] at u
  exact_mod_cast u

variable [T2Space X] [ChartedSpace Plane X] [SecondCountableTopology X] [OrientedSurface X]
    (D : Cut X)

theorem rim_primitive (a : Path (D.edge true 1) (D.edge false 1)) :
    ∃ r : Path (D.edge false 1).val (D.edge false 1).val,
    (∀ t, ∃ z, r t = (D.edge false z).val) ∧
    ∃ d : H (D.edge false 1).val →ₗ[ℤ] ℤ, d (Additive.ofMul (Group.Abelianization.of
      (.of (.mk r) : FundamentalGroup X _))) = 1 := by
  have ret : JoinedIn (D.level mid ∪ ∅)ᶜ (D.edge false 1).val (D.edge true 1).val := by
    refine ⟨a.symm.map continuous_subtypeVal,fun t h => ?_⟩
    obtain ⟨z,hz⟩ := (h.resolve_right (fun e => e) : (a.symm t).val ∈ D.level mid)
    change D.b (z,mid) = (a.symm t).val at hz
    have m := (D.at_end z mid).mp (hz.symm ▸ (a.symm t).property)
    rcases m with m|m <;> have := congrArg Subtype.val m <;> norm_num [mid] at this
  obtain ⟨w,j,j1,_,hit,_,sign⟩ := Transport.detector D isClosed_empty (disjoint_empty _) ret
  obtain ⟨v,l,r,ev⟩ := detector_angle (fun z => w (D.b (j z,mid))) (by fun_prop) hit sign
  have ct : Continuous turnCore := by unfold turnCore; fun_prop
  let f : C(I × I,Circle) := ⟨fun p => w (D.b (j (turnCore p.1),p.2)),by fun_prop⟩
  obtain ⟨u,d,e⟩ := rim_angle f (fun t => by simp [f,turn_zero,turn_one]) v l r ev
  let b : Path (D.edge false 1).val (D.edge false 1).val :=
    ⟨⟨fun t => D.b (j (turnCore t),0),by fun_prop⟩,
      by simp [turn_zero,j1,edge],by simp [turn_one,j1,edge]⟩
  exact ⟨b,fun t => ⟨j (turnCore t),rfl⟩,unit_index b w u d e⟩

theorem handle_coordinates [ConnectedSpace D.caps.Space]
    (a : Path (D.edge true 1) (D.edge false 1)) :
    ∃ F : C(X,D.caps.Space), (∀ x : D.extSet, F x = D.caps.q x) ∧
    Surjective (push F (D.edge false 1).val) ∧
    ∃ w : H (D.edge false 1).val →ₗ[ℤ] ℤ × ℤ,
      Surjective (w.comp (LinearMap.ker (push F (D.edge false 1).val)).subtype) := by
  obtain ⟨F,h,s,u,t,k,ut,zero⟩ := D.crossing_zero 1 a
  obtain ⟨r,hr,d,v⟩ := D.rim_primitive a
  let b := Additive.ofMul (Group.Abelianization.of (.of (.mk r) : FundamentalGroup X _))
  have ub : u b = 0 := zero r (by
    intro i
    obtain ⟨z,e⟩ := hr i
    rw [e]; exact (D.edge false z).property)
  have fb : b ∈ LinearMap.ker (push F (D.edge false 1).val) := push_constant r F (by
    intro i
    obtain ⟨z,e⟩ := hr i
    rw [e,h,h,D.cap_eq,D.cap_eq])
  change d b = 1 at v
  refine ⟨F,h,s,u.prod d,?_⟩
  rintro ⟨m,n⟩
  let x := m • t + (n - m*d t) • b
  have hx : x ∈ LinearMap.ker (push F (D.edge false 1).val) :=
    add_mem (Submodule.smul_mem _ _ k) (Submodule.smul_mem _ _ fb)
  refine ⟨⟨x,hx⟩,?_⟩
  change (u x,d x) = (m,n)
  simp [x,ut,ub,v]

theorem genus_one_kernel [ConnectedSpace X] [ConnectedSpace D.caps.Space]
    (gen : HasTopologicalGenus X 1) (a : Path (D.edge true 1) (D.edge false 1)) :
    HasTopologicalGenus D.caps.Space 0 ∧
    ∃ F : C(X,D.caps.Space), (∀ x : D.extSet, F x = D.caps.q x) ∧
      Nonempty (LinearMap.ker (push F (D.edge false 1).val) ≃ₗ[ℤ] ℤ × ℤ) := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane _
  let : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨F,h,s,w,k⟩ := D.handle_coordinates a
  obtain ⟨e⟩ := rank_at gen (D.edge false 1).val
  let i := (e.trans (LinearEquiv.finTwoArrow ℤ ℤ)).toLinearMap.comp
    (LinearMap.ker (push F (D.edge false 1).val)).subtype
  have b := IsNoetherian.injective_of_surjective_of_injective i _
    (((LinearEquiv.finTwoArrow ℤ ℤ).injective.comp e.injective).comp
      (LinearMap.ker _).injective_subtype) k
  exact ⟨(D.genus_of_kernel_pair gen _ F s w ⟨b,k⟩).2,F,h,⟨LinearEquiv.ofBijective _ ⟨b,k⟩⟩⟩

omit [SecondCountableTopology X] [OrientedSurface X] in
theorem exterior_paths (c : IsConnected (D.level mid)ᶜ) : PathConnectedSpace D.extSet := by
  classical
  let r : X → D.extSet := fun x => if h : x ∈ D.extSet then ⟨x,h⟩ else
    let p := invFun D.b x
    D.edge (decide (mid < p.2)) p.1
  have fix (x : D.extSet) : r x = x := by simp [r,x.property]
  have bd (z : Circle) (t : I) : r (D.b (z,t)) = D.edge (decide (mid < t)) z := by
    by_cases h : D.b (z,t) ∈ D.extSet
    · rcases (D.at_end z t).mp h with h|h
      · subst t
        simp [show ¬ mid < (0:I) from not_lt_of_ge mid.property.1]; exact fix (D.edge false z)
      · subst t
        simp [show mid < (1:I) by change (1:ℝ)/2 < 1; norm_num]; exact fix (D.edge true z)
    simp [r,h,leftInverse_invFun D.inj (z,t)]
  have out (x : D.extSet) : x.val ∈ (D.level mid)ᶜ := by
    rintro ⟨z,h⟩
    change D.b (z,mid) = x.val at h
    have m := (D.at_end z mid).mp (h.symm ▸ x.property)
    rcases m with m|m <;> have := congrArg Subtype.val m <;> norm_num [mid] at this
  have cr : ContinuousOn r (D.level mid)ᶜ := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply tendsto_def.mpr
    intro U hu
    have e := D.closed_ext.isClosedMap_subtypeVal.eventually_nhds_fiber
      (p := fun a : D.extSet => r a ∈ U) x (by
        intro a ha
        change a.val = x at ha
        subst x
        rw [fix] at hu
        filter_upwards [hu] with y hy
        rwa [fix])
    have b := D.b.continuous.isClosedMap.eventually_nhds_fiber
      (p := fun a => r (D.b a) ∈ U) x (by
        rintro ⟨z,t⟩ ht
        change D.b (z,t) = x at ht
        subst x
        rw [bd] at hu
        rcases lt_or_gt_of_ne (show mid ≠ t by rintro rfl; exact hx ⟨z,rfl⟩) with l|l
        · simp only [decide_eq_true l] at hu
          filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds l),
            ((D.edge_cont true).comp continuous_fst).continuousAt.preimage_mem_nhds hu] with y h hy
          rw [bd,decide_eq_true h]; exact hy
        · simp only [decide_eq_false (not_lt_of_ge l.le)] at hu
          filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds l),
            ((D.edge_cont false).comp continuous_fst).continuousAt.preimage_mem_nhds hu] with y h hy
          rw [bd,decide_eq_false (not_lt_of_ge h.le)]; exact hy)
    filter_upwards [e,b] with y ey by'
    by_cases h : y ∈ range D.b
    · obtain ⟨z,rfl⟩ := h; exact by' z rfl
    exact ey ⟨y,Or.inl (Or.inl h)⟩ rfl
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane _
  have s : Surjective ((D.level mid)ᶜ.domRestrict r) := fun x => ⟨⟨x.val,out x⟩,fix x⟩
  have : PathConnectedSpace ↥(D.level mid)ᶜ := isPathConnected_iff_pathConnectedSpace.mp
    ((D.closed_level mid).isOpen_compl.isConnected_iff_isPathConnected.mp c)
  exact s.pathConnectedSpace (continuousOn_iff_continuous_domRestrict.mp cr)

variable [ConnectedSpace X] [CompactSpace X]
theorem sphere_caps (gen : HasTopologicalGenus X 1)
    (c : IsConnected (D.level mid)ᶜ) :
    Nonempty (D.caps.Space ≃ₜ OnePoint ℂ) ∧
    ∃ F : C(X,D.caps.Space), (∀ x : D.extSet, F x = D.caps.q x) ∧
      Nonempty (LinearMap.ker (push F (D.edge false 1).val) ≃ₗ[ℤ] ℤ × ℤ) := by
  let := D.exterior_paths c
  let := D.caps.hausdorff
  let := D.capsChartedSpace
  let : CompactSpace D.extSet := isCompact_iff_compactSpace.mp D.closed_ext.isCompact
  let : CompactSpace D.caps.Space := inferInstanceAs (CompactSpace (Quotient D.caps.rel))
  let : ConnectedSpace D.caps.Space := inferInstanceAs (ConnectedSpace (Quotient D.caps.rel))
  obtain ⟨h,k⟩ := D.genus_one_kernel gen (PathConnectedSpace.somePath _ _)
  exact ⟨Uniformization.Perron.sphere_of_genus_zero h,k⟩

open Uniformization.Perron
open scoped Manifold ContDiff Thurston.Sphere
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.analytic MarkedRiemannSurface.hausdorff
theorem plane_or_spherical_cut {P : Set X} (M : MarkedRiemannSurface X P)
    (gen : HasTopologicalGenus X 1) :
    PlaneCovered M.X ∨ ∃ D : Cut X, IsConnected (D.level mid)ᶜ ∧
      Nonempty (D.caps.Space ≃ₜ OnePoint ℂ) ∧
      ∃ F : C(X,D.caps.Space), (∀ x : D.extSet, F x = D.caps.q x) ∧
        Nonempty (LinearMap.ker (push F (D.edge false 1).val) ≃ₗ[ℤ] ℤ × ℤ) := by
  by_cases h : Nonempty (X ≃ₜ OnePoint ℂ)
  · obtain ⟨e,_,d⟩ := sphere_model M (.inl h)
    exact .inl (plane_of_entire_curve M one_pos gen (d.comp coe_hol)
      (x := 0) (y := 1) (fun k => zero_ne_one (OnePoint.coe_injective (e.symm.injective k))))
  obtain ⟨T,j,c⟩ := nonseparating_of_not_sphere h
  have b := j.bicollar
  obtain ⟨D,rfl,_⟩ := Cut.exists_avoiding b isClosed_empty (disjoint_empty _)
  exact .inr ⟨D,c,D.sphere_caps gen c⟩

omit [CompactSpace X] in
theorem capped_rank_bound {g : ℕ} (gen : HasTopologicalGenus X g)
    (c : IsConnected (D.level mid)ᶜ) :
    ∃ F : C(X,D.caps.Space), (∀ x : D.extSet, F x = D.caps.q x) ∧
      finrank ℤ (H (F (D.edge false 1).val)) + 2 ≤ 2*g ∧
      (finrank ℤ (H (F (D.edge false 1).val)) + 2 = 2*g →
        HasTopologicalGenus D.caps.Space (g-1) ∧
        Nonempty (LinearMap.ker (push F (D.edge false 1).val) ≃ₗ[ℤ] ℤ × ℤ)) := by
  let := D.exterior_paths c
  let : ConnectedSpace D.caps.Space := inferInstanceAs (ConnectedSpace (Quotient D.caps.rel))
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane _
  let : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨F,h,s,w,k⟩ := D.handle_coordinates (PathConnectedSpace.somePath _ _)
  let x := (D.edge false 1).val
  obtain ⟨e⟩ := rank_at gen x
  let : Module.Finite ℤ (H x) := Module.Finite.equiv e.symm
  let : Module.Free ℤ (H x) := Module.Free.of_equiv e.symm
  let p := push F x
  let q := w.comp (LinearMap.ker p).subtype
  have rp := p.finrank_range_add_finrank_ker
  have rq := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr s,finrank_top,e.finrank_eq,finrank_fintype_fun_eq_card,
      Fintype.card_fin] at rp
  rw [LinearMap.range_eq_top.mpr k,finrank_top,finrank_prod,finrank_self] at rq
  change finrank ℤ (H (F x)) + finrank ℤ (LinearMap.ker p) = 2*g at rp
  change 1+1+finrank ℤ (LinearMap.ker q) = finrank ℤ (LinearMap.ker p) at rq
  refine ⟨F,h,by change finrank ℤ (H (F x)) + 2 ≤ 2*g; omega,?_⟩
  intro eq
  change finrank ℤ (H (F x)) + 2 = 2*g at eq
  have inj : Injective q := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  exact ⟨(D.genus_of_kernel_pair gen x F s w ⟨inj,k⟩).2,⟨LinearEquiv.ofBijective q ⟨inj,k⟩⟩⟩

open scoped OnePoint
open Thurston

omit [ChartedSpace Plane X] [SecondCountableTopology X] [OrientedSurface X]
  [ConnectedSpace X] [CompactSpace X] in
theorem open_annulus_of_caps (e : D.caps.Space ≃ₜ OnePoint ℂ) :
    Nonempty (↥((range D.b)ᶜ) ≃ₜ Circle × ℝ) := by
  let j (x : ↥((range D.b)ᶜ)) := D.caps.q ⟨x.val,Or.inl (Or.inl x.property)⟩
  have im : range j = {D.cap false,D.cap true}ᶜ := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      have n (i) : j x ≠ D.cap i := by
        intro h
        obtain ⟨z,k⟩ := (D.cap_fiber i).mp h
        exact x.property ⟨_,congrArg Subtype.val k⟩
      exact fun h => h.elim (n false) (n true)
    obtain ⟨x,rfl⟩ := Quotient.exists_rep y
    intro n
    have a : x.val ∉ range D.b := by
      rintro ⟨⟨z,t⟩,h⟩
      have m : D.b (z,t) ∈ D.extSet := h.symm ▸ x.property
      rcases (D.at_end z t).mp m with rfl|rfl
      · exact n (.inl ((D.cap_fiber false).mpr ⟨z,Subtype.ext h⟩))
      · exact n (.inr ((D.cap_fiber true).mpr ⟨z,Subtype.ext h⟩))
    exact ⟨⟨x.val,a⟩,rfl⟩
  obtain ⟨T,_,d⟩ := Sphere.send_to_infty (e (D.cap false))
  let E := e.trans T
  have n : E (D.cap true) ≠ (OnePoint.infty : OnePoint ℂ) := fun h => D.distinct (E.injective (d.trans h.symm))
  obtain ⟨a,ha⟩ := OnePoint.ne_infty_iff_exists.mp n
  let L := Homeomorph.addRight a
  let f := E.symm ∘ (OnePoint.some : ℂ → OnePoint ℂ) ∘ L
  have emb : IsEmbedding f := E.symm.isEmbedding.comp
    (OnePoint.isOpenEmbedding_coe.isEmbedding.comp L.isEmbedding)
  have rg : f '' ({0}ᶜ : Set ℂ) = range j := by
    have q : range f = {D.cap false}ᶜ := by
      unfold f
      rw [range_comp,range_comp,L.surjective.range_eq,image_univ,← OnePoint.compl_infty,
        E.symm.image_compl,image_singleton,← show E (D.cap false) = (OnePoint.infty : OnePoint ℂ) from d,E.symm_apply_apply]
    have k : f 0 = D.cap true := E.symm_apply_eq.mpr (by simpa [L] using ha)
    rw [im,← union_singleton,compl_union,← q,← k]
    ext x
    simp only [mem_image,mem_compl_iff,mem_singleton_iff,mem_inter_iff,mem_range]
    exact ⟨by rintro ⟨z,h,rfl⟩; exact ⟨fun a => h (emb.injective a),⟨_,rfl⟩⟩,
      by rintro ⟨h,⟨z,rfl⟩⟩; exact ⟨z,fun a => h (congrArg f a),rfl⟩⟩
  let g := f ∘ (Subtype.val : ↥(({0} : Set ℂ)ᶜ) → ℂ)
  have r : range g = range j := by rw [range_comp,Subtype.range_val,rg]
  let v : ↥((range D.b)ᶜ) ≃ₜ ↥(({0} : Set ℂ)ᶜ) :=
    D.exterior_embedding.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr r.symm).trans
      (emb.comp IsEmbedding.subtypeVal).toHomeomorph.symm)
  exact ⟨v.trans ((homeomorphUnitSphereProd ℂ).trans
    ((Homeomorph.refl Circle).prodCongr Real.expOrderIso.toHomeomorph.symm))⟩

omit [T2Space X] [ChartedSpace Plane X] [SecondCountableTopology X] [OrientedSurface X]
  [ConnectedSpace X] [CompactSpace X] in
theorem cylinder_group_of_contractible {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] (e : X ≃ₜ Circle × Y) (x : X) :
    Nonempty (FundamentalGroup X x ≃* Multiplicative ℤ) := by
  let A := AddCircle (2*π)
  let E : X ≃ₜ A × Y := e.trans (AddCircle.homeomorphCircle'.symm.prodCongr (Homeomorph.refl Y))
  let f : C(X,A) := ⟨fun y => (E y).1,by fun_prop⟩
  let g : C(X,Y) := ⟨fun y => (E y).2,by fun_prop⟩
  let p := FundamentalGroup.map f x
  have inj : Injective p := by
    have inv (q : Path.Homotopic.Quotient x x) :
        ((_root_.Path.Homotopic.prod (a₁ := f x) (a₂ := f x) (b₁ := g x) (b₂ := g x) (q.map f) (q.map g)).map E.symm.toContinuousMap).cast
          (E.symm_apply_apply x).symm (E.symm_apply_apply x).symm = q := by
      induction q using Path.Homotopic.Quotient.ind with
      | mk a =>
        apply congrArg Path.Homotopic.Quotient.mk
        exact Path.ext (funext fun t => E.symm_apply_apply (a t))
    intro a b h
    have u : a.asHom.map f = b.asHom.map f := congrArg (fun y => y.asHom) h
    have v : a.asHom.map g = b.asHom.map g := Subsingleton.elim _ _
    ext
    exact (inv a.asHom).symm.trans (by rw [u,v]; exact inv b.asHom)
  have onto : Surjective p := by
    intro a
    obtain ⟨q,h⟩ := Path.Homotopic.Quotient.mk_surjective a.asHom
    let b : Path x x := ⟨⟨fun t => E.symm (q t,g x),by fun_prop⟩,
      by simp [f,g],by simp [f,g]⟩
    refine ⟨.of (.mk b),?_⟩
    ext
    change Path.Homotopic.Quotient.mk (b.map f.continuous) = a.asHom
    rw [← h]
    apply congrArg Path.Homotopic.Quotient.mk
    exact Path.ext (funext fun t => congrArg Prod.fst (E.apply_symm_apply (q t,g x)))
  exact ⟨(MulEquiv.ofBijective p ⟨inj,onto⟩).trans (AddCircle.windingNumberIso _)⟩

omit [T2Space X] [ChartedSpace Plane X] [SecondCountableTopology X] [OrientedSurface X]
  [ConnectedSpace X] [CompactSpace X] in
theorem cylinder_group (e : X ≃ₜ Circle × ℝ) (x : X) :
    Nonempty (FundamentalGroup X x ≃* Multiplicative ℤ) :=
  cylinder_group_of_contractible e x

theorem genus_one_exterior (gen : HasTopologicalGenus X 1)
    (c : IsConnected (D.level mid)ᶜ) :
    Nonempty (↥((range D.b)ᶜ) ≃ₜ Circle × ℝ) ∧
    ∀ x : ↥((range D.b)ᶜ), Nonempty (FundamentalGroup _ x ≃* Multiplicative ℤ) := by
  obtain ⟨e⟩ := D.open_annulus_of_caps (D.sphere_caps gen c).1.some
  exact ⟨⟨e⟩,cylinder_group e⟩
end Surface.Epstein.Cut
