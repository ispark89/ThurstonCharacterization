/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Foundations.RiemannSurfaces.Perron.PeriodRank
public import Foundations.SurfaceTopology.Epstein.EpsteinReturn
public import Mathlib.LinearAlgebra.FreeModule.PID
@[expose] public section
open Surface Surface.Epstein Set Function Module
noncomputable section
namespace Surface.Epstein.Cut

abbrev H {X : Type} [TopologicalSpace X] (x : X) :=
  Additive (Group.Abelianization (FundamentalGroup X x))

theorem split_coordinates {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (p : A →ₗ[ℤ] B) (w : A →ₗ[ℤ] C) (onto : Surjective p)
    (ker : Bijective (w.comp (LinearMap.ker p).subtype)) :
    Bijective (p.prod w) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    have h : p a = 0 ∧ w a = 0 := Prod.mk.inj ha
    exact congrArg Subtype.val (ker.1 (a₁ := ⟨a,h.1⟩) (a₂ := 0)
      (h.2.trans (map_zero _).symm))
  · rintro ⟨b,c⟩
    obtain ⟨a,rfl⟩ := onto b
    obtain ⟨v,h⟩ := ker.2 (c - w a)
    change w v.val = _ at h
    exact ⟨v.val + a,Prod.ext (show p (v.val+a) = p a by rw [map_add,v.property,zero_add])
      (show w (v.val+a) = c by rw [map_add,h,sub_add_cancel])⟩

theorem remove_pair {B : Type} [AddCommGroup B] {g : ℕ}
    (e : (Fin (2*g) → ℤ) ≃ₗ[ℤ] B × (ℤ × ℤ)) :
    0 < g ∧ Nonempty (B ≃ₗ[ℤ] (Fin (2*(g-1)) → ℤ)) := by
  let i := e.symm.toLinearMap.comp (LinearMap.inl ℤ B (ℤ × ℤ))
  let j := LinearEquiv.ofInjective i (e.symm.injective.comp LinearMap.inl_injective)
  let : Module.Finite ℤ B := Module.Finite.of_injective i
    (e.symm.injective.comp LinearMap.inl_injective)
  let : Module.Free ℤ B := Module.Free.of_equiv j.symm
  have h := e.finrank_eq
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin,finrank_prod,finrank_prod,
      finrank_self] at h
  have a : finrank ℤ B = 2*(g-1) := by omega
  exact ⟨by omega,⟨((finBasis ℤ B).reindex (finCongr a)).equivFun⟩⟩

open Topology Filter
variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]

theorem join_graph [LocallyPathConnectedSpace X] (F : C(X,Y)) {p : E → Y}
    (c : IsCoveringMap p) (x : X) (e : E) (eq : F x = p e) :
    ∀ᶠ z in 𝓝 x, ∀ u ∈ (c.isLocalHomeomorph.localInverseAt e).target, F z = p u →
      JoinedIn {a : X × E | F a.1 = p a.2} (x,e) (z,u) := by
  let l := c.isLocalHomeomorph
  let b := l.localInverseAt e
  have h : x ∈ F ⁻¹' b.source := by
    change F x ∈ b.source
    rw [eq]
    exact l.apply_self_mem_localInverseAt_source
  filter_upwards [((b.open_source.preimage F.continuous).pathComponentIn x).mem_nhds
    (JoinedIn.refl h)] with z hz
  intro u hu r
  obtain ⟨a,ha⟩ := hz
  let k : Path (x,e) (z,u) :=
    { toFun := fun t => (a t,b (F (a t)))
      continuous_toFun := a.continuous.prodMk (b.continuousOn.comp_continuous
        (F.continuous.comp a.continuous) ha)
      source' := by simp [eq,b]
      target' := by
        simp only [Path.target,r,Prod.mk.injEq,true_and]
        exact (congrArg b (congrFun (l.localInverseAt_symm e).symm u)).trans (b.right_inv hu) }
  exact ⟨k,fun t => (l.apply_localInverseAt_of_mem (ha t)).symm⟩

theorem graph_reach [LocallyPathConnectedSpace X] [PreconnectedSpace E]
    {A : Set X} (F : C(X,Y)) (closed : IsClosedMap (A.domRestrict F))
    (fib : ∀ y, IsConnected (A.domRestrict F ⁻¹' {y})) {p : E → Y}
    (c : IsCoveringMap p) (x : A) (e u : E) (h : F x = p e) (k : F x = p u) :
    JoinedIn {a : X × E | F a.1 = p a.2} (x.val,e) (x.val,u) := by
  let G := {a : X × E | F a.1 = p a.2}
  let R (a : A) (v : E) := JoinedIn G (x.val,e) (a.val,v)
  have loc (a : A) (v : E) (r : F a = p v) :
      ∀ᶠ b : A in 𝓝 a, ∀ᶠ w in 𝓝 v, F b = p w → R a v = R b w := by
    filter_upwards [continuous_subtypeVal.continuousAt.eventually (join_graph F c a v r)] with b hb
    filter_upwards [(c.isLocalHomeomorph.localInverseAt v).open_target.mem_nhds c.isLocalHomeomorph.self_mem_localInverseAt_target] with w hw
    have hw := hb w hw
    exact fun t => propext ⟨fun j => j.trans (hw t),fun j => j.trans (hw t).symm⟩
  choose s hs using fun v => (fib (p v)).nonempty
  have same (v) (a b : A) (ha : F a = p v) (hb : F b = p v) : R a v = R b v := by
    apply (fib (p v)).2.induction₂ (fun i j => R i v = R j v) _ (fun _ _ _ _ _ _ => Eq.trans)
      (fun _ _ _ _ => Eq.symm) ha hb
    intro i hi
    filter_upwards [(loc i v hi).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with j hj hj'
    exact hj.self_of_nhds hj'
  have L (v) : ∀ᶠ w in 𝓝 v, R (s v) v = R (s w) w := by
    let b := c.isLocalHomeomorph.localInverseAt v
    have t := closed.eventually_nhds_fiber (p v)
      (p := fun j => R (s v) v = R j (b (F j))) (by
        intro i hi
        have n : F i = p v := hi
        filter_upwards [(F.continuous.comp continuous_subtypeVal).continuousAt.eventually
          (b.open_source.mem_nhds (show F i ∈ b.source by rw [n]; simp [b])),
          (join_graph F c i v n |> continuous_subtypeVal.continuousAt.eventually)] with j hj lift
        have J := lift (b (F j)) (b.map_source hj) (c.isLocalHomeomorph.apply_localInverseAt_of_mem hj).symm
        exact same v (s v) i (hs v) n |>.trans (by
          exact propext ⟨fun a => a.trans J,fun a => a.trans J.symm⟩))
    filter_upwards [c.continuous.continuousAt.eventually t,b.open_target.mem_nhds
      c.isLocalHomeomorph.self_mem_localInverseAt_target] with w hw hw'
    have a := hw (s w) (hs w)
    have b' : F (s w) = p w := hs w
    rw [b',← congrFun (c.isLocalHomeomorph.localInverseAt_symm v) w,b.right_inv hw'] at a
    exact a
  have a := isPreconnected_univ.induction₂ (fun v w => R (s v) v = R (s w) w)
    (fun v _ => (L v).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) (mem_univ e) (mem_univ u)
  change R x u
  rw [same u x (s u) k (hs u),← a,← same e x (s e) h (hs e)]
  exact JoinedIn.refl h

theorem undo_cast {a b z w : Y} (p : Path.Homotopic.Quotient a b) (h : z = a) (k : w = b) :
    (p.cast h k).cast h.symm k.symm = p := by subst z; subst w; simp

theorem surj_pi [LocallyPathConnectedSpace X] [SimplyConnectedSpace E]
    {A : Set X} (F : C(X,Y)) (closed : IsClosedMap (A.domRestrict F))
    (fib : ∀ y, IsConnected (A.domRestrict F ⁻¹' {y})) {p : E → Y}
    (c : IsCoveringMap p) (onto : Surjective p) (x : A) :
    Surjective (FundamentalGroup.map F x.val) := by
  intro γ
  obtain ⟨v,hv⟩ := onto (F x)
  let e : ↥(p ⁻¹' {F x}) := ⟨v,hv⟩
  let u := c.monodromy γ.asHom e
  obtain ⟨a,h⟩ := graph_reach F closed fib c x v u.val hv.symm
    (show p u.val = F x from u.property).symm
  let b : Path x.val x.val := a.map continuous_fst
  let d : Path v u.val := a.map continuous_snd
  refine ⟨.of (.mk b),?_⟩
  have eq : Path.Homotopic.Quotient.mk d = c.liftPathQuotient γ.asHom e := Subsingleton.elim _ _
  have m := congrArg (fun t => Path.Homotopic.Quotient.map t (⟨p,c.continuous⟩ : C(E,Y))) eq
  dsimp only at m
  rw [c.map_liftPathQuotient] at m
  have n := congrArg (fun t => Path.Homotopic.Quotient.cast t hv.symm
    (show p u.val = F x from u.property).symm) m
  ext
  change Path.Homotopic.Quotient.mk (b.map F.continuous) = γ.asHom
  refine Eq.trans ?_ (n.trans ?_)
  · apply congrArg Path.Homotopic.Quotient.mk
    exact Path.ext (funext h)
  · exact undo_cast _ _ _

def push (F : C(X,Y)) (x : X) : H x →ₗ[ℤ] H (F x) :=
  (MonoidHom.toAdditive (Group.Abelianization.map (FundamentalGroup.map F x))).toIntLinearMap

theorem push_onto (F : C(X,Y)) (x : X) (s : Surjective (FundamentalGroup.map F x)) :
    Surjective (push F x) := by
  intro y
  obtain ⟨a,rfl⟩ := Additive.ofMul.surjective y
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨t,rfl⟩ := s b
  exact ⟨Additive.ofMul (Group.Abelianization.of t),rfl⟩

variable [T2Space X] [ChartedSpace Plane X] (D : Cut X)

theorem collapse_epi [ConnectedSpace D.caps.Space] :
    ∃ F : C(X,D.caps.Space), (∀ x : D.extSet, F x = D.caps.q x) ∧
      (∃ c, ∀ y ∈ D.level mid, F y = c) ∧
      ∀ x : D.extSet, Surjective (push F x.val) := by
  let := D.caps.hausdorff
  let := D.capsChartedSpace
  let : LocallyPathConnectedSpace D.caps.Space := ChartedSpace.locallyPathConnectedSpace Plane _
  let : PathConnectedSpace D.caps.Space := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane _
  obtain ⟨F,r,h⟩ := D.collapse univ isClopen_univ (fun _ => trivial)
    (.inr ⟨fun _ => trivial,PathConnectedSpace.joined _ _⟩)
  have eq : D.extSet.domRestrict F = D.caps.q := funext fun x => r x trivial
  obtain ⟨E,t,s,a,b,p,c,o⟩ := exists_universal D.caps.Space
  exact ⟨F,fun x => r x trivial,h,fun x => push_onto F x.val
    (surj_pi (A := D.extSet) F (eq.symm ▸ D.caps.closed)
      (by rw [eq]; exact D.connected_fiber) c o x)⟩

omit [T2Space X] [ChartedSpace Plane X] in
theorem rank_at [PathConnectedSpace X] {g : ℕ} (gen : HasTopologicalGenus X g) (x : X) :
    Nonempty (H x ≃ₗ[ℤ] (Fin (2*g) → ℤ)) := by
  obtain ⟨y,⟨j⟩⟩ := gen
  let a := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y
  let b : Group.Abelianization (FundamentalGroup X x) ≃*
      Group.Abelianization (FundamentalGroup X y) :=
    { Group.Abelianization.map a.toMonoidHom with
      invFun := Group.Abelianization.map a.symm.toMonoidHom
      left_inv := by
        intro v
        obtain ⟨t,rfl⟩ := QuotientGroup.mk_surjective v
        exact congrArg Group.Abelianization.of (a.symm_apply_apply t)
      right_inv := by
        intro v
        obtain ⟨t,rfl⟩ := QuotientGroup.mk_surjective v
        exact congrArg Group.Abelianization.of (a.apply_symm_apply t) }
  exact ⟨((MulEquiv.toAdditive (b.trans j)).trans (AddEquiv.additiveMultiplicative _)).toIntLinearEquiv⟩

open scoped unitInterval
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

omit [T2Space X] [ChartedSpace Plane X] in
theorem push_constant {x : X} (a : Path x x) (f : C(X,Y))
    (h : ∀ t, f (a t) = f x) :
    push f x (Additive.ofMul (Group.Abelianization.of (.of (.mk a) : FundamentalGroup X x))) = 0 := by
  have e : a.map f.continuous = Path.refl (f x) := Path.ext (funext h)
  have k : FundamentalGroup.map f x (.of (.mk a)) = 1 := by
    ext
    change Path.Homotopic.Quotient.mk (a.map f.continuous) = _
    rw [e]; rfl
  change Group.Abelianization.of (FundamentalGroup.map f x (.of (.mk a))) = 1
  rw [k,map_one]

omit [T2Space X] [ChartedSpace Plane X] in
theorem cross_index_zero {x y : X} (a : Path x y) (b : Path y x)
    (f : C(X,AddCircle (1:ℝ))) (fa : ∀ t, f (a t) = (t.val : AddCircle (1:ℝ)))
    (fb : ∀ t, f (b t) = 0) :
    ∃ w : H x →ₗ[ℤ] ℤ, w (Additive.ofMul (Group.Abelianization.of
      (.of (.mk (a.trans b)) : FundamentalGroup X x))) = 1 ∧
      ∀ r : Path x x, (∀ t, f (r t) = f x) → w (Additive.ofMul (Group.Abelianization.of
        (.of (.mk r) : FundamentalGroup X x))) = 0 := by
  let l := (AddCircle.windingNumberIso (f x)).toMonoidHom.comp (FundamentalGroup.map f x)
  let w := MonoidHom.toAdditive (Group.Abelianization.lift l)
  refine ⟨((AddEquiv.additiveMultiplicative ℤ).toAddMonoidHom.comp w).toIntLinearMap,?_,?_⟩
  swap
  · intro r h
    change AddCircle.windingNumber (.of (.mk (r.map f.continuous))) = 0
    rw [show r.map f.continuous = Path.refl (f x) from Path.ext (funext h)]
    exact congrArg Multiplicative.toAdd (map_one (AddCircle.windingNumberIso (f x)))
  change AddCircle.windingNumber (.of (.mk ((a.trans b).map f.continuous))) = 1
  let g : C(I,ℝ) := ⟨fun t => min (2*t.val) 1,by fun_prop⟩
  have h : ((↑) : ℝ → AddCircle (1:ℝ)) ∘ g = ((a.trans b).map f.continuous) := by
    funext t
    change ((min (2*t.val) 1 : ℝ) : AddCircle (1:ℝ)) = f ((a.trans b) t)
    rw [Path.trans_apply]
    split
    · rw [min_eq_left (by linarith),fa]
    · rw [min_eq_right (by linarith),fb,AddCircle.coe_period]
  have u := AddCircle.windingNumber_eq_div _ g h
  norm_num [g] at u
  rw [Path.map_trans,Path.Homotopic.Quotient.mk_trans]
  exact_mod_cast u

theorem crossing_zero [ConnectedSpace D.caps.Space] (z : Circle)
    (a : Path (D.edge true z) (D.edge false z)) :
    ∃ F : C(X,D.caps.Space), (∀ x : D.extSet, F x = D.caps.q x) ∧
    Surjective (push F (D.edge false z).val) ∧
    ∃ w : H (D.edge false z).val →ₗ[ℤ] ℤ, ∃ t ∈ LinearMap.ker (push F (D.edge false z).val),
      w t = 1 ∧ ∀ r : Path (D.edge false z).val (D.edge false z).val,
        (∀ t, r t ∈ D.extSet) → w (Additive.ofMul (Group.Abelianization.of
        (.of (.mk r) : FundamentalGroup X _))) = 0 := by
  let := D.caps.hausdorff
  let := D.capsChartedSpace
  let r : Path (D.edge false z).val (D.edge true z).val :=
    ⟨⟨fun t => D.b (z,t),by fun_prop⟩,rfl,rfl⟩
  let b := a.map continuous_subtypeVal
  let q : C(D.extSet,D.caps.Space) := ⟨D.caps.q,continuous_quot_mk⟩
  let l := (a.map q.continuous).symm
  obtain ⟨F,h,k⟩ := D.glue q l.toContinuousMap
    (fun v => by rw [Path.coe_toContinuousMap,Path.source]; exact
      (D.cap_eq false v).trans (D.cap_eq false z).symm)
    (fun v => by rw [Path.coe_toContinuousMap,Path.target]; exact
      (D.cap_eq true v).trans (D.cap_eq true z).symm)
  have eq : D.extSet.domRestrict F = D.caps.q := funext h
  obtain ⟨E,t,s,i,j,p,c,o⟩ := exists_universal D.caps.Space
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane _
  refine ⟨F,h,push_onto _ _ (surj_pi (A := D.extSet) F (eq.symm ▸ D.caps.closed)
    (by rw [eq]; exact D.connected_fiber) c o _),?_⟩
  let m : C(I,AddCircle (1:ℝ)) := ⟨fun t => (t.val : AddCircle (1:ℝ)),
    (AddCircle.continuous_mk' _).comp continuous_subtypeVal⟩
  obtain ⟨f,u,v⟩ := D.glue (ContinuousMap.const _ (0:AddCircle (1:ℝ))) m
    (fun _ => by change 0 = ((0:ℝ) : AddCircle (1:ℝ)); simp) (fun _ => (AddCircle.coe_period (1:ℝ)).symm)
  obtain ⟨w,hw,hw0⟩ := cross_index_zero r b f (v z) (fun t => u (a t))
  refine ⟨w,_,?_,hw,fun r hr => hw0 r (fun t => (u ⟨r t,hr t⟩).trans (u (D.edge false z)).symm)⟩
  have e : r.map F.continuous = (b.map F.continuous).symm := by
    apply Path.ext
    funext t
    exact (k z t).trans (h (a (unitInterval.symm t))).symm
  have zero : FundamentalGroup.map F _ (.of (.mk (r.trans b))) = 1 := by
    ext
    change Path.Homotopic.Quotient.mk ((r.trans b).map F.continuous) = _
    rw [Path.map_trans,e]
    exact Quotient.sound (Path.Homotopic.symm_trans _)
  change Group.Abelianization.of (FundamentalGroup.map F _ (.of (.mk (r.trans b)))) = 1
  rw [zero,map_one]

omit [T2Space X] [ChartedSpace Plane X] in
theorem cross_index {x y : X} (a : Path x y) (b : Path y x)
    (f : C(X,AddCircle (1:ℝ))) (fa : ∀ t, f (a t) = (t.val : AddCircle (1:ℝ)))
    (fb : ∀ t, f (b t) = 0) :
    ∃ w : H x →ₗ[ℤ] ℤ, w (Additive.ofMul (Group.Abelianization.of
      (.of (.mk (a.trans b)) : FundamentalGroup X x))) = 1 := by
  obtain ⟨w,h,_⟩ := cross_index_zero a b f fa fb
  exact ⟨w,h⟩

theorem crossing [ConnectedSpace D.caps.Space] (z : Circle)
    (a : Path (D.edge true z) (D.edge false z)) :
    ∃ F : C(X,D.caps.Space), (∀ x : D.extSet, F x = D.caps.q x) ∧
    Surjective (push F (D.edge false z).val) ∧
    ∃ w : H (D.edge false z).val →ₗ[ℤ] ℤ, ∃ t ∈ LinearMap.ker (push F (D.edge false z).val),
      w t = 1 := by
  obtain ⟨F,h,s,w,t,k,e,_⟩ := D.crossing_zero z a
  exact ⟨F,h,s,w,t,k,e⟩

theorem genus_lt [ConnectedSpace X] [ConnectedSpace D.caps.Space] {g h : ℕ}
    (gen : HasTopologicalGenus X g) (cap : HasTopologicalGenus D.caps.Space h)
    {z : Circle} (a : Path (D.edge true z) (D.edge false z)) : h < g := by
  let := D.caps.hausdorff
  let := D.capsChartedSpace
  let : LocallyPathConnectedSpace D.caps.Space := ChartedSpace.locallyPathConnectedSpace Plane _
  let : PathConnectedSpace D.caps.Space := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane _
  let : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let x := (D.edge false z).val
  obtain ⟨F,_,s,w,t,ht,k⟩ := D.crossing z a
  obtain ⟨u⟩ := rank_at gen x
  obtain ⟨v⟩ := rank_at cap (F x)
  let p := push F x
  have e : p t = 0 := ht
  let m := ((v.toLinearMap.comp p).prod w).comp u.symm.toLinearMap
  have onto : Surjective m := by
    rintro ⟨y,n⟩
    obtain ⟨b,rfl⟩ := v.surjective y
    obtain ⟨c,rfl⟩ := s b
    refine ⟨u (c + (n - w c) • t),?_⟩
    change (v (p (u.symm _)), w (u.symm _)) = (v (p c),n)
    rw [u.symm_apply_apply]; simp [e,k]
  have r := LinearMap.finrank_le_finrank_of_surjective onto
  rw [finrank_prod,finrank_self,finrank_fintype_fun_eq_card,finrank_fintype_fun_eq_card,
    Fintype.card_fin,Fintype.card_fin] at r
  omega

omit [T2Space X] [ChartedSpace Plane X] in
theorem genus_of_kernel_pair [PathConnectedSpace X] {g : ℕ}
    (gen : HasTopologicalGenus X g) (x : X) (F : C(X,D.caps.Space))
    (s : Surjective (push F x)) (w : H x →ₗ[ℤ] ℤ × ℤ)
    (k : Bijective (w.comp (LinearMap.ker (push F x)).subtype)) :
    0 < g ∧ HasTopologicalGenus D.caps.Space (g-1) := by
  obtain ⟨u⟩ := rank_at gen x
  obtain ⟨p,⟨v⟩⟩ := remove_pair (u.symm.trans (LinearEquiv.ofBijective _
    (split_coordinates _ w s k)))
  exact ⟨p,F x,⟨AddEquiv.toMultiplicativeRight v.toAddEquiv⟩⟩

theorem sphere_of_genus_one_cut [ConnectedSpace X] [CompactSpace X]
    [ConnectedSpace D.caps.Space] (gen : HasTopologicalGenus X 1)
    (cap : ∃ h, HasTopologicalGenus D.caps.Space h)
    {z : Circle} (a : Path (D.edge true z) (D.edge false z)) :
    Nonempty (D.caps.Space ≃ₜ OnePoint ℂ) := by
  obtain ⟨h,ch⟩ := cap
  have l := D.genus_lt gen ch a
  have e : h = 0 := by omega
  subst h
  let := D.caps.hausdorff
  let := D.capsChartedSpace
  let : CompactSpace D.extSet := isCompact_iff_compactSpace.mp D.closed_ext.isCompact
  let : CompactSpace D.caps.Space := inferInstanceAs (CompactSpace (Quotient D.caps.rel))
  exact Uniformization.Perron.sphere_of_genus_zero ch
end Surface.Epstein.Cut
