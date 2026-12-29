/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.CoverAlternative
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.GroupTheory.Perm.Fin
@[expose] public section
open Set Function Topology Filter Surface Thurston Surface.Curves Surface.Epstein
noncomputable section
namespace Uniformization.Perron

variable {X : Type} [TopologicalSpace X]

set_option backward.isDefEq.respectTransparency.types false in
theorem double_section [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (gen : HasTopologicalGenus X 0) {E : Type} [TopologicalSpace E]
    {p : E → X} (cov : IsCoveringMap p) (two : ∀ a, Nonempty (↥(p ⁻¹' {a}) ≃ ZMod 2)) :
    ∃ s : C(X,E), p ∘ s = id := by
  classical
  obtain ⟨a,⟨j⟩⟩ := gen
  obtain ⟨i⟩ := two a
  let A := ↥(p ⁻¹' {a})
  let e : A := i.symm 0
  have sz : Nat.card (Equiv.Perm A) = 2 := by
    let := Fintype.ofEquiv (ZMod 2) i.symm
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_congr i,ZMod.card]
    rfl
  let := isCyclic_of_prime_card sz
  let : CommGroup (Equiv.Perm A) := IsCyclic.commGroup
  have tr (γ : FundamentalGroup X a) : cov.monodromyPerm a γ = 1 := by
    have u : Group.Abelianization.of γ = 1 := by
      apply j.injective
      apply Multiplicative.toAdd.injective
      funext x
      exact Fin.elim0 x
    rw [← Group.Abelianization.lift_apply_of (cov.monodromyPerm a) γ,u,map_one]
  have le : (FundamentalGroup.map (ContinuousMap.id X) a).range ≤
      (FundamentalGroup.mapOfEq ⟨p,cov.continuous⟩ e.property).range := by
    intro γ _
    have h := tr γ
    refine ⟨.of ((cov.liftPathQuotient γ.asHom e).cast rfl congr(($h.symm e).val)), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.map_cast,
      IsCoveringMap.map_liftPathQuotient]
    aesop
  obtain ⟨s,⟨_,b⟩,_⟩ := cov.existsUnique_continuousMap_lifts_of_range_le
    (f := ContinuousMap.id X) (a₀ := a) (e₀ := e.val) e.property le
  exact ⟨s,b⟩

open Phases
section
variable (V : X → Set X) (d : X → X → ZMod 2)
variable (op : ∀ x, IsOpen (V x))
  (compat : ∀ x y z, z ∈ V x → z ∈ V y →
    ∀ᶠ t in 𝓝 z, d x t - d y t = d x z - d y z)
include op compat in
theorem section_zero (g : HasTopologicalGenus X 0) [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (mem : ∀ x, x ∈ V x) : ∃ q : X → ZMod 2, ∀ x z, z ∈ V x →
      ∀ᶠ t in 𝓝 z, q t - d x t = q z - d x z := by
  have two (a : X) : Nonempty (↥(proj V d ⁻¹' {a}) ≃ ZMod 2) := by
    refine ⟨⟨fun x => x.val.val,fun t => ⟨⟨a,t⟩,rfl⟩,?_,fun _ => rfl⟩⟩
    rintro ⟨⟨x,t⟩,m⟩
    change x = a at m
    subst x
    rfl
  obtain ⟨s,pr⟩ := double_section g (covering V d op compat mem) two
  have eq (z) : (s z).pt = z := congrFun pr z
  refine ⟨fun z => (s z).val, fun x z m => ?_⟩
  have h := open_sheet V d op compat x {(s z).val - d x z}
  filter_upwards [s.continuous.continuousAt.preimage_mem_nhds
    (h.mem_nhds (x:=s z) ⟨by rwa [eq], by rw [eq]; rfl⟩)] with t k
  change (s t).pt ∈ V x ∧ (s t).val - d x (s t).pt = _ at k
  rw [eq] at k
  exact k.2
end
/-- Local side labels with locally constant relative signs glue on the
complement, up to one locally constant translation in each chart. -/
theorem glue_zero {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (g : HasTopologicalGenus X 0)
    [LocallyPathConnectedSpace X] {C : Set X} (cl : IsClosed C) (den : Dense Cᶜ)
    (V : X → Set X) (op : ∀ x, IsOpen (V x)) (mem : ∀ x, x ∈ V x)
    (f : X → X → ZMod 2) (loc : ∀ x z, z ∈ V x → z ∉ C → ∀ᶠ t in 𝓝 z, f x t = f x z)
    (diff : ∀ x y z, z ∈ V x → z ∈ V y → ∃ a, ∀ᶠ t in 𝓝 z, t ∉ C → f x t - f y t = a) :
    ∃ F : X → ZMod 2, (∀ z, z ∉ C → ∀ᶠ t in 𝓝 z, F t = F z) ∧
      ∀ x z, z ∈ V x → ∃ a, ∀ᶠ t in 𝓝 z, t ∉ C → f x t - F t = a := by
  classical
  have adj (x z : X) : ∃ a, z ∈ V x → ∀ᶠ t in 𝓝 z, t ∉ C → f x t - f z t = a := by
    by_cases h : z ∈ V x
    · obtain ⟨a,ha⟩ := diff x z z h (mem z)
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun m => (h m).elim⟩
  choose d hd using adj
  have cmp (x y z : X) (h : z ∈ V x) (k : z ∈ V y) (a : ZMod 2)
      (l : ∀ᶠ t in 𝓝 z, t ∉ C → f x t - f y t = a) : d x z - d y z = a := by
    obtain ⟨t,n,r,s,u⟩ := den.inter_nhds_nonempty
      ((hd x z h).and ((hd y z k).and l))
    rw [← r n,← s n,← u n]
    abel
  have compat (x y z : X) (h : z ∈ V x) (k : z ∈ V y) :
      ∀ᶠ t in 𝓝 z, d x t - d y t = d x z - d y z := by
    obtain ⟨a,l⟩ := diff x y z h k
    rw [cmp x y z h k a l]
    filter_upwards [(op x).mem_nhds h,(op y).mem_nhds k,l.eventually_nhds] with t m n e
    exact cmp x y t m n a e
  obtain ⟨q,hq⟩ := section_zero V d op compat g mem
  let F (z) := f z z + q z
  have agree (x z : X) (m : z ∈ V x) : ∃ a, ∀ᶠ t in 𝓝 z, t ∉ C → f x t - F t = a := by
    refine ⟨-(q z - d x z),?_⟩
    filter_upwards [(op x).mem_nhds m,hq x z m] with t n l
    intro o
    unfold F
    rw [← l,← (hd x t n).self_of_nhds o]
    abel
  refine ⟨F,fun z n => ?_,agree⟩
  obtain ⟨a,l⟩ := agree z z (mem z)
  filter_upwards [cl.isOpen_compl.mem_nhds n,loc z z (mem z) n,l] with t o m h
  have e := h o
  rw [m] at e
  exact sub_right_inj.mp (e.trans (l.self_of_nhds n).symm)

variable {S : Type} [TopologicalSpace S]
private theorem const_label {A : Set S} (c : IsPreconnected A) {f : S → ZMod 2}
    (loc : ∀ z ∈ A, ∀ᶠ t in 𝓝 z, f t = f z) {x y : S} (hx : x ∈ A) (hy : y ∈ A) :
    f x = f y :=
  c.induction₂ (fun u v => f u = f v)
    (fun _ hz => ((loc _ hz).mono fun _ e => e.symm).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hx hy
theorem genus_zero_separates [ConnectedSpace S] (g : HasTopologicalGenus S 0) [T2Space S] [ChartedSpace Plane S]
    {C : Set S} (h : Jordan C) (l : LocalSides C) : ¬ IsPreconnected Cᶜ := by
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace Plane S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have cl := (isCompact_iff_compactSpace.mpr h.some.symm.compactSpace).isClosed
  choose V f o m L using phase_at l cl
  have den : Dense Cᶜ := by
    intro z
    by_cases n : z ∈ C
    · apply mem_closure_iff.mpr
      intro W op k
      obtain ⟨t,ht,r,_⟩ := (L z).changes z (m z) n W (op.mem_nhds k) 0
      exact ⟨t,ht,r⟩
    exact subset_closure n
  obtain ⟨F,c,k⟩ := glue_zero g cl den V o m f (fun x => (L x).const)
    (fun x y z a b => (L x).diff (L y) l ((o _).mem_nhds a) ((o _).mem_nhds b))
  intro conn
  let z := h.some.symm 1
  obtain ⟨a,u⟩ := k z.val z.val (m _)
  obtain ⟨W,s,p,w⟩ := eventually_nhds_iff.mp u
  obtain ⟨i,mi,ni,ei⟩ := (L z.val).changes _ (m _) z.property W (p.mem_nhds w) 0
  obtain ⟨j,mj,nj,ej⟩ := (L z.val).changes _ (m _) z.property W (p.mem_nhds w) 1
  have e := (s i mi ni).trans (s j mj nj).symm
  rw [ei,ej,const_label conn c ni nj] at e
  exact zero_ne_one (sub_left_inj.mp e)


theorem sphere_of_genus_zero [T2Space S] [ChartedSpace Plane S]
    [ConnectedSpace S] [CompactSpace S] (g : HasTopologicalGenus S 0) :
    Nonempty (S ≃ₜ OnePoint ℂ) := by
  by_contra n
  obtain ⟨T,j,c⟩ := nonseparating_of_not_sphere n
  exact genus_zero_separates g j j.sides c.isPreconnected
end Uniformization.Perron
