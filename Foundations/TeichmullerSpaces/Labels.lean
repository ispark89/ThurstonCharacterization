/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.MarkedActions

@[expose] public section
open Teichmuller.Extremal
/-! # The labelled quotient and its local coordinates -/
open Surface Thurston Thurston.Sphere Set Function Filter Topology
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Surface
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

namespace Labels
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted

def Match (M N : MarkedRiemannSurface S P) : Prop :=
  ∃ e : M.X ≃ₜ N.X, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm ∧ ∀ p ∈ P, e (M.f p) = N.f p

variable {M N L : MarkedRiemannSurface S P}

theorem Match.of_eq (eq : TeichmullerSpace.mk M = TeichmullerSpace.mk N) :
    Match M N := by
  obtain ⟨e,he,hi,H,_⟩ := TeichmullerSpace.mk_eq_mk.mp eq
  refine ⟨e,he,hi,?_⟩
  intro p hp
  exact (H.eq_fst 1 hp).symm.trans (H.apply_one p)

theorem Match.symm (m : Match M N) : Match N M := by
  obtain ⟨e,he,hi,fix⟩ := m
  exact ⟨e.symm,hi,he,fun p hp => e.symm_apply_eq.mpr (fix p hp).symm⟩

theorem Match.trans (m : Match M N) (n : Match N L) : Match M L := by
  obtain ⟨e,he,hi,fix⟩ := m
  obtain ⟨f,hf,hj,same⟩ := n
  exact ⟨e.trans f,hf.comp he,hi.comp hj,fun p hp => (congrArg f (fix p hp)).trans (same p hp)⟩

theorem of_rel (rel : LabelRel P (TeichmullerSpace.mk M) (TeichmullerSpace.mk N)) :
    Match M N := by
  obtain ⟨U,V,h,k,m⟩ := rel
  exact ((Match.of_eq h.symm).trans m).trans (Match.of_eq k)

theorem relation {x y : TeichmullerSpace S P}
    (h : Quot.mk (LabelRel P) x = Quot.mk (LabelRel P) y) : LabelRel P x y := by
  let pred (v : TeichmullerSpace S P) := LabelRel P x v
  have well : ∀ a b, LabelRel P a b → pred a = pred b := by
    rintro _ _ ⟨U,V,rfl,rfl,m⟩
    have d : Match U V := m
    apply propext
    constructor
    · rintro ⟨A,B,rfl,hb,n⟩
      exact ⟨A,V,rfl,rfl,((show Match A B from n).trans (Match.of_eq hb)).trans d⟩
    · rintro ⟨A,B,rfl,hb,n⟩
      exact ⟨A,U,rfl,rfl,((show Match A B from n).trans (Match.of_eq hb)).trans d.symm⟩
  have eq : pred x = pred y := congrArg (Quot.lift pred well) h
  apply eq.mp
  obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) x
  exact ⟨M,M,rfl,rfl,Match.of_eq rfl⟩

theorem fiber (F : ThurstonMap S) (x y : TeichmullerSpace S F.P)
    (eq : proj F x = proj F y) : ∃ a : PureMark F.P, a.act x = y := by
  obtain ⟨u,hu,rfl⟩ := sphere_representative F x
  obtain ⟨v,hv,rfl⟩ := sphere_representative F y
  obtain ⟨e,he,hi,h⟩ := of_rel (M := hu.marked F.P) (N := hv.marked F.P) (relation eq)
  change Y ≃ₜ Y at e
  have pos : PositiveMarking (u.trans e) := positive_of_biholomorph (hu.marked F.P) e he hi
  let a : PureMark F.P :=
    ⟨v.trans (u.trans e).symm,(Positive.of_marking hv).trans (Positive.of_marking pos).symm,
      fun p hp => (u.trans e).symm_apply_eq.mpr (h p hp).symm⟩
  refine ⟨a,TeichmullerSpace.mk_eq_mk.mpr ?_⟩
  change TeichEquivalent (MarkingTransport.rebase a.a a.pos.pull F.P (hu.marked F.P))
    (hv.marked F.P)
  refine ⟨e,he,hi,?_⟩
  change SurfaceIsotopicRel ((a.a.trans u).trans e).toContinuousMap v.toContinuousMap F.P
  have ha : (a.a.trans u).trans e = v := by
    ext p
    exact (u.trans e).apply_symm_apply (v p)
  rw [ha]
  exact ⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => v.isHomeomorph⟩

variable (F : ThurstonMap S)
local instance metric : MetricSpace (TeichmullerSpace S F.P) := teichMetric F
local instance charts : ChartedSpace (LabelSpace F) (TeichmullerSpace S F.P) := teichAtlas F

abbrev Index (F : ThurstonMap S) := Fin (F.P.ncard - 3)

structure OrderSpec where
  a : F.P
  b : F.P
  c : F.P
  l : Index F ↪ F.P
  ab : a ≠ b
  bc : b ≠ c
  ac : a ≠ c
  rest : range l = ({a,b,c} : Set F.P)ᶜ
  repr : ∀ x y : TeichmullerSpace S F.P, y ∈ (chartAt (LabelSpace F) x).source →
    ∃ (m : S ≃ₜ Y) (hm : PositiveMarking m), y = TeichmullerSpace.mk (hm.marked F.P) ∧
      m a = ((0 : ℂ) : Y) ∧ m b = ((1 : ℂ) : Y) ∧ m c = ∞ ∧
        ∀ i, m (l i) = (((chartAt (LabelSpace F) x) y i : ℂ) : Y)

theorem order_exists (hp : 3 ≤ F.P.ncard) : Nonempty (OrderSpec F) := by
  obtain ⟨a,b,c,l,ab,bc,ac,rest,rep⟩ := normalized_charts F hp
  exact ⟨⟨a,b,c,l,ab,bc,ac,rest,rep⟩⟩

variable {F} (o : OrderSpec F)

def Realizes (z : LabelSpace F) (x : TeichmullerSpace S F.P) : Prop :=
  ∃ (m : S ≃ₜ Y) (hm : PositiveMarking m), x = TeichmullerSpace.mk (hm.marked F.P) ∧
    m o.a = ((0 : ℂ) : Y) ∧ m o.b = ((1 : ℂ) : Y) ∧ m o.c = ∞ ∧
      ∀ i, m (o.l i) = ((z i : ℂ) : Y)

theorem Realizes.unique {o : OrderSpec F} {z w : LabelSpace F}
    {x y : TeichmullerSpace S F.P} (h : Realizes o z x) (k : Realizes o w y)
    (same : proj F x = proj F y) : z = w := by
  obtain ⟨m,hm,rfl,a,b,c,d⟩ := h
  obtain ⟨n,hn,rfl,u,v,s,t⟩ := k
  obtain ⟨e,he,_,fix⟩ := of_rel (M := hm.marked F.P) (N := hn.marked F.P) (relation same)
  change Y ≃ₜ Y at e
  change ∀ p ∈ F.P, e (m p) = n p at fix
  have inj := m.injective.comp (Subtype.val_injective (p := (· ∈ F.P)))
  have id := fixes_three he (inj.ne o.ab) (inj.ne o.ac) (inj.ne o.bc)
    ((fix _ o.a.property).trans (u.trans a.symm))
    ((fix _ o.b.property).trans (v.trans b.symm))
    ((fix _ o.c.property).trans (s.trans c.symm))
  funext i
  apply OnePoint.coe_injective
  exact (d i).symm.trans ((id _).symm.trans ((fix _ (o.l i).property).trans (t i)))

theorem Realizes.same {o : OrderSpec F} {z : LabelSpace F}
    {x y : TeichmullerSpace S F.P} (h : Realizes o z x) (k : Realizes o z y) :
    proj F x = proj F y := by
  obtain ⟨m,hm,rfl,a,b,c,d⟩ := h
  obtain ⟨n,hn,rfl,u,v,s,t⟩ := k
  refine Quot.sound (r := SameLabels F) ⟨hm.marked F.P,hn.marked F.P,rfl,rfl,
    Homeomorph.refl Y,mdifferentiable_id,mdifferentiable_id,?_⟩
  intro p hp
  change m p = n p
  have aux (i : F.P) : m i = n i := by
    by_cases h : i ∈ ({o.a,o.b,o.c} : Set F.P)
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl|rfl|rfl
      · exact a.trans u.symm
      · exact b.trans v.symm
      · exact c.trans s.symm
    obtain ⟨j,rfl⟩ := (show i ∈ range o.l by rw [o.rest]; exact h)
    exact (d j).trans (t j).symm
  exact aux ⟨p,hp⟩

theorem local_inj (F : ThurstonMap S) (x : TeichmullerSpace S F.P) :
    ∃ U ∈ 𝓝 x, Set.InjOn (proj F) U := by
  by_cases hp : 3 ≤ F.P.ncard
  · obtain ⟨o⟩ := order_exists F hp
    let e := chartAt (LabelSpace F) x
    refine ⟨e.source,e.open_source.mem_nhds (mem_chart_source _ _),?_⟩
    intro y hy z hz eq
    apply e.injOn hy hz
    exact Realizes.unique (o := o) (z := e y) (w := e z) (o.repr x y hy) (o.repr x z hz) eq
  · let := three_points_rigid F (by omega)
    exact ⟨univ,univ_mem,fun _ _ _ _ _ => Subsingleton.elim _ _⟩

end Labels
end Surface
end
