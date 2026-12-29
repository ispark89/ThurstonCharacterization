/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Pants.JordanNesting

@[expose] public section
open Surface.Curves
/-! # Marked sides of freely homotopic circles

Adjoin nearby test marks off the compact track of a homotopy. This
lets the essentiality theorem detect whether two marks are separated,
even when fewer than four points were originally marked.
-/
open Surface Thurston Thurston.Sphere Set Function Filter Topology
open scoped Thurston.Sphere OnePoint unitInterval
noncomputable section
namespace Surface.Annulus
open Pants
variable {P : Set Y} {f g : ℝ → Y} {p q : Y}

private theorem nearby_in_open {U : Set Y} (op : IsOpen U) (hp : p ∈ U) :
    ∃ x ∈ U, x ≠ p := by
  obtain ⟨z,hz⟩ := OnePoint.denseRange_coe.exists_mem_open op ⟨p,hp⟩
  have inf := infinite_of_mem_nhds z ((op.preimage OnePoint.continuous_coe).mem_nhds hz)
  have : U.Infinite := fun h => inf (h.preimage OnePoint.coe_injective.injOn)
  obtain ⟨x,hx,h⟩ := this.exists_notMem_finite (finite_singleton p)
  exact ⟨x,hx,h⟩

theorem _root_.Surface.Curves.Free.same_side (h : Free P f g) (hf : Simple f) (hg : Simple g)
    (hp : p ∈ P) (hq : q ∈ P) (together : q ∈ side (range g) p) :
    q ∈ side (range f) p := by
  by_contra sep
  have offf := hf.disjoint (h.avoid hf.period)
  have offg := hg.disjoint ((h.symm hf.period hg.period).avoid hg.period)
  have pf : p ∈ (range f)ᶜ := disjoint_right.mp offf hp
  have qf : q ∈ (range f)ᶜ := disjoint_right.mp offf hq
  have pg : p ∈ (range g)ᶜ := disjoint_right.mp offg hp
  obtain ⟨ε,sign,H,av,loop,first,last⟩ := h
  let U := side (range g) p ∩ (range H)ᶜ
  have op : IsOpen U := (open_side_of_circle hg.circle p).inter
    (isCompact_range H.continuous).isClosed.isOpen_compl
  have pu : p ∈ U := ⟨mem_connectedComponentIn pg,by rintro ⟨z,rfl⟩; exact av z hp⟩
  have qu : q ∈ U := ⟨together,by rintro ⟨z,rfl⟩; exact av z hq⟩
  obtain ⟨a,⟨au,ap⟩,na⟩ := nearby_in_open (p := p)
    (op.inter (open_side_of_circle hf.circle p)) ⟨pu,mem_connectedComponentIn pf⟩
  obtain ⟨b,⟨bu,bq⟩,nb⟩ := nearby_in_open (p := q)
    (op.inter (open_side_of_circle hf.circle q)) ⟨qu,mem_connectedComponentIn qf⟩
  let Q : Set Y := {p,a,q,b}
  have sub : Q ⊆ U := by
    rintro _ (rfl|rfl|rfl|rfl)
    · exact pu
    · exact au
    · exact qu
    · exact bu
  have fin : Q.Finite := by simp [Q]
  have hom : Free Q f g :=
    ⟨ε,sign,H,fun z hz => (sub hz).2 (mem_range_self z),loop,first,last⟩
  have he : EssentialCurve Q (range f) := by
    refine ⟨hf.circle,hf.disjoint (hom.avoid hf.period),?_⟩
    intro x hx
    by_cases xp : x ∈ side (range f) p
    · rw [← connectedComponentIn_eq xp]
      exact ⟨a,by simp [Q],p,by simp [Q],na,ap,mem_connectedComponentIn pf⟩
    · have xq := two_of_circle hf.circle pf qf hx sep xp
      rw [← connectedComponentIn_eq xq]
      exact ⟨b,by simp [Q],q,by simp [Q],nb,bq,mem_connectedComponentIn qf⟩
  have eg := hom.essential ⟨Homeomorph.refl _⟩ fin hf hg he
  obtain ⟨x,hx,y,hy,nxy⟩ := separation_of_sphere (Homeomorph.refl _) Q (range g) eg.1 eg.2.1
  have all (z : Y) (hz : z ∉ range g) : side (range g) z = side (range g) p := by
    obtain ⟨w,hw,_,_,_,hzw,_⟩ := eg.2.2 z hz
    exact same hzw (sub hw).1
  apply nxy
  change y ∈ side (range g) x
  rw [all x hx,← all y hy]
  exact mem_connectedComponentIn hy

theorem _root_.Surface.Curves.Free.side_iff (h : Free P f g) (hf : Simple f) (hg : Simple g)
    (hp : p ∈ P) (hq : q ∈ P) :
    q ∈ side (range f) p ↔ q ∈ side (range g) p :=
  ⟨(h.symm hf.period hg.period).same_side hg hf hp hq,h.same_side hf hg hp hq⟩

theorem _root_.Surface.Curves.Free.cluster_eq (h : Free P f g) (hf : Simple f) (hg : Simple g)
    (hp : p ∈ P) : cluster P (range f) p = cluster P (range g) p := by
  ext q
  by_cases hq : q ∈ P
  · simp only [cluster,Set.mem_sdiff,h.side_iff hf hg hp hq]
  · simp [cluster,hq]

/-- The outer components together contain all the marked points. -/
structure OuterSides (P C D : Set Y) (p q : Y) : Prop where
  left : p ∈ P
  right : q ∈ P
  apart : Disjoint (side C p) (side D q)
  left_clear : Disjoint (side C p) D
  right_clear : Disjoint (side D q) C
  cover : P ⊆ side C p ∪ side D q

def betweenRegion (C D : Set Y) (p q : Y) := (side C p ∪ side D q)ᶜ

theorem _root_.Surface.Curves.Free.outer_sides (h : Free P f g) (hf : Simple f) (hg : Simple g)
    (fin : P.Finite) (ef : EssentialCurve P (range f))
    (dis : Disjoint (range f) (range g)) :
    ∃ p q, OuterSides P (range f) (range g) p q := by
  have eg := h.essential ⟨Homeomorph.refl _⟩ fin hf hg ef
  obtain ⟨x,hx,y,hy,nxy⟩ := separation_of_sphere (Homeomorph.refl _) P (range f) ef.1 ef.2.1
  have choice : ∃ p ∈ P, Disjoint (side (range f) p) (range g) := by
    suffices ∃ z ∈ (range f)ᶜ, Disjoint (side (range f) z) (range g) by
      obtain ⟨z,hz,hd⟩ := this
      obtain ⟨p,hp,_,_,_,zp,_⟩ := ef.2.2 z hz
      exact ⟨p,hp,by rwa [← show side (range f) z = side (range f) p from connectedComponentIn_eq zp]⟩
    by_cases d : Disjoint (side (range f) x) (range g)
    · exact ⟨x,hx,d⟩
    obtain ⟨u,ux,ug⟩ := not_disjoint_iff.mp d
    have sub := (linked eg).subset_connectedComponentIn ug
      (show range g ⊆ (range f)ᶜ from disjoint_right.mp dis)
    rw [← connectedComponentIn_eq ux] at sub
    exact ⟨y,hy,disjoint_left.mpr fun z zy zg => nxy
      ((show y ∈ side (range f) x by rw [← same zy (sub zg)]; exact mem_connectedComponentIn hy))⟩
  obtain ⟨p,hp,out⟩ := choice
  obtain ⟨q,⟨hq,nq⟩,_⟩ := cluster_size eg hp
  have a := outside ef eg dis (away ef hp) out
  have d : Disjoint (side (range g) p) (side (range g) q) :=
    disjoint_left.mpr fun _ m n => nq ((same n m) ▸ mem_connectedComponentIn (away eg hq))
  refine ⟨p,q,hp,hq,d.mono_left a.1,out,d.symm.mono_right a.2,?_⟩
  intro z hz
  by_cases e : z ∈ side (range f) p
  · exact Or.inl e
  exact Or.inr (two_of_circle eg.1 (away eg hp) (away eg hq) (away eg hz) nq
    (mt (h.side_iff hf hg hp hz).mpr e))

variable {C D : Set Y}

theorem OuterSides.region (h : OuterSides P C D p q)
    (hc : Nonempty (C ≃ₜ Circle)) (hd : Nonempty (D ≃ₜ Circle)) :
    IsClosed (betweenRegion C D p q) ∧ Disjoint (betweenRegion C D p q) P ∧
    C ∪ D ⊆ betweenRegion C D p q ∧ frontier (betweenRegion C D p q) ⊆ C ∪ D := by
  have cl : IsClosed (betweenRegion C D p q) :=
    ((open_side_of_circle hc p).union (open_side_of_circle hd q)).isClosed_compl
  refine ⟨cl,disjoint_left.mpr fun _ hz hp => hz (h.cover hp),?_,?_⟩
  · rintro z (zc|zd) (l|r)
    · exact side_sub _ _ l zc
    · exact disjoint_left.mp h.right_clear r zc
    · exact disjoint_left.mp h.left_clear l zd
    · exact side_sub _ _ r zd
  · rw [frontier_eq_closure_inter_closure,cl.closure_eq,betweenRegion,compl_compl,closure_union]
    rintro z ⟨hz,hz'⟩
    by_contra k
    have aux {A : Set Y} (ha : Nonempty (A ≃ₜ Circle)) {x : Y}
        (out : z ∉ A) (mem : z ∈ closure (side A x)) : z ∈ side A x := by
      obtain ⟨w,hw,hx⟩ := mem_closure_iff.mp mem _ (open_side_of_circle ha z)
        (mem_connectedComponentIn out)
      rw [← same hw hx]
      exact mem_connectedComponentIn out
    exact hz (hz'.imp (aux hc (fun c => k (Or.inl c))) (aux hd (fun d => k (Or.inr d))))

end Surface.Annulus
end
