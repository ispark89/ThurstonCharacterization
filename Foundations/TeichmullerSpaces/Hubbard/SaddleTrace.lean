/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.LoopCollar

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X]
local notation "D" => horizontalDomain
local notation "F" => horizontalDevelopment

def traceRay (A : Transversal (opposite q)) (T : ℝ) :=
  (fun t => F A (xy t 0)) '' Ico 0 T

def EndsAt (A : Transversal (opposite q)) (T : ℝ) (p : X) : Prop :=
  0 < T ∧ p ∈ singularSet q ∧ (∀ t ∈ Ico 0 T, xy t 0 ∈ D A) ∧
    Tendsto (fun t => F A (xy t 0)) (𝓝[<] T) (𝓝 p)

variable {A B : Transversal (opposite q)} {T S : ℝ} {p w : X}
omit [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X] in
theorem EndsAt.closed (e : EndsAt A T p) : closure (traceRay A T) = insert p (traceRay A T) := by
  have tp := e.1
  apply subset_antisymm
  · intro x hx
    by_cases eq : x = p
    · exact Or.inl eq
    right
    obtain ⟨U,V,uo,vo,xu,pv,d⟩ := t2_separation eq
    obtain ⟨a,alt,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (e.2.2.2 (vo.mem_nhds pv))
    obtain ⟨b,lo,bt⟩ := exists_between (max_lt alt tp)
    have ct : Continuous (fun t => xy t 0) := by unfold xy; fun_prop
    have kc := (isCompact_Icc (a := 0) (b := b)).image_of_continuousOn
      ((horizontalDevelopment_natural A).hol.continuousOn.comp ct.continuousOn
        (show MapsTo (fun t => xy t 0) (Icc 0 b) (D A) from
          fun t ht => e.2.2.1 t ⟨ht.1,ht.2.trans_lt bt⟩))
    have sub : U ∩ traceRay A T ⊆ (fun t => F A (xy t 0)) '' Icc 0 b := by
      rintro _ ⟨m,t,ht,rfl⟩
      exact ⟨t,⟨ht.1,le_of_not_gt fun l => disjoint_left.mp d m
        (h (show t ∈ Ioo a T from ⟨(max_lt_iff.mp lo).1.trans l,ht.2⟩))⟩,rfl⟩
    have cl : x ∈ closure (U ∩ traceRay A T) := by
      apply mem_closure_iff_nhds.mpr
      intro N hn
      obtain ⟨y,⟨yn,yu⟩,hy⟩ := mem_closure_iff_nhds.mp hx _ (inter_mem hn (uo.mem_nhds xu))
      exact ⟨y,yn,yu,hy⟩
    exact image_mono (show Icc 0 b ⊆ Ico 0 T from fun _ m => ⟨m.1,m.2.trans_lt bt⟩)
      (closure_minimal sub kc.isClosed cl)
  refine insert_subset ?_ subset_closure
  apply mem_closure_of_tendsto e.2.2.2
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds tp)] with t ht h
  exact ⟨t,⟨le_of_lt h,ht⟩,rfl⟩

def TracePlaque (q : QuadraticDifferential P) (M : Set X) (x : X) : Prop :=
  ∃ (E : Set ℂ) (f : ℂ → X) (t : ℝ), IsOpen E ∧ NaturalDevelopment q E f ∧
    xy t 0 ∈ E ∧ x = f (xy t 0) ∧ ∀ᶠ s in 𝓝 t, f (xy s 0) ∈ M

omit [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X] [T2Space X] in
theorem plaque_sat {M : Set X} (closed : closure M \ M ⊆ singularSet q)
    (localP : ∀ x ∈ M, TracePlaque q M x) : HorizontalSaturated q M := by
    intro E g oe ng v w eq s hv
    have im (u : ℂ) (h : u ∈ segment ℝ v w) : u.im = v.im := by
      obtain ⟨r,t,_,_,e,rfl⟩ := h
      simp [← eq]; rw [← add_mul,e,one_mul]
    have near (u : ℂ) (h : u ∈ segment ℝ v w) :
        ∀ᶠ a in 𝓝[segment ℝ v w] u, g u ∈ M ↔ g a ∈ M := by
      by_cases b : g u ∈ M
      case neg =>
        have c := ng.hol.continuousOn.continuousAt (oe.mem_nhds (s h))
        filter_upwards [mem_nhdsWithin_of_mem_nhds (c (isClosed_closure.isOpen_compl.mem_nhds (show g u ∉ closure M from fun m => ng.avoids_singularSet (s h) (closed ⟨m,b⟩))))] with a ha
        exact iff_of_false b (fun m => ha (subset_closure m))
      obtain ⟨U,f,t,op,nf,m,e,loc⟩ := localP _ b
      let z := fun t => xy t 0
      obtain ⟨d,ds,de⟩ := ng.match_germs nf oe op (s h) m e
      let τ := fun a : ℂ => z t + d*(a-u)
      have c : Continuous (fun a => (τ a).re) := by unfold τ; fun_prop
      have l : ∀ᶠ a in 𝓝 u, f (z (τ a).re) ∈ M := by
        have td : Tendsto (fun a => (τ a).re) (𝓝 u) (𝓝 t) := by simpa [τ,z,xy] using (c.continuousAt (x := u)).tendsto
        exact td.eventually loc
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (l.and de)] with a ha hl
      refine iff_of_true b ?_
      have same : z (τ a).re = τ a := by
        apply Complex.ext
        · simp [z,xy]
        rcases sq_eq_one_iff.mp ds with rfl|rfl <;> simp [z,xy,τ,im a ha,im u h]
      rw [hl.2,Function.comp_apply]
      change f (τ a) ∈ M
      rw [← same]; exact hl.1
    exact ((convex_segment v w).isPreconnected.induction₂ (fun x y => g x ∈ M ↔ g y ∈ M)
      near (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
      (left_mem_segment ℝ v w) (right_mem_segment ℝ v w)).mp hv

omit [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X] in
theorem double_trace (a : EndsAt A T p) (b : EndsAt B S w)
    (g : F A =ᶠ[𝓝 (0:ℂ)] (F B ∘ Neg.neg)) :
    let M := traceRay A T ∪ traceRay B S
    horizontalLeaf q (F A (xy 0 0)) = M ∧ closure M = insert p (insert w M) ∧
    CriticalLeaf q M := by
  let M := traceRay A T ∪ traceRay B S
  have ec : closure M = insert p (insert w M) := by
    unfold M
    rw [closure_union,a.closed,b.closed]
    ext x; simp only [mem_union,mem_insert_iff]; tauto
  have ends : closure M \ M ⊆ singularSet q := by
    rw [ec]
    rintro x ⟨(rfl|rfl|m),n⟩
    · exact a.2.1
    · exact b.2.1
    exact (n m).elim
  have eq : F A (xy 0 0) = F B (xy 0 0) := by simpa [xy] using g.eq_of_nhds
  have center : TracePlaque q M (F A (xy 0 0)) := by
    refine ⟨_,_,0,horizontalDomain_open A,horizontalDevelopment_natural A,
      a.2.2.1 _ ⟨le_rfl,a.1⟩,rfl,?_⟩
    have ct : Continuous (fun s => xy s 0) := by unfold xy; fun_prop
    have tn : Tendsto (fun s => xy s 0) (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := by
      simpa [xy] using (ct.continuousAt (x := 0)).tendsto
    filter_upwards [tn.eventually g,gt_mem_nhds a.1,lt_mem_nhds (neg_lt_zero.mpr b.1)] with s e hs ls
    rcases le_total 0 s with l|l
    · exact Or.inl ⟨s,⟨l,hs⟩,rfl⟩
    exact Or.inr ⟨-s,⟨neg_nonneg.mpr l,neg_lt.mp ls⟩,by simpa [xy] using e.symm⟩
  have half {R : Transversal (opposite q)} {r : ℝ} {z : X} (e : EndsAt R r z)
      (sub : traceRay R r ⊆ M) (c : F R (xy 0 0) = F A (xy 0 0)) :
      (∀ x ∈ traceRay R r, TracePlaque q M x) ∧ traceRay R r ⊆ horizontalLeaf q (F A (xy 0 0)) := by
    constructor
    · rintro _ ⟨t,ht,rfl⟩
      rcases ht.1.eq_or_lt with l|l
      · simpa only [← l,c] using center
      refine ⟨_,_,t,horizontalDomain_open R,horizontalDevelopment_natural R,
        e.2.2.1 _ ht,rfl,?_⟩
      filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo 0 r from ⟨l,ht.2⟩)] with s hs
      exact sub ⟨s,⟨hs.1.le,hs.2⟩,rfl⟩
    rintro _ ⟨t,ht,rfl⟩
    exact sat_run (leaf_sat _) (horizontalDomain_open R) (horizontalDevelopment_natural R)
      ht.1 (fun s hs => e.2.2.1 s ⟨hs.1,hs.2.trans_lt ht.2⟩) (by rw [c]; exact leaf_self _ _)
  obtain ⟨la,sa⟩ := half a subset_union_left rfl
  obtain ⟨lb,sb⟩ := half b subset_union_right eq.symm
  have sat : HorizontalSaturated q M := plaque_sat ends (by intro x h; exact Or.elim h (la x) (lb x))
  have le : horizontalLeaf q (F A (xy 0 0)) = M := subset_antisymm
    (fun x hx => hx M sat (Or.inl ⟨0,⟨le_rfl,a.1⟩,rfl⟩)) (union_subset sa sb)
  have reg := (horizontalDevelopment_natural A).avoids_singularSet (a.2.2.1 0 ⟨le_rfl,a.1⟩)
  exact ⟨le,ec,⟨_,reg,le.symm⟩,ends,p,by rw [ec]; simp,fun m =>
    disjoint_left.mp (leaf_regular reg) (le.symm ▸ m) a.2.1⟩
end Teichmuller.Hubbard
