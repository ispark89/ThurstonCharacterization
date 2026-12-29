/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.DisjointBoxes

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {D E : Set ℂ} {f g : ℂ → X} {A : Set X}

def levels (D : Set ℂ) (f : ℂ → X) (A : Set X) := Complex.im '' (D ∩ f ⁻¹' A)

def Thin (q : QuadraticDifferential P) (A : Set X) : Prop :=
  ∀ {D : Set ℂ} {f : ℂ → X}, IsOpen D → NaturalDevelopment q D f → (levels D f A).Countable

omit [T2Space X] in
theorem thin_lines (op : IsOpen D) (nf : NaturalDevelopment q D f)
    {T : Set ℝ} (tc : T.Countable) : Thin q (f '' (D ∩ Complex.im ⁻¹' T)) := by
  intro E g oe ng
  let P := {p : ℂ × ℂ | p.1 ∈ D ∧ p.1.im ∈ T ∧ p.2 ∈ E ∧ f p.1 = g p.2}
  let h := fun p : ℂ × ℂ => p.2.im
  have loc (p : P) : ∃ U : Set (ℂ × ℂ), IsOpen U ∧ p.val ∈ U ∧ (h '' (P ∩ U)).Countable := by
    obtain ⟨⟨z,w⟩,zd,zt,we,eq⟩ := p
    obtain ⟨s,ss,ev⟩ := nf.match_germs ng op oe zd we eq
    obtain ⟨V,vo,wv,_,inj⟩ := ng.locally_injective q oe we
    let τ := fun a => w+s*(a-z)
    have ct : Continuous τ := by unfold τ; fun_prop
    obtain ⟨U,us,uo,zu⟩ := mem_nhds_iff.mp
      (ev.and (show ∀ᶠ a in 𝓝 z, τ a ∈ V from ct.continuousAt (vo.mem_nhds (by simpa [τ]))))
    refine ⟨U ×ˢ V,uo.prod vo,⟨zu,wv⟩,(tc.image (fun t => w.im+s.re*(t-z.im))).mono ?_⟩
    rintro _ ⟨⟨a,b⟩,⟨⟨_,at',_,ab⟩,au,bv⟩,rfl⟩
    obtain ⟨ea,tv⟩ := us au
    have e : b = τ a := inj bv tv (ab.symm.trans ea)
    refine ⟨_,at',?_⟩
    change _ = b.im
    rw [e]
    rcases sq_eq_one_iff.mp ss with rfl|rfl <;> simp [τ]
  choose U uo pu c using loc
  obtain ⟨S,sc,cov⟩ := isLindelof_iff_countable_subcover.mp
    (HereditarilyLindelofSpace.isLindelof P) U uo (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,pu _⟩)
  apply (sc.biUnion (fun p _ => c p)).mono
  rintro _ ⟨b,⟨be,a,⟨ad,at'⟩,ab⟩,rfl⟩
  have hp : (a,b) ∈ P := ⟨ad,at',be,ab⟩
  obtain ⟨p,ps,pm⟩ := mem_iUnion₂.mp (cov hp)
  exact mem_iUnion₂.mpr ⟨p,ps,(a,b),⟨hp,pm⟩,rfl⟩

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem thin_union {ι : Type} [Countable ι] {U : ι → Set X}
    (h : ∀ i, Thin q (U i)) : Thin q (⋃ i, U i) := by
  intro D f op nf
  apply (countable_iUnion (fun i => h i op nf)).mono
  rintro _ ⟨z,⟨zd,zu⟩,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp zu
  exact mem_iUnion.mpr ⟨i,z,⟨zd,hi⟩,rfl⟩

structure DiskChart (q : QuadraticDifferential P) where
  U : Set ℂ
  g : ℂ → X
  op : IsOpen U
  nat : NaturalDevelopment q U g

omit [T2Space X] in
theorem disks_cover [SecondCountableTopology X] {x : X} (xr : x ∉ singularSet q) :
    ∃ R : ℕ → DiskChart q, (singularSet q)ᶜ ⊆ ⋃ n, (R n).g '' (R n).U := by
  have one (p : ↥((singularSet q)ᶜ : Set X)) : ∃ R : DiskChart q, p.val ∈ R.g '' R.U := by
    obtain ⟨_,V,_,g,_,vo,_,v0,_,g0,_,_,_,_,_,ng,_⟩ := regular_local_development p.property
    exact ⟨⟨V,g,vo,ng⟩,0,v0,g0⟩
  choose R hr using one
  let : Nonempty ↥((singularSet q)ᶜ : Set X) := ⟨⟨x,xr⟩⟩
  have op (p : ↥((singularSet q)ᶜ : Set X)) : IsOpen ((R p).g '' (R p).U) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z,hz,rfl⟩
    rw [← (R p).nat.map_nhds (R p).op hz]
    exact Filter.image_mem_map ((R p).op.mem_nhds hz)
  obtain ⟨i,h⟩ := (HereditarilyLindelofSpace.isLindelof (singularSet q)ᶜ).indexed_countable_subcover
    _ op (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hr _⟩)
  exact ⟨R ∘ i,h⟩

def spread (R : ℕ → DiskChart q) (A : Set X) : Set X :=
  ⋃ n, (R n).g '' ((R n).U ∩ Complex.im ⁻¹' levels (R n).U (R n).g A)

omit [T2Space X] in
theorem thin_leaf [SecondCountableTopology X] {x : X} (xr : x ∉ singularSet q) :
    Thin q (horizontalLeaf q x) := by
  obtain ⟨R,cov⟩ := disks_cover xr
  let U := fun n : ℕ => (spread R)^[n] {x}
  have thin (n : ℕ) : Thin q (U n) := by
    induction n with
    | zero =>
      intro D f op nf
      exact (countable_inverse op nf (countable_singleton x)).image _
    | succ n ih =>
      change Thin q ((spread R)^[n+1] {x})
      rw [Function.iterate_succ_apply']
      exact thin_union fun i => thin_lines (R i).op (R i).nat (ih (R i).op (R i).nat)
  let V := ⋃ n, U n
  have sat : HorizontalSaturated q V := by
    intro D f op nf z w e s hz
    have im (a : ℂ) (ha : a ∈ segment ℝ z w) : a.im = z.im := by
      obtain ⟨r,t,_,_,rt,rfl⟩ := ha
      simp [← e]; rw [← add_mul,rt,one_mul]
    have loc (a : ℂ) (ha : a ∈ segment ℝ z w) :
        ∀ᶠ b in 𝓝[segment ℝ z w] a, f a ∈ V ↔ f b ∈ V := by
      obtain ⟨i,u,hu,eq⟩ := mem_iUnion.mp (cov (nf.avoids_singularSet (s ha)))
      obtain ⟨d,ds,de⟩ := nf.match_germs (R i).nat op (R i).op (s ha) hu eq.symm
      let τ := fun b => u+d*(b-a)
      have ct : Continuous τ := by unfold τ; fun_prop
      have ev : ∀ᶠ b in 𝓝 a, τ b ∈ (R i).U := ct.continuousAt
        ((R i).op.mem_nhds (by simpa [τ]))
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ev.and de)] with b hb h
      have same : (τ b).im = u.im := by
        rcases sq_eq_one_iff.mp ds with rfl|rfl <;> simp [τ,im b hb,im a ha]
      rw [← eq,show f b = (R i).g (τ b) from h.2]
      have step (v w : ℂ) (hv : v ∈ (R i).U) (hw : w ∈ (R i).U) (he : v.im = w.im)
          (m : (R i).g v ∈ V) : (R i).g w ∈ V := by
        obtain ⟨n,hn⟩ := mem_iUnion.mp m
        apply mem_iUnion.mpr
        refine ⟨n+1,?_⟩
        unfold U; rw [Function.iterate_succ_apply']
        exact mem_iUnion.mpr ⟨i,w,⟨hw,v,⟨hv,hn⟩,he⟩,rfl⟩
      exact ⟨step _ _ hu h.1 same.symm,step _ _ h.1 hu same⟩
    exact ((convex_segment z w).isPreconnected.induction₂ (fun a b => f a ∈ V ↔ f b ∈ V)
      loc (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
      (left_mem_segment ℝ z w) (right_mem_segment ℝ z w)).mp hz
  have sub : horizontalLeaf q x ⊆ V := fun _ h => h _ sat (mem_iUnion.mpr ⟨0,mem_singleton _⟩)
  intro D f op nf
  exact (thin_union thin op nf).mono (image_mono (inter_subset_inter_right _ (preimage_mono sub)))

end Teichmuller.Hubbard
