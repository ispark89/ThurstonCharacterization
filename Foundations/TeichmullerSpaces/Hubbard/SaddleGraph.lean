/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.PieceDichotomy

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {T : ℝ} {p : X} {D : Set ℂ} {f : ℂ → X}
local notation "F" => horizontalDevelopment
local notation "Dom" => horizontalDomain

theorem critical_injective {D : Set ℂ} {f : ℂ → X} (op : IsOpen D)
    (nf : NaturalDevelopment q D f) {a b : ℝ} (seg : ∀ t ∈ Ioo a b, (t:ℂ) ∈ D)
    {M : Set X} (cr : CriticalLeaf q M) (eq : M = (fun t : ℝ => f t) '' Ioo a b) :
    InjOn (fun t : ℝ => f t) (Ioo a b) := by
  have sep (u v : ℝ) (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (lt : u < v)
      (hit : f u = f v) : False := by
    let τ := fun z : ℂ => z+(u:ℂ)
    have nτ : NaturalDevelopment q (τ ⁻¹' D) (f ∘ τ) := by
      rw [show τ = fun z => (1:ℂ)*(z-(-(u:ℂ))) by funext z; simp [τ,sub_eq_add_neg]]
      exact nf.affine_precomp op (by simp)
    have kc := compact_loop (op.preimage (show Continuous τ by unfold τ; fun_prop)) nτ
      (y := 0) (sub_pos.mpr lt) (by
        intro t ht
        change τ (xy t 0) ∈ D
        simpa [τ,xy] using seg (t+u) ⟨by linarith [hu.1,ht.1],by linarith [hv.2,ht.2]⟩)
      (by simpa [τ,xy] using hit)
    have m : (f ∘ τ) (xy 0 0) ∈ M := by rw [eq]; exact ⟨u,hu,by simp [τ,xy]⟩
    obtain ⟨⟨x,_,rfl⟩,_,w,cl,miss⟩ := cr
    rw [leaf_eq m] at kc
    exact miss (kc.isClosed.closure_eq ▸ cl)
  intro u hu v hv e
  exact le_antisymm (le_of_not_gt fun l => sep v u hv hu l e.symm)
    (le_of_not_gt fun l => sep u v hu hv l e)

def SaddleEdge (q : QuadraticDifferential P) (M : Set X) : Prop :=
  ∃ (D : Set ℂ) (f : ℂ → X) (a b : ℝ) (p w : X), IsOpen D ∧ NaturalDevelopment q D f ∧
    a < 0 ∧ 0 < b ∧ p ∈ singularSet q ∧ w ∈ singularSet q ∧
    (∀ t ∈ Ioo a b, (t:ℂ) ∈ D) ∧ InjOn (fun t : ℝ => f t) (Ioo a b) ∧
    M = (fun t : ℝ => f t) '' Ioo a b ∧ closure M = insert p (insert w M) ∧
    Tendsto (fun t : ℝ => f t) (𝓝[>] a) (𝓝 p) ∧ Tendsto (fun t : ℝ => f t) (𝓝[<] b) (𝓝 w)

theorem saddle_edge [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X]
    (a : q.area univ = 1) {M : Set X} (cr : CriticalLeaf q M) : SaddleEdge q M := by
  classical
  obtain ⟨x,xr,hx⟩ := cr.1
  obtain ⟨A,B,ea,_,g,⟨T,tp,w,ws,da,la,_⟩,⟨S,sp,p,ps,db,lb,_⟩⟩ :=
    saddle_ends a xr (by rwa [← hx])
  obtain ⟨le,cl,_⟩ := double_trace (A := A) (B := B)
    (T := T) (S := S) (p := w) (w := p) ⟨tp,ws,da,la⟩ ⟨sp,ps,db,lb⟩ g
  rw [ea,← hx] at le
  obtain ⟨U,sub,uo,u0⟩ := mem_nhds_iff.mp g
  let D := Dom A ∩ (U ∪ {z : ℂ | 0 < z.re})
  let E := (Neg.neg ⁻¹' Dom B) ∩ (U ∪ {z : ℂ | z.re < 0})
  have od : IsOpen D := (horizontalDomain_open A).inter (uo.union (isOpen_lt continuous_const continuous_re))
  have oe : IsOpen E := ((horizontalDomain_open B).preimage continuous_neg).inter
    (uo.union (isOpen_lt continuous_re continuous_const))
  have ne : NaturalDevelopment q (Neg.neg ⁻¹' Dom B) (F B ∘ Neg.neg) := by
    simpa using (horizontalDevelopment_natural B).affine_precomp (horizontalDomain_open B)
      (s := -1) (c := 0) (by norm_num)
  have ag : EqOn (F A) (F B ∘ Neg.neg) (D ∩ E) := by
    rintro z ⟨⟨_,m⟩,_,n⟩
    exact sub (m.elim id fun h => n.resolve_right (fun l => (show 0 < z.re from h).not_gt l))
  let f := fun z : ℂ => @ite X (z ∈ D) (Classical.propDecidable _) (F A z) (F B (-z))
  have nf : NaturalDevelopment q (D ∪ E) f :=
    ((horizontalDevelopment_natural A).mono inter_subset_left).glue
      (ne.mono inter_subset_left) od oe ag
  have left (t : ℝ) (ht : t ∈ Ico 0 S) :
      (-(t:ℂ)) ∈ D ∪ E ∧ f (-t) = F B (xy t 0) := by
    have m : -(t:ℂ) ∈ E := by
      refine ⟨by simpa [xy] using db t ht,?_⟩
      rcases ht.1.eq_or_lt with rfl|l
      · exact Or.inl (by simpa using u0)
      exact Or.inr (by simpa using l)
    refine ⟨Or.inr m,?_⟩
    by_cases n : -(t:ℂ) ∈ D
    · simpa [f,n,xy] using ag ⟨n,m⟩
    simp [f,n,xy]
  have right (t : ℝ) (ht : t ∈ Ico 0 T) :
      (t:ℂ) ∈ D ∪ E ∧ f t = F A (xy t 0) := by
    have m : (t:ℂ) ∈ D := by
      refine ⟨by simpa [xy] using da t ht,?_⟩
      rcases ht.1.eq_or_lt with rfl|l
      · exact Or.inl (by simpa using u0)
      exact Or.inr (by simpa using l)
    exact ⟨Or.inl m,by simp [f,m,xy]⟩
  have run (t : ℝ) (ht : t ∈ Ioo (-S) T) : (t:ℂ) ∈ D ∪ E ∧ f t ∈ M := by
    rw [le]
    rcases le_total 0 t with h|h
    · exact ⟨(right t ⟨h,ht.2⟩).1,Or.inl ⟨t,⟨h,ht.2⟩,(right t ⟨h,ht.2⟩).2.symm⟩⟩
    have m : -t ∈ Ico 0 S := ⟨neg_nonneg.mpr h,neg_lt.mp ht.1⟩
    exact ⟨by simpa using (left _ m).1,Or.inr ⟨-t,m,by simpa using (left _ m).2.symm⟩⟩
  have im : M = (fun t : ℝ => f t) '' Ioo (-S) T := by
    refine subset_antisymm ?_ (image_subset_iff.mpr fun t ht => (run t ht).2)
    rw [le]
    rintro _ (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact ⟨t,⟨(neg_lt_zero.mpr sp).trans_le ht.1,ht.2⟩,(right t ht).2⟩
    exact ⟨-t,⟨neg_lt_neg ht.2,by linarith [ht.1]⟩,by simpa using (left t ht).2⟩
  have seg := fun t ht => (run t ht).1
  refine ⟨_,f,-S,T,p,w,od.union oe,nf,neg_lt_zero.mpr sp,tp,ps,ws,seg,
    critical_injective (od.union oe) nf seg cr im,im,by rw [le,cl,insert_comm],?_,?_⟩
  · have td : Tendsto Neg.neg (𝓝[>] (-S)) (𝓝[<] S) := by
      exact tendsto_neg_nhdsGT_neg
    apply (lb.comp td).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (neg_lt_zero.mpr sp))] with t l h
    simpa using (left (-t) ⟨neg_nonneg.mpr (le_of_lt h),neg_lt.mp l⟩).2.symm
  apply la.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds tp)] with t h l
  exact (right t ⟨le_of_lt l,h⟩).2.symm

omit [T2Space X] in
theorem SaddleEdge.critical {M : Set X} (h : SaddleEdge q M) : CriticalLeaf q M := by
  obtain ⟨D,f,a,b,p,w,op,nf,an,bp,ps,ws,seg,_,im,cl,_,_⟩ := h
  have ends : closure M \ M ⊆ singularSet q := by
    rw [cl]
    rintro x ⟨(rfl|rfl|m),n⟩
    · exact ps
    · exact ws
    exact (n m).elim
  have sat : HorizontalSaturated q M := by
    apply plaque_sat ends
    rw [im]
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨D,f,t,op,nf,by simpa [xy] using seg t ht,by simp [xy],?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ⟨s,hs,by simp [xy]⟩
  have reg : f 0 ∉ singularSet q := nf.avoids_singularSet (by simpa using seg 0 ⟨an,bp⟩)
  have e : M = horizontalLeaf q (f 0) := by
    apply subset_antisymm
    · rw [im]
      rintro _ ⟨t,ht,rfl⟩
      apply leaf_sat (f 0) op nf (z := 0) (w := t) (by simp) _ (leaf_self _ _)
      rintro _ ⟨r,s,rp,sp,rs,rfl⟩
      have u : r*0+s*t ∈ Ioo a b := (convex_Ioo a b) (show (0:ℝ) ∈ Ioo a b from ⟨an,bp⟩) ht rp sp rs
      simpa [Complex.real_smul] using seg _ u
    intro x hx
    exact hx M sat (by rw [im]; exact ⟨0,⟨an,bp⟩,by simp⟩)
  exact ⟨⟨_,reg,e⟩,ends,p,by rw [cl]; simp,fun m =>
    disjoint_left.mp (leaf_regular reg) (e ▸ m) ps⟩

theorem saddle_graph [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X]
    (a : q.area univ = 1) :
    {M | SaddleEdge q M}.Finite ∧ {M | SaddleEdge q M}.PairwiseDisjoint id ∧
    cutSet q = ⋃ M : Set X, ⋃ (_ : SaddleEdge q M), closure M ∧
    ∀ Y ∈ piecesOf q, ∃ E : Set (Set X), E.Finite ∧
      (∀ M ∈ E, SaddleEdge q M) ∧ frontier Y = ⋃ M ∈ E, closure M := by
  have nz := coefficient_nonzero_of_area a
  have eq : SaddleEdge q = CriticalLeaf q :=
    funext fun _ => propext ⟨SaddleEdge.critical,saddle_edge a⟩
  rw [eq]
  refine ⟨finite_critical nz,?_,rfl,?_⟩
  · intro A ha B hb ne
    obtain ⟨x,_,rfl⟩ := ha.1
    obtain ⟨y,_,rfl⟩ := hb.1
    exact disjoint_left.mpr fun z m n => ne ((leaf_eq m).symm.trans (leaf_eq n))
  rintro _ ⟨x,_,rfl⟩
  exact cut_boundary_edges nz x
end Teichmuller.Hubbard
