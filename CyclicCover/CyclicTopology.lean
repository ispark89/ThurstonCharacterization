/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Covering.FreeHomotopyReturn
public import CyclicCover.AnnulusProjection
@[expose] public section
open Surface.Covering
open Set Function Topology Surface Thurston Thurston.Sphere
noncomputable section
namespace Surface.Curves
variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S]

def deckOrbitRel (d : T ≃ₜ T) : Setoid T where
  r x y := ∃ n : ℤ, (d^n) x = y
  iseqv := by
    constructor
    · exact fun x => ⟨0,by simp⟩
    · rintro x _ ⟨n,rfl⟩
      exact ⟨-n,by simp⟩
    · rintro x _ _ ⟨n,rfl⟩ ⟨m,rfl⟩
      exact ⟨m+n,by rw [zpow_add,Homeomorph.mul_apply]⟩

abbrev deckOrbitMap (d : T ≃ₜ T) : T → Quotient (deckOrbitRel d) :=
  Quotient.mk (deckOrbitRel d)

/-- The orbit projection of the cyclic deck action is open. -/
theorem deckOrbitMap_open (d : T ≃ₜ T) : IsOpenMap (deckOrbitMap d) := by
  intro U ho
  apply (isQuotientMap_quotient_mk' (s:=deckOrbitRel d)).isOpen_preimage.mp
  have eq : deckOrbitMap d ⁻¹' (deckOrbitMap d '' U) = ⋃ n : ℤ, (d^n : T ≃ₜ T) '' U := by
    ext x
    constructor
    · rintro ⟨y,hy,e⟩
      obtain ⟨n,hn⟩ := (show ∃ n : ℤ, (d^n) y = x from Quotient.exact e)
      exact mem_iUnion.mpr ⟨n,y,hy,hn⟩
    · intro h
      obtain ⟨n,y,hy,hn⟩ := mem_iUnion.mp h
      exact ⟨y,hy,Quotient.sound (s:=deckOrbitRel d) ⟨n,hn⟩⟩
  exact eq.symm ▸ isOpen_iUnion (fun n : ℤ => (d^n).isOpenMap U ho)

theorem deckOrbitMap_period (d : T ≃ₜ T) {u : ℝ → T}
    (step : ∀ t, d (u t) = u (t+1)) : Periodic (deckOrbitMap d ∘ u) 1 := by
  intro t
  symm
  exact Quotient.sound (s:=deckOrbitRel d) ⟨1,by simpa using step t⟩

/-- Continuous factorization through the cyclic orbit space. -/
theorem deckOrbit_factor {p : T → S} (cov : IsCoveringMap p)
    (d : T ≃ₜ T) (over : ∀ z, p (d z) = p z) :
    ∃ q : Quotient (deckOrbitRel d) → S, Continuous q ∧ IsOpenMap q ∧
      (∀ x, q (deckOrbitMap d x) = p x) ∧ IsLocalHomeomorph q := by
  let q : Quotient (deckOrbitRel d) → S := Quotient.lift p (by
    rintro x _ ⟨n,rfl⟩
    exact (deck_zpow_over d over n x).symm)
  have cq : Continuous q := isQuotientMap_quotient_mk'.continuous_iff.mpr cov.continuous
  have oq : IsOpenMap q := by
    intro U h
    have e : q '' U = p '' (deckOrbitMap d ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        obtain ⟨x,rfl⟩ := Quotient.exists_rep z
        exact ⟨x,hz,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨_,hx,rfl⟩
    rw [e]
    exact cov.isOpenMap _ (h.preimage continuous_quotient_mk')
  refine ⟨q,cq,oq,fun _ => rfl,?_⟩
  apply IsLocalHomeomorph.mk
  intro z
  obtain ⟨x,rfl⟩ := Quotient.exists_rep z
  obtain ⟨U,ho,hx,hi⟩ := cov.isLocalHomeomorph.isLocallyInjective x
  have hiq : InjOn q (deckOrbitMap d '' U) := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ e
    exact congrArg (deckOrbitMap d) (hi ha hb e)

  let : Nonempty (Quotient (deckOrbitRel d)) := ⟨deckOrbitMap d x⟩
  exact ⟨OpenPartialHomeomorph.ofContinuousOpen (hiq.toPartialEquiv q _)
    cq.continuousOn oq (deckOrbitMap_open d U ho),mem_image_of_mem _ hx,fun _ _ => rfl⟩

/-- A proper lifted line has an accumulation point among the deleted ends
of every compact Hausdorff compactification. -/
theorem lift_accumulates_at_end [T2Space S] {p : T → S} (cov : IsCoveringMap p)
    {f : ℝ → S} (hf : Simple f) {u : ℝ → T} (cu : Continuous u)
    (pu : ∀ t, p (u t) = f t) (iu : Injective u)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {j : T → X} (hj : IsEmbedding j) :
    (closure (range (j ∘ u)) ∩ (range j)ᶜ).Nonempty := by
  by_contra h
  have sub : closure (range (j ∘ u)) ⊆ range j := by
    intro x hx
    by_contra no
    exact h ⟨x,hx,no⟩
  have kc := hj.isInducing.isCompact_preimage' isClosed_closure.isCompact sub
  have emb := hf.lift_closed_embedding cov cu pu iu
  have comp := emb.isCompact_preimage kc
  obtain ⟨b,hb⟩ := comp.bddAbove
  have bad : b+1 ≤ b := hb (show b+1 ∈ u ⁻¹' (j ⁻¹' closure (range (j ∘ u))) from
    subset_closure (mem_range_self (f:=j ∘ u) (b+1)))
  linarith

/-- Choose closed lifts of the two unoriented circles in the same cyclic
quotient. The projection is injective on their union. -/
theorem Free.closed_cyclic_pair [SimplyConnectedSpace T] [LocallyPathConnectedSpace T]
    {p : T → S} (cov : IsCoveringMap p) (surj : Surjective p)
    {f g : ℝ → S} (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (apart : Disjoint (range f) (range g)) :
    ∃ (d : T ≃ₜ T) (q : Quotient (deckOrbitRel d) → S)
      (a b : ℝ → Quotient (deckOrbitRel d)), IsLocalHomeomorph q ∧
      (∀ x, q (deckOrbitMap d x) = p x) ∧ Simple a ∧ Simple b ∧
      q '' range a = range f ∧ q '' range b = range g ∧
      Disjoint (range a) (range b) ∧ InjOn q (range a ∪ range b) := by
  obtain ⟨h,sh,mv,rg⟩ : ∃ h, Simple h ∧ Move ∅ f h ∧ range h = range g := by
    rcases free_iff.mp free with m|m
    · exact ⟨g,hg,m,rfl⟩
    · refine ⟨fun t => g (-t),⟨hg.cont.comp continuous_neg,period_rev hg.period,?_⟩,m,?_⟩
      · intro s t e
        obtain ⟨n,hn⟩ := hg.inj (-s) (-t) e
        exact ⟨-n,by push_cast; linarith⟩
      · ext x
        constructor
        · rintro ⟨t,rfl⟩; exact ⟨-t,rfl⟩
        · rintro ⟨t,rfl⟩; exact ⟨-t,by simp⟩
  obtain ⟨x,hx⟩ := surj (h 0)
  obtain ⟨v,⟨_,pr⟩,_⟩ := cov.existsUnique_continuousMap_lifts (⟨h,sh.cont⟩ : C(ℝ,S)) 0 x hx
  have pv (t : ℝ) : p (v t) = h t := congrFun pr t
  obtain ⟨d,over,sv⟩ := periodic_lift_deck cov sh.period v.continuous pv
  obtain ⟨u,_,pu,su⟩ := mv.common_deck cov hf.cont hf.period v.continuous pv d over sv
  obtain ⟨q,_,_,pq,loc⟩ := deckOrbit_factor cov d over
  have build (w : C(ℝ,T)) (k : ℝ → S) (sk : Simple k)
      (pw : ∀ t, p (w t) = k t) (sw : ∀ t, d (w t) = w (t+1)) :
      Simple (deckOrbitMap d ∘ w) ∧ q '' range (deckOrbitMap d ∘ w) = range k ∧
      InjOn q (range (deckOrbitMap d ∘ w)) := by
    let a := deckOrbitMap d ∘ w
    have per := deckOrbitMap_period d sw
    have eq (t : ℝ) : q (a t) = k t := (pq _).trans (pw t)
    refine ⟨⟨continuous_quotient_mk'.comp w.continuous,per,?_⟩,?_,?_⟩
    · intro s t e
      exact sk.inj _ _ ((eq s).symm.trans ((congrArg q e).trans (eq t)))
    · rw [← range_comp,show q ∘ (deckOrbitMap d ∘ w) = k from funext eq]
    · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
      obtain ⟨n,hn⟩ := sk.inj s t ((eq s).symm.trans (e.trans (eq t)))
      rw [hn]
      simpa using (per.zsmul n) t
  obtain ⟨sa,ra,ia⟩ := build u f hf pu su
  obtain ⟨sb,rb,ib⟩ := build v h sh pv sv
  rw [rg] at rb
  have dis := apart
  rw [← ra,← rb] at dis
  refine ⟨d,q,_,_,loc,pq,sa,sb,ra,rb,disjoint_left.mpr ?_,?_⟩
  · intro z za zb
    exact disjoint_left.mp dis (mem_image_of_mem q za) (mem_image_of_mem q zb)
  · rintro z (za|zb) y (ya|yb) e
    · exact ia za ya e
    · exact (disjoint_left.mp dis (mem_image_of_mem q za) ⟨y,yb,e.symm⟩).elim
    · exact (disjoint_left.mp dis (mem_image_of_mem q ya) ⟨z,zb,e⟩).elim
    · exact ib zb yb e

end Surface.Curves
end
#print axioms Surface.Curves.Free.closed_cyclic_pair
#print axioms Surface.Curves.lift_accumulates_at_end
