/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinReduction
@[expose] public section
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S]
namespace Cut
def half (t : I) : I := ⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
def high (t : I) : I := ⟨(1+t.val)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
theorem half_inj : Injective half := by
  intro a b h
  have e : a.val/2 = b.val/2 := congrArg Subtype.val h
  exact Subtype.ext (by linarith)
theorem high_inj : Injective high := by
  intro a b h
  have e : (1+a.val)/2 = (1+b.val)/2 := congrArg Subtype.val h
  exact Subtype.ext (by linarith)
theorem halves (s t : I) : half s = high t ↔ s = 1 ∧ t = 0 := by
  constructor
  · intro h
    have e : s.val/2 = (1+t.val)/2 := congrArg Subtype.val h
    exact ⟨Subtype.ext (show s.val = 1 by linarith [t.property.1,s.property.2]), Subtype.ext (show t.val = 0 by linarith [t.property.1,s.property.2])⟩
  · rintro ⟨rfl,rfl⟩
    apply Subtype.ext
    norm_num [half,high]

variable (D E : Cut S)
theorem join (same : D.level 1 = E.level 0)
    (meet : range D.b ∩ range E.b ⊆ D.level 1) :
    ∃ F : Cut S, F.level 0 = D.level 0 ∧ F.level 1 = E.level 1 ∧
      F.level mid = D.level 1 ∧ range F.b = range D.b ∪ range E.b := by
  have emb (A : Cut S) (t : I) : IsEmbedding (fun z : Circle => A.b (z,t)) :=
    ((A.b.continuous.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding
      (fun _ _ h => congrArg Prod.fst (A.inj h))).isEmbedding
  let h : Circle ≃ₜ Circle := ((emb E 0).toHomeomorph.trans
    (Homeomorph.setCongr same.symm)).trans (emb D 1).toHomeomorph.symm
  have seam (z : Circle) : D.b (h z,1) = E.b (z,0) :=
    congrArg Subtype.val ((emb D 1).toHomeomorph.apply_symm_apply
      ((Homeomorph.setCongr same.symm) ((emb E 0).toHomeomorph z)))
  let L (x : Circle × I) := (x.1,half x.2)
  let R (x : Circle × I) := (h x.1,high x.2)
  let q : C((Circle × I) ⊕ (Circle × I), Circle × I) :=
    ⟨Sum.elim L R,continuous_sum_dom.mpr ⟨by change Continuous L; unfold L half; fun_prop,
      by change Continuous R; unfold R high; fun_prop⟩⟩
  have onto : Surjective q := by
    rintro ⟨z,t⟩
    rcases le_total t.val (1/2) with a|a
    · refine ⟨Sum.inl (z,⟨2*t.val,by constructor <;> linarith [t.property.1]⟩),?_⟩
      exact Prod.ext rfl (Subtype.ext (show 2*t.val/2 = t.val by ring))
    · refine ⟨Sum.inr (h.symm z,⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩),?_⟩
      exact Prod.ext (h.apply_symm_apply z) (Subtype.ext (show (1+(2*t.val-1))/2 = t.val by ring))
  let W : C((Circle × I) ⊕ (Circle × I),S) :=
    ⟨Sum.elim D.b E.b,continuous_sum_dom.mpr ⟨D.b.continuous,E.b.continuous⟩⟩
  have cross (x y : Circle × I) : D.b x = E.b y ↔ L x = R y := by
    unfold L R
    rw [Prod.mk.injEq,halves]
    constructor
    · intro e
      obtain ⟨z,hz⟩ := meet ⟨mem_range_self x,⟨y,e.symm⟩⟩
      have a : (z,(1:I)) = x := D.inj hz
      change D.b (z,1) = D.b x at hz
      have b : (h.symm z,(0:I)) = y := E.inj ((seam (h.symm z)).symm.trans (by rw [h.apply_symm_apply,hz,e]))
      rw [← a,← b]; simp
    · rintro ⟨a,b,c⟩
      exact (congrArg D.b (Prod.ext a b)).trans ((seam y.1).trans
        (congrArg E.b (Prod.ext rfl c.symm)))
  have fibers (x y) : W x = W y ↔ q x = q y := by
    cases x <;> cases y
    · rename_i x y
      change D.b x = D.b y ↔ L x = L y
      unfold L
      rw [D.inj.eq_iff,Prod.mk.injEq,Prod.mk.injEq,half_inj.eq_iff]
    · exact cross _ _
    · rw [eq_comm,eq_comm (a := q _)]
      exact cross _ _
    · rename_i x y
      change E.b x = E.b y ↔ R x = R y
      unfold R
      rw [E.inj.eq_iff,Prod.mk.injEq,Prod.mk.injEq,high_inj.eq_iff,h.injective.eq_iff]
  have qt := q.continuous.isClosedMap.isQuotientMap q.continuous onto
  have fact : FactorsThrough (⇑W) (⇑q) := fun x y => (fibers x y).mpr
  let F := qt.lift W fact
  have val (x) : F (q x) = W x := DFunLike.congr_fun (qt.lift_comp W fact) x
  have inj : Injective F := by
    intro x y
    obtain ⟨i,rfl⟩ := onto x
    obtain ⟨j,rfl⟩ := onto y
    rw [val,val]
    exact (fibers i j).mp
  have left (z : Circle) (t : I) : F (z,half t) = D.b (z,t) := val (Sum.inl (z,t))
  have right (z : Circle) : F (h z,1) = E.b (z,1) := by
    have a : high 1 = 1 := Subtype.ext (by norm_num [high])
    have e := val (Sum.inr (z,1))
    change F (h z, high 1) = E.b (z,1) at e
    rwa [a] at e
  refine ⟨⟨F,inj⟩,congrArg range (funext fun z => ?_),?_,congrArg range (funext fun z => left z 1),?_⟩
  · have a : half 0 = 0 := Subtype.ext (by norm_num [half])
    simpa only [a] using left z 0
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨h.symm z,by change E.b _ = F (z,1); rw [← right,h.apply_symm_apply]⟩
    · rintro ⟨z,rfl⟩
      exact ⟨h z,right z⟩
  · change range F = _
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨i,rfl⟩ := onto z
      rw [val]
      cases i with
      | inl y => exact Or.inl ⟨y,rfl⟩
      | inr y => exact Or.inr ⟨y,rfl⟩
    · rintro (⟨y,rfl⟩|⟨y,rfl⟩)
      · exact ⟨_,val (Sum.inl y)⟩
      · exact ⟨_,val (Sum.inr y)⟩
end Cut
end Surface.Epstein
end
#print axioms Surface.Epstein.Cut.join
