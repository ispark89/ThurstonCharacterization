/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinThree
@[expose] public section
open Surface.Disk
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.ModTwo
open Surface.Curves
variable {S : Type} [TopologicalSpace S]
namespace Three
variable {γ : I → S} {U V : Set S} (T : Three γ U V)
def chain := [T.A,T.B,T.M]
theorem sum (c : Edge S → ZMod 2) (point : ∀ x, c (fun _ => x) = 0) :
    (T.chain.map (boundary c)).sum =
      c γ + (c (fun t => T.A (0,t)) + c (fun t => T.B (0,t))) := by
  simp only [chain,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,boundary,
    funext T.al,funext T.bl,funext T.a1,funext T.b1,funext T.bottom,funext T.top,point,twice,add_zero]
  have cancel4 (a b x y z : ZMod 2) :
      a + x + (b + y + (x + y + z)) = z + (a+b) := by
    calc
      _ = z + (a+b) + (x+x) + (y+y) := by ac_rfl
      _ = _ := by rw [twice,twice,add_zero,add_zero]
  exact cancel4 _ _ _ _ _
theorem evaluate (c : Cocycle S) :
    c.eval γ = c.eval (fun t => T.A (0,t)) + c.eval (fun t => T.B (0,t)) := by
  have h := T.sum c.eval c.point
  simp only [chain,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,c.closed,zero_add] at h
  exact cancel h.symm
end Three
end Surface.Epstein.ModTwo
namespace Surface.Epstein.Cut
open Surface.Curves
open ModTwo
variable {S : Type} [TopologicalSpace S] [T2Space S] (D : Cut S)
theorem DoubleCap.three {g : ℝ → S} {out : Disjoint (range D.b) (range g)}
    (h : D.DoubleCap out) (hg : Simple g) (O : Bool → Set S)
    (op : ∀ i, IsOpen (O i)) (near : ∀ i z, (D.edge i z).val ∈ O i) :
    ∃ (s : ℝ) (i : Bool), Nonempty (Three (fun t => g (s+t.val)) (O i) (O (!i))) := by
  let := D.caps.hausdorff
  obtain ⟨_,k,inj,bd,inside⟩ := h
  choose p hp sm using inside
  have ne : p false ≠ p true := fun e => D.distinct ((hp false).symm.trans
    ((congrArg k e).trans (hp true)))
  let E := (k.continuous.isClosedEmbedding inj).isEmbedding.toHomeomorph
  have mem (t : ℝ) : D.beta out t ∈ range k := by
    have m : D.beta out t ∈ k '' {z | ‖z.val‖ = 1} := by rw [bd]; exact mem_range_self _
    exact image_subset_range _ _ m
  let γ (t : ℝ) := E.symm ⟨D.beta out t,mem t⟩
  have pr (t) : k (γ t) = D.beta out t :=
    congrArg Subtype.val (E.apply_symm_apply ⟨_,mem t⟩)
  have sg := D.off_simple hg out
  have simple : Simple γ := ⟨E.symm.continuous.comp (sg.cont.subtype_mk _),
    fun t => inj (by rw [pr,pr,sg.period]),
    fun u v e => sg.inj u v ((pr u).symm.trans ((congrArg k e).trans (pr v)))⟩
  have onto : range γ = boundarySet := by
    apply image_injective.mpr inj
    rw [← range_comp,show k ∘ γ = D.beta out from funext pr]
    exact bd.symm
  let K (i) := (Subtype.val : D.extSet → S) ⁻¹' (O i)ᶜ
  let U (i) := k ⁻¹' (D.caps.q '' K i)ᶜ
  have opened (i) : IsOpen (U i) :=
    (D.caps.closed _ ((op i).isClosed_compl.preimage continuous_subtypeVal)).isOpen_compl.preimage k.continuous
  have pm (i) : p i ∈ U i := by
    rintro ⟨x,hx,e⟩
    have no (j : Bool) (z) (a : D.edge j z = x) : False := by
      have eq : D.cap j = D.cap i := (D.cap_eq j z).symm.trans ((congrArg D.caps.q a).trans (e.trans (hp i)))
      have ji : j = i := by
        cases j <;> cases i <;> first | rfl | exact (D.distinct eq).elim | exact (D.distinct eq.symm).elim
      subst j; exact hx (a ▸ near i z)
    rcases (D.caps.eq _ _).mp (e.trans (hp i)) with a|b|b
    · exact no i 1 a.symm
    · obtain ⟨z,hz⟩ := b.1; exact no false z hz
    · obtain ⟨z,hz⟩ := b.1; exact no true z hz
  obtain ⟨s,i,T,away⟩ := three_disks γ simple onto p ne sm U opened pm
  have lift (F : Tile UnitDisk) (av : ∀ j, p j ∉ range F) :
      ∃ a : C(I × I,D.extSet), (∀ z, D.caps.q (a z) = k (F z)) ∧
        ∀ z x, D.caps.q x = k (F z) → x = a z := by
    apply D.uncap (k.comp F)
    rintro j ⟨z,e⟩
    exact av j ⟨z,inj (e.trans (hp j).symm)⟩
  obtain ⟨a,pa,ua⟩ := lift T.A (fun j => (away j).1)
  obtain ⟨b,pb,ub⟩ := lift T.B (fun j => (away j).2.1)
  obtain ⟨m,pm',um⟩ := lift T.M (fun j => (away j).2.2)
  let down (w : C(I × I,D.extSet)) : Tile S :=
    ⟨Subtype.val ∘ w,continuous_subtypeVal.comp w.continuous⟩
  refine ⟨s,i,⟨⟨down a,down b,down m,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro t; by_contra n; exact T.a0 t ⟨a (0,t),n,pa _⟩
  · intro t; by_contra n; exact T.b0 t ⟨b (0,t),n,pb _⟩
  · intro t; exact congrArg Subtype.val (um _ _ ((pa _).trans (congrArg k (T.a1 t))))
  · intro t; exact congrArg Subtype.val (um _ _ ((pb _).trans (congrArg k (T.b1 t))))
  · intro t; exact congrArg Subtype.val (ua _ _ ((pa _).trans (congrArg k (T.al t))))
  · intro t; exact congrArg Subtype.val (ub _ _ ((pb _).trans (congrArg k (T.bl t))))
  · intro t
    have e : D.caps.q (D.liftOff out (s+t.val)) = k (T.M (t,0)) := by
      rw [T.bottom,pr]; rfl
    exact congrArg Subtype.val (um _ _ e).symm
  · intro t; exact congrArg Subtype.val (um _ _ ((pm' _).trans (congrArg k (T.top t))))
end Surface.Epstein.Cut
end
#print axioms Surface.Epstein.Cut.DoubleCap.three
