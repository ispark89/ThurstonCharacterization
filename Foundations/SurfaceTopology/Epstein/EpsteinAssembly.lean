/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinWinding
@[expose] public section
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.ModTwo
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {g : ℝ → S}

def shiftTile (hg : Simple g) (s : ℝ) : Tile S :=
  ⟨fun z => g (s*z.1.val+z.2.val),hg.cont.comp (by fun_prop)⟩

theorem shift_boundary (hg : Simple g) (s : ℝ) (c : Edge S → ZMod 2) :
    boundary c (shiftTile hg s) = c (loop g) + c (fun t : I => g (s+t.val)) := by
  let H := shiftTile hg s
  have l : (fun t => H (0,t)) = loop g := by funext; simp [H,shiftTile,loop]
  have r : (fun t => H (1,t)) = fun t : I => g (s+t.val) := by funext; simp [H,shiftTile]
  have b : (fun t => H (t,0)) = (fun t => H (t,1)) := by
    funext t
    change g (s*t.val+0) = g (s*t.val+1)
    rw [add_zero,hg.period]
  change boundary c H = _
  unfold boundary
  rw [l,r,b,twice,add_zero]

def reversal (a : C(I,S)) : Tile S :=
  ⟨fun z => a (z.1 * σ z.2),a.continuous.comp (by fun_prop)⟩

theorem reversal_boundary (a : C(I,S)) (c : Edge S → ZMod 2)
    (point : ∀ x, c (fun _ => x) = 0) :
    boundary c (reversal a) = c (fun t => a (σ t)) + c a := by
  unfold boundary
  simp [reversal,point]

theorem Three.original_boundary (hg : Simple g) {s : ℝ} {U V : Set S}
    (T : Three (fun t => g (s+t.val)) U V) (c : Edge S → ZMod 2)
    (point : ∀ x, c (fun _ => x) = 0) :
    ((shiftTile hg s :: T.chain).map (boundary c)).sum =
      c (loop g) + (c (fun t => T.A (0,t)) + c (fun t => T.B (0,t))) := by
  rw [List.map_cons,List.sum_cons,shift_boundary,T.sum c point,add_assoc,← add_assoc
    (c (fun t : I => g (s+t.val))),twice,zero_add]
end Surface.Epstein.ModTwo

namespace Surface.Epstein.Cut
open Surface.Curves
open ModTwo
variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S] (D : Cut S)

/-- An unconditional chain in the double-cap case, retaining the actual
parameterizations on the two rims. -/
theorem DoubleCap.relative_chain {g : ℝ → S} {out : Disjoint (range D.b) (range g)}
    (h : D.DoubleCap out) (hg : Simple g) :
    ∃ (T : List (Tile S)) (a b : C(I,S)), T.length = 4 ∧
      a 0 = a 1 ∧ b 0 = b 1 ∧ range a ⊆ D.level 0 ∧ range b ⊆ D.level 1 ∧
      ∀ c : Edge S → ZMod 2, (∀ x, c (fun _ => x) = 0) →
        (T.map (boundary c)).sum = c (loop g) + (c a + c b) := by
  obtain ⟨s,i,⟨T⟩⟩ := h.rim_squares D hg
  let a : C(I,S) := ⟨fun t => T.A (0,t),T.A.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let b : C(I,S) := ⟨fun t => T.B (0,t),T.B.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have u : range a ⊆ D.level (if i then 1 else 0) := by rintro _ ⟨t,rfl⟩; exact T.a0 t
  have v : range b ⊆ D.level (if i then 0 else 1) := by rintro _ ⟨t,rfl⟩; exact T.b0 t
  have e (c : Edge S → ZMod 2) (p : ∀ x, c (fun _ => x) = 0) :
      ((shiftTile hg s :: T.chain).map (boundary c)).sum = c (loop g) + (c a + c b) :=
    T.original_boundary hg c p
  cases i
  · exact ⟨_,a,b,rfl,T.al 0,T.bl 0,u,v,e⟩
  · exact ⟨_,b,a,rfl,T.bl 0,T.al 0,v,u,fun c p => (e c p).trans
      (congrArg (c (loop g) + ·) (add_comm _ _))⟩

/-- No regular level through the single crossing can trace the return
loop if the two original curves are freely homotopic. -/
theorem DoubleCap.return_obstruction {f g : ℝ → S} {out : Disjoint (range D.b) (range g)}
    (h : D.DoubleCap out) (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (core : D.level mid = range f) :
    ∃ L : Path (D.b (1,0)) (D.b (1,0)), Disjoint (range L) (range g) ∧
      (∀ t : I, L (Cut.half t) = D.b (1,t)) ∧
      range f ∩ range L = {D.b (1,mid)} ∧
      ¬ ∃ w : C(S,Circle), fiber w = range L ∧ Straddles w f := by
  obtain ⟨L,off,first,once⟩ := h.transverse D hg
  have hit : range f ∩ range L = {D.b (1,mid)} := by
    rw [← core]
    ext x
    constructor
    · rintro ⟨m,⟨t,rfl⟩⟩
      rw [(once t).mp m,first]; rfl
    · rintro rfl
      exact ⟨⟨1,rfl⟩,⟨_,first mid⟩⟩
  refine ⟨L,off,first,hit,?_⟩
  rintro ⟨w,e,r⟩
  exact one_hit_obstruction w hf hg free r (p:=D.b (1,mid)) (by rwa [e]) (by rw [e]; exact off.symm)
end Surface.Epstein.Cut
end
open Surface.Epstein
#print axioms Cut.DoubleCap.relative_chain
#print axioms Cut.DoubleCap.return_obstruction
