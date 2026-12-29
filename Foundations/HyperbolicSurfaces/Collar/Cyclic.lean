/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
/-! # Descent from a universal cover

Every pair of points in a fiber of a universal covering is related by
a deck homeomorphism. The images of the sheets of an evenly covered
open set give a trivialization of the intermediate map. -/

open Set Function Topology
namespace Surface
namespace Cyclic

variable {E X Z : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Z]
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

def Over (p : E → X) (a : E ≃ₜ E) : Prop := ∀ x, p (a x) = p x

def TransitiveOver (p : E → X) : Prop :=
  ∀ u v, p u = p v → ∃ a : E ≃ₜ E, Over p a ∧ a u = v

theorem trans {p : E → X} (cov : IsCoveringMap p) (u v : E) (eq : p u = p v) :
    ∃ a : E ≃ₜ E, Over p a ∧ a u = v := by
  let c : C(E,X) := ⟨p,cov.continuous⟩
  obtain ⟨a,⟨ax,pa⟩,_⟩ := cov.existsUnique_continuousMap_lifts c u v eq.symm
  obtain ⟨b,⟨bx,pb⟩,_⟩ := cov.existsUnique_continuousMap_lifts c v u eq
  have hba : b ∘ a = id := cov.eq_of_comp_eq (b.continuous.comp a.continuous)
    continuous_id (by rw [← Function.comp_assoc,pb]; exact pa) u
    (by rw [Function.comp_apply,ax,bx]; rfl)
  have hab : a ∘ b = id := cov.eq_of_comp_eq (a.continuous.comp b.continuous)
    continuous_id (by rw [← Function.comp_assoc,pa]; exact pb) v
    (by rw [Function.comp_apply,bx,ax]; rfl)
  exact ⟨⟨⟨a,b,fun z => congrFun hba z,fun z => congrFun hab z⟩,a.continuous,b.continuous⟩,
    fun z => congrFun pa z,ax⟩

theorem descend_open {p : E → X} {q : E → Z} {r : Z → X}
    (hp : IsCoveringMap p) (qo : IsOpenMap q) (qt : TransitiveOver q) (qc : Continuous q)
    (onto : Surjective p) (qs : Surjective q) (comm : ∀ x, r (q x) = p x) :
    IsCoveringMap r := by
  have po := hp.isOpenMap
  have inj := hp.isLocalHomeomorph.isLocallyInjective
  have pt := trans hp
  have uniq (a b : E ≃ₜ E) (ha : Over p a) (hb : Over p b) (x : E) (e : a x = b x) :
      ∀ y, a y = b y := congrFun (hp.eq_of_comp_eq a.continuous b.continuous
      (funext fun z => (ha z).trans (hb z).symm) x e)
  have eq : r ∘ q = p := funext comm
  have rc := (qo.isQuotientMap qc qs).continuous_iff.mpr (show Continuous (r ∘ q) by
    rw [eq]; exact hp.continuous)
  have ro : IsOpenMap r := by
    intro U hu
    have op := po _ (hu.preimage qc)
    rw [← eq,image_comp,image_preimage_eq U qs] at op
    exact op
  classical
  intro y
  obtain ⟨x, rfl⟩ := onto y
  obtain ⟨U, uo, xu, ui⟩ := inj x
  let I := ↥(r ⁻¹' {p x})
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have : Nonempty I := ⟨⟨q x, comm x⟩⟩
  have : Nonempty (X → Z) := ⟨fun _ => q x⟩
  have pick (i : I) : ∃ a : E ≃ₜ E, Over p a ∧ q (a x) = i.val := by
    obtain ⟨z,hz⟩ := qs i.val
    obtain ⟨a,ha,he⟩ := pt x z (by
      rw [← comm z, hz]; exact (show r i.val = p x from i.property).symm)
    exact ⟨a, ha, by rw [he, hz]⟩
  choose a pa qa using pick
  let V (i : I) := q '' (a i '' U)
  have op (i : I) : IsOpen (V i) :=
    qo _ ((a i).isOpenMap _ uo)
  have sur (i : I) : SurjOn r (V i) (p '' U) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, ⟨_, ⟨z,hz,rfl⟩,rfl⟩, (comm _).trans (pa i z)⟩
  have cmp (g h : E ≃ₜ E) (pg : Over p g) (ph : Over p h)
      (z : E) (eq : q (g z) = q (h z)) (w : E) : q (g w) = q (h w) := by
    obtain ⟨c,pc,hc⟩ := qt _ _ eq
    have eq' : Over p (g.trans c) := by
      intro v
      change p (c (g v)) = p v
      rw [← comm, pc, comm, pg]
    exact (pc _).symm.trans (congrArg q (uniq _ _ eq' ph z hc w))
  have ontoV : r ⁻¹' (p '' U) ⊆ ⋃ i, V i := by
    intro v h
    obtain ⟨z,hz⟩ := qs v
    obtain ⟨u,hu,he⟩ := h
    obtain ⟨g,pg,gu⟩ := pt u z (he.trans (by rw [← hz, comm]))
    let i : I := ⟨q (g x), (comm _).trans (pg x)⟩
    have eq := cmp _ g (pa i) pg x (qa i) u
    exact mem_iUnion.mpr ⟨i, _, ⟨u, hu, rfl⟩, eq.trans (by rw [gu,hz])⟩
  have single (i : I) : InjOn r (V i) := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ e
    rw [comm, comm, pa i, pa i] at e
    rw [ui hu hv e]
  have dis : Pairwise (Function.onFun Disjoint V) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,⟨u, hu, rfl⟩, rfl⟩ ⟨_,⟨v, hv, rfl⟩, e⟩
    have ev := congrArg r e
    rw [comm, comm, pa j, pa i] at ev
    have eq := ui hv hu ev
    subst v
    exact ne (Subtype.ext ((qa i).symm.trans
      ((cmp _ _ (pa i) (pa j) u e.symm x).trans (qa j))))
  have oi (i : I) {W : Set X} (hs : W ⊆ p '' U) :
      IsOpen W ↔ IsOpen (r ⁻¹' W ∩ V i) := by
    refine ⟨fun h => (h.preimage rc).inter (op i), fun h => ?_⟩
    have e : r '' (r ⁻¹' W ∩ V i) = W := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz.1
      · intro hw
        obtain ⟨z,hz,rfl⟩ := sur i (hs hw)
        exact ⟨z,⟨hw,hz⟩,rfl⟩
    exact e ▸ ro _ h
  let t := IsOpen.trivializationDiscrete V (p '' U) (po _ uo) oi single sur dis ontoV
  have h : p x ∈ t.baseSet := by
    simp only [t, IsOpen.trivializationDiscrete_baseSet]
    exact mem_image_of_mem p xu
  exact (IsEvenlyCovered.of_trivialization h).to_isEvenlyCovered_preimage

/-- If the universal covering factors through a second covering,
then the remaining map is also a covering. -/
theorem descend {p : E → X} {q : E → Z} {r : Z → X}
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (onto : Surjective p) (qs : Surjective q) (comm : ∀ x, r (q x) = p x) :
    IsCoveringMap r :=
  descend_open hp hq.isOpenMap (trans hq) hq.continuous onto qs comm

end Cyclic
end Surface
