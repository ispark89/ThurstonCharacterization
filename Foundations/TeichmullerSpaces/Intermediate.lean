/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Geometry

@[expose] public section
/-! # Intermediate coverings of a regular covering

All statements in this file are abstract covering or metric facts.
The quotient relation identifies points by liftable deck transformations.
The proof constructs both local trivializations, including that of the
possibly non-normal intermediate covering. -/
open Topology Set Function
noncomputable section
namespace Surface.Intermediate

variable {X Y Z : Type*} [MetricSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def Over (p : X → Y) (a : X ≃ᵢ X) : Prop := ∀ x, p (a x) = p x

def TransitiveOver (p : X → Y) : Prop :=
  ∀ x y, p x = p y → ∃ a : X ≃ᵢ X, Over p a ∧ a x = y

def DeckUnique (p : X → Y) : Prop :=
  ∀ (a b : X ≃ᵢ X), Over p a → Over p b → ∀ x, a x = b x → ∀ y, a y = b y

/-- Images of a single open sheet under deck transformations, followed
by the first quotient, give all sheets of the second map. -/
theorem down_covers {p : X → Y} {q : X → Z} {r : Z → Y}
    (po : IsOpenMap p) (onto : Surjective p) (inj : IsLocallyInjective p)
    (pt : TransitiveOver p) (uniq : DeckUnique p)
    (qo : IsOpenMap q) (qs : Surjective q) (qt : TransitiveOver q)
    (rc : Continuous r) (ro : IsOpenMap r) (comm : ∀ x, r (q x) = p x) :
    IsCoveringMap r := by
  classical
  intro y
  obtain ⟨x, rfl⟩ := onto y
  obtain ⟨U, uo, xu, ui⟩ := inj x
  let I := ↥(r ⁻¹' {p x})
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have : Nonempty I := ⟨⟨q x, comm x⟩⟩
  have : Nonempty (Y → Z) := ⟨fun _ => q x⟩
  have pick (i : I) : ∃ a : X ≃ᵢ X, Over p a ∧ q (a x) = i.val := by
    obtain ⟨z,hz⟩ := qs i.val
    obtain ⟨a,ha,he⟩ := pt x z (by
      rw [← comm z, hz]; exact (show r i.val = p x from i.property).symm)
    exact ⟨a, ha, by rw [he, hz]⟩
  choose a pa qa using pick
  let V (i : I) := q '' (a i '' U)
  have op (i : I) : IsOpen (V i) :=
    qo _ ((a i).toHomeomorph.isOpenMap _ uo)
  have sur (i : I) : SurjOn r (V i) (p '' U) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, ⟨_, ⟨z,hz,rfl⟩,rfl⟩, (comm _).trans (pa i z)⟩
  have cmp (g h : X ≃ᵢ X) (pg : Over p g) (ph : Over p h)
      (z : X) (eq : q (g z) = q (h z)) (w : X) : q (g w) = q (h w) := by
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
  have oi (i : I) {W : Set Y} (hs : W ⊆ p '' U) :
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

/-- Both re-markings preserve the base, and intertwine the given map. -/
def Related (p : X → Y) (u : X → X) (x y : X) : Prop :=
  ∃ a b : X ≃ᵢ X, Over p a ∧ Over p b ∧
    (∀ z, u (a z) = b (u z)) ∧ a x = y

omit [TopologicalSpace Y] in
theorem Over.inv {p : X → Y} {a : X ≃ᵢ X} (h : Over p a) : Over p a.symm := by
  intro x
  exact (h _).symm.trans (congrArg p (a.apply_symm_apply x))

def relation (p : X → Y) (u : X → X) : Setoid X where
  r := Related p u
  iseqv := by
    constructor
    · exact fun x => ⟨.refl _, .refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
    · rintro x _ ⟨a, b, ha, hb, e, rfl⟩
      refine ⟨a.symm, b.symm, ha.inv, hb.inv, fun z => ?_, a.symm_apply_apply _⟩
      apply b.injective
      rw [← e, a.apply_symm_apply, b.apply_symm_apply]
    · rintro x _ _ ⟨a,b,ha,hb,e,rfl⟩ ⟨c,d,hc,hd,h,rfl⟩
      exact ⟨a.trans c, b.trans d, fun z => (hc _).trans (ha z),
        fun z => (hd _).trans (hb z), fun z => (h _).trans (congrArg d (e z)), rfl⟩

def up (p : X → Y) (u : X → X) : X → Quotient (relation p u) :=
  Quotient.mk _

def down (p : X → Y) (u : X → X) : Quotient (relation p u) → Y :=
  Quotient.lift p (by rintro x _ ⟨a,_,ha,_,_,rfl⟩; exact (ha x).symm)

variable {p : X → Y} {u : X → X}

omit [TopologicalSpace Y] in
theorem up_trans : TransitiveOver (up p u) := by
  intro x y h
  obtain ⟨a,b,ha,hb,e,hx⟩ : Related p u x y := Quotient.exact h
  exact ⟨a, fun z => (Quotient.sound (s := relation p u)
    (a := z) (b := a z) ⟨a,b,ha,hb,e,rfl⟩).symm,hx⟩

omit [TopologicalSpace Y] in
theorem up_open : IsOpenMap (up p u) := by
  intro U ho
  have qt : IsQuotientMap (up p u) := isQuotientMap_quotient_mk'
  apply qt.isCoinducing.isOpen_preimage.mp
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨y,hy,he⟩
  obtain ⟨a,ha,rfl⟩ := up_trans y x he
  refine ⟨a '' U, ?_, a.toHomeomorph.isOpenMap U ho, mem_image_of_mem a hy⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,hz,(ha z).symm⟩


theorem unique_of_cover [PreconnectedSpace X] (cov : IsCoveringMap p) : DeckUnique p := by
  intro a b ha hb x h y
  exact congrFun (cov.eq_of_comp_eq a.isometry.continuous b.isometry.continuous
    (funext fun z => (ha z).trans (hb z).symm) x h) y

theorem both_covers [PreconnectedSpace X] (cov : IsCoveringMap p)
    (onto : Surjective p) (pt : TransitiveOver p) (u : X → X) :
    IsCoveringMap (up p u) ∧ IsCoveringMap (down p u) := by
  have qt : IsQuotientMap (up p u) := isQuotientMap_quotient_mk'
  have uo : IsOpenMap (up p u) := up_open
  have unique := unique_of_cover cov
  have inj := cov.isLocalHomeomorph.isLocallyInjective
  have di : Continuous (down p u) := qt.continuous_iff.mpr cov.continuous
  have op : IsOpenMap (down p u) := IsOpenMap.of_comp qt.continuous qt.surjective cov.isOpenMap
  refine ⟨?_, down_covers cov.isOpenMap onto inj pt unique uo qt.surjective
    up_trans di op (fun _ => rfl)⟩
  have ui : IsLocallyInjective (up p u) := by
    intro x
    obtain ⟨U,h,hx,hi⟩ := inj x
    exact ⟨U,h,hx,fun _ ha _ hb eq => hi ha hb (congrArg (down p u) eq)⟩
  have un : DeckUnique (up p u) := by
    intro a b ha hb
    exact unique a b (fun z => congrArg (down p u) (ha z))
      (fun z => congrArg (down p u) (hb z))
  have t : TransitiveOver (id : X → X) := by
    intro x y eq
    exact ⟨.refl _, fun _ => rfl, eq⟩
  exact down_covers uo qt.surjective ui up_trans un IsOpenMap.id surjective_id t
    qt.continuous uo (fun _ => rfl)

/-- The intermediate fiber over any prescribed base point is finite. -/
def FiniteBranches (p : X → Y) (u : X → X) : Prop :=
  ∀ y, (down p u ⁻¹' {y}).Finite

omit [TopologicalSpace Y] in
theorem finite_of_codes {A I : Type*} [Finite I] (g : A → X ≃ᵢ X) (code : A → I)
    (trans : ∀ x y, p x = p y → ∃ a, g a x = y)
    (comp : ∀ a b, code a = code b → ∀ x, Related p u (g a x) (g b x)) :
    FiniteBranches p u := by
  classical
  intro y
  apply finite_coe_iff.mp
  let J := ↥(down p u ⁻¹' {y})
  cases isEmpty_or_nonempty J with
  | inl h => exact inferInstanceAs (Finite J)
  | inr h =>
    obtain ⟨x,hx⟩ := (show Surjective (up p u) from isQuotientMap_quotient_mk'.surjective)
      (Classical.choice h).val
    have eq : p x = y := (congrArg (down p u) hx).trans (Classical.choice h).property
    have pick (i : J) : ∃ a, up p u (g a x) = i.val := by
      obtain ⟨z,hz⟩ := (show Surjective (up p u) from isQuotientMap_quotient_mk'.surjective) i.val
      have e : p z = y := (congrArg (down p u) hz).trans i.property
      obtain ⟨a,ha⟩ := trans x z (eq.trans e.symm)
      exact ⟨a, by rw [ha,hz]⟩
    choose a ha using pick
    refine Finite.of_injective (fun i : J => code (a i)) ?_
    intro i j he
    apply Subtype.ext
    rw [← ha, ← ha]
    exact Quotient.sound (s := relation p u) (comp _ _ he x)

end Surface.Intermediate
