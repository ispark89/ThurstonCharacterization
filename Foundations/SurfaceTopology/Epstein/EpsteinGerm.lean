/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel

/-!
# Gluing local mod-two side labels

The fiber over a point consists of the two translates of the local
label germ, restricted off the closed set. On an overlap the coordinate
change is translation by a locally constant element. The resulting
double cover has a global section on a simply connected base.
-/
@[expose] public section
open Set Function Topology Filter
noncomputable section
namespace Surface.Curves
end Surface.Curves
namespace Surface.Epstein
open Surface.Curves
namespace Phases
variable {X : Type} (V : X → Set X) (d : X → X → ZMod 2)

structure Total (V : X → Set X) (d : X → X → ZMod 2) where
  pt : X
  val : ZMod 2

def lift (x : X) (a : ZMod 2) (z : V x) : Total V d :=
  ⟨z.val,a + d x z.val⟩

variable [TopologicalSpace X]

instance : TopologicalSpace (Total V d) where
  IsOpen A := ∀ x a, IsOpen (lift V d x a ⁻¹' A)
  isOpen_univ := by intros; exact isOpen_univ
  isOpen_inter := by
    intro A B h k x a
    exact (h x a).inter (k x a)
  isOpen_sUnion := by
    intro A h x a
    rw [preimage_sUnion]
    exact isOpen_biUnion fun B b => h B b x a

abbrev proj : Total V d → X := Total.pt

theorem continuous_proj : Continuous (proj V d) := by
  apply continuous_def.mpr
  intro A h x a
  exact h.preimage continuous_subtypeVal

theorem continuous_lift (x : X) (a : ZMod 2) : Continuous (lift V d x a) :=
  continuous_def.mpr fun _ h => h x a

variable (op : ∀ x, IsOpen (V x))
  (compat : ∀ x y z, z ∈ V x → z ∈ V y →
    ∀ᶠ t in 𝓝 z, d x t - d y t = d x z - d y z)

include op compat in
theorem open_sheet (x : X) (A : Set (ZMod 2)) :
    IsOpen {p : Total V d | p.pt ∈ V x ∧ p.val - d x p.pt ∈ A} := by
  intro y a
  apply isOpen_iff_mem_nhds.mpr
  intro z h
  change z.val ∈ V x ∧ a + d y z.val - d x z.val ∈ A at h
  have ft : ContinuousAt (Subtype.val : V y → X) z := continuous_subtypeVal.continuousAt
  filter_upwards [ft.preimage_mem_nhds ((op x).mem_nhds h.1),
    ft.eventually (compat y x z.val z.property h.1)] with t m e
  refine ⟨m,?_⟩
  change a + d y t.val - d x t.val ∈ A
  rw [add_sub_assoc,e,← add_sub_assoc]
  exact h.2

include op compat in
theorem covering (mem : ∀ x, x ∈ V x) : IsCoveringMap (proj V d) := by
  let : TopologicalSpace (ZMod 2) := ⊥
  let : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  intro x
  have o := (op x).preimage (continuous_proj V d)
  let q (p : ↥(proj V d ⁻¹' V x)) := p.val.val - d x p.val.pt
  have cq : Continuous q := by
    apply continuous_def.mpr
    intro A _
    apply o.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mpr
    rw [show Subtype.val '' (q ⁻¹' A) =
        {p : Total V d | p.pt ∈ V x ∧ p.val - d x p.pt ∈ A} from ?_]
    · exact open_sheet V d op compat x A
    · ext p
      exact ⟨by rintro ⟨w,h,rfl⟩; exact ⟨w.property,h⟩, fun h => ⟨⟨p,h.1⟩,h.2,rfl⟩⟩
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage («I» := ZMod 2)
  refine ⟨inferInstance,V x,mem x,op x,o,?_,?_⟩
  · exact {
      toFun := fun p => (⟨p.val.pt,p.property⟩, q p)
      invFun := fun y => ⟨lift V d x y.2 y.1,y.1.property⟩
      left_inv := by
        rintro ⟨⟨z,a⟩,h⟩
        exact Subtype.ext (congrArg (Total.mk z) (sub_add_cancel a (d x z)))
      right_inv := fun y => Prod.ext rfl (add_sub_cancel_right y.2 (d x y.1.val))
      continuous_toFun := (((continuous_proj V d).comp continuous_subtypeVal).subtype_mk _).prodMk cq
      continuous_invFun := continuous_prod_of_discrete_right.mpr
        (fun a => (continuous_lift V d x a).subtype_mk _) }
  · exact fun _ => rfl

include op compat in
theorem section_exists [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (mem : ∀ x, x ∈ V x) : ∃ q : X → ZMod 2, ∀ x z, z ∈ V x →
      ∀ᶠ t in 𝓝 z, q t - d x t = q z - d x z := by
  let a := Classical.arbitrary X
  obtain ⟨s,⟨_,pr⟩,_⟩ := (covering V d op compat mem).existsUnique_continuousMap_lifts
    (ContinuousMap.id X) a ⟨a,0⟩ rfl
  have eq (z) : (s z).pt = z := congrFun pr z
  refine ⟨fun z => (s z).val, fun x z m => ?_⟩
  have h := open_sheet V d op compat x {(s z).val - d x z}
  filter_upwards [s.continuous.continuousAt.preimage_mem_nhds
    (h.mem_nhds (x:=s z) ⟨by rwa [eq], by rw [eq]; rfl⟩)] with t k
  change (s t).pt ∈ V x ∧ (s t).val - d x (s t).pt = _ at k
  rw [eq] at k
  exact k.2

end Phases

/-- Local side labels with locally constant relative signs glue on the
complement, up to one locally constant translation in each chart. -/
theorem glue_phases {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {C : Set X} (cl : IsClosed C) (den : Dense Cᶜ)
    (V : X → Set X) (op : ∀ x, IsOpen (V x)) (mem : ∀ x, x ∈ V x)
    (f : X → X → ZMod 2) (loc : ∀ x z, z ∈ V x → z ∉ C → ∀ᶠ t in 𝓝 z, f x t = f x z)
    (diff : ∀ x y z, z ∈ V x → z ∈ V y → ∃ a, ∀ᶠ t in 𝓝 z, t ∉ C → f x t - f y t = a) :
    ∃ F : X → ZMod 2, (∀ z, z ∉ C → ∀ᶠ t in 𝓝 z, F t = F z) ∧
      ∀ x z, z ∈ V x → ∃ a, ∀ᶠ t in 𝓝 z, t ∉ C → f x t - F t = a := by
  classical
  have adj (x z : X) : ∃ a, z ∈ V x → ∀ᶠ t in 𝓝 z, t ∉ C → f x t - f z t = a := by
    by_cases h : z ∈ V x
    · obtain ⟨a,ha⟩ := diff x z z h (mem z)
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun m => (h m).elim⟩
  choose d hd using adj
  have cmp (x y z : X) (h : z ∈ V x) (k : z ∈ V y) (a : ZMod 2)
      (l : ∀ᶠ t in 𝓝 z, t ∉ C → f x t - f y t = a) : d x z - d y z = a := by
    obtain ⟨t,n,r,s,u⟩ := den.inter_nhds_nonempty
      ((hd x z h).and ((hd y z k).and l))
    rw [← r n,← s n,← u n]
    abel
  have compat (x y z : X) (h : z ∈ V x) (k : z ∈ V y) :
      ∀ᶠ t in 𝓝 z, d x t - d y t = d x z - d y z := by
    obtain ⟨a,l⟩ := diff x y z h k
    rw [cmp x y z h k a l]
    filter_upwards [(op x).mem_nhds h,(op y).mem_nhds k,l.eventually_nhds] with t m n e
    exact cmp x y t m n a e
  obtain ⟨q,hq⟩ := Phases.section_exists V d op compat mem
  let F (z) := f z z + q z
  have agree (x z : X) (m : z ∈ V x) : ∃ a, ∀ᶠ t in 𝓝 z, t ∉ C → f x t - F t = a := by
    refine ⟨-(q z - d x z),?_⟩
    filter_upwards [(op x).mem_nhds m,hq x z m] with t n l
    intro o
    unfold F
    rw [← l,← (hd x t n).self_of_nhds o]
    abel
  refine ⟨F,fun z n => ?_,agree⟩
  obtain ⟨a,l⟩ := agree z z (mem z)
  filter_upwards [cl.isOpen_compl.mem_nhds n,loc z z (mem z) n,l] with t o m h
  have e := h o
  rw [m] at e
  exact sub_right_inj.mp (e.trans (l.self_of_nhds n).symm)

end Surface.Epstein
end
