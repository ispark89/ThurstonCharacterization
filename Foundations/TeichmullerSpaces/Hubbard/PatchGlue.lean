/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.GlobalMid

@[expose] public section
open Set Filter Topology
noncomputable section
namespace Teichmuller.Hubbard

variable {Y : Type} [TopologicalSpace Y]

/-- Transfer the midpoint inequalities across equality near a diagonal point.
Shrink first so both midpoint outputs still lie in the comparison neighborhood. -/
theorem LocalMid.transfer {d D : Y → Y → ℝ} {m M : Y → Y → Y} {x : Y} {U V : Set Y}
    (l : LocalMid d m U) (un : U ∈ 𝓝 x) (vn : V ∈ 𝓝 x)
    (eq : ∀ a ∈ V, ∀ b ∈ V, D a b = d a b ∧ M a b = m a b) :
    ∃ W ∈ 𝓝 x, LocalMid D M W ∧ W ⊆ V := by
  have xu := mem_of_mem_nhds un
  have near : Function.uncurry m ⁻¹' V ∈ 𝓝 (x,x) :=
    l.ct_mid x xu (show V ∈ 𝓝 (m x x) by rw [l.same _ xu]; exact vn)
  obtain ⟨S,sn,T,tn,sub⟩ := mem_nhds_prod_iff.mp near
  let W := interior ((U ∩ V) ∩ (S ∩ T))
  have wn : W ∈ 𝓝 x := interior_mem_nhds.mpr (inter_mem (inter_mem un vn) (inter_mem sn tn))
  have wu : W ⊆ U := fun _ h => (interior_subset h).1.1
  have wv : W ⊆ V := fun _ h => (interior_subset h).1.2
  have mv (a : Y) (ha : a ∈ W) (b : Y) (hb : b ∈ W) : m a b ∈ V :=
    sub (a := (a,b)) ⟨(interior_subset ha).2.1,(interior_subset hb).2.2⟩
  have e {a b : Y} (ha : a ∈ W) (hb : b ∈ W) := eq a (wv ha) b (wv hb)
  have j := l.mono wu
  refine ⟨W,wn,?_,wv⟩
  constructor
  · intro a ha b hb; rw [(e ha hb).1]; exact j.nonneg _ ha _ hb
  · intro a ha; rw [(e ha ha).1]; exact j.refl _ ha
  · intro a ha b hb; rw [(e ha hb).1,(e hb ha).1]; exact j.symm _ ha _ hb
  · intro a ha b hb ne; rw [(e ha hb).1]; exact j.pos _ ha _ hb ne
  · exact j.ct.congr fun _ h => (e h.1 h.2).1
  · intro a ha
    apply (j.ct_mid a ha).congr
    have h : W ∈ 𝓝 a := isOpen_interior.mem_nhds ha
    filter_upwards [prod_mem_nhds h h] with z hz
    exact (e hz.1 hz.2).2.symm
  · intro a ha b hb c hc
    rw [(e ha hc).1,(e ha hb).1,(e hb hc).1]
    exact j.triangle _ ha _ hb _ hc
  · intro a ha; rw [(e ha ha).2]; exact j.same _ ha
  intro a ha b hb c hc r hr
  rw [(e ha hb).2,(e hc hr).2,(e ha hc).1,(e hb hr).1,
    (eq _ (mv a ha b hb) _ (mv c hc r hr)).1]
  exact j.avg _ ha _ hb _ hc _ hr

/-- A finite closed neighborhood cover ensures that choosing the local
operations by the first input preserves their germs along the diagonal. -/
theorem glue_mid [T2Space Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (d : Y → Y → Y → ℝ) (m : Y → Y → Y → Y) (U : Y → Set Y)
    (un : ∀ y, U y ∈ 𝓝 y) (loc : ∀ x, LocalMid (d x) (m x) (U x))
    (agree : ∀ x y, y ∈ U x → ∃ V ∈ 𝓝 y, ∀ a ∈ V, ∀ b ∈ V,
      d x a b = d y a b ∧ m x a b = m y a b) :
    ∃ B : ShorteningData Y, ∀ x, ∃ V ∈ 𝓝 x, LocalMid B.d B.mid V ∧
      ∀ a ∈ V, ∀ b ∈ V, B.d a b = d x a b ∧ B.mid a b = m x a b := by
  classical
  choose V vn cl sub using fun x => exists_mem_nhds_isClosed_subset (un x)
  obtain ⟨s,_,cov⟩ := isCompact_univ.elim_nhds_subcover V (fun x _ => vn x)
  choose i hi mem using fun x => mem_iUnion₂.mp (cov (mem_univ x))
  let D := fun a b => d (i a) a b
  let M := fun a b => m (i a) a b
  have near (x : Y) : ∃ T ∈ 𝓝 x, ∀ a ∈ T, ∀ b ∈ T, D a b = d x a b ∧ M a b = m x a b := by
    have sim : ∀ᶠ p in 𝓝 (x,x), ∀ y ∈ s, p.1 ∈ V y →
        d y p.1 p.2 = d x p.1 p.2 ∧ m y p.1 p.2 = m x p.1 p.2 := by
      apply (eventually_all_finset s).mpr
      intro y _
      by_cases h : x ∈ V y
      · obtain ⟨T,tn,e⟩ := agree y x (sub y h)
        filter_upwards [prod_mem_nhds tn tn] with p hp _
        exact e _ hp.1 _ hp.2
      filter_upwards [prod_mem_nhds ((cl y).isOpen_compl.mem_nhds h) univ_mem] with p hp hv
      exact (hp.1 hv).elim
    obtain ⟨S,sn,T,tn,st⟩ := mem_nhds_prod_iff.mp sim
    refine ⟨S ∩ T,inter_mem sn tn,?_⟩
    intro a ha b hb
    exact st (a := (a,b)) ⟨ha.1,hb.2⟩ (i a) (hi a) (mem a)
  have valid (x : Y) : ∃ T ∈ 𝓝 x, LocalMid D M T := by
    obtain ⟨V,vn,e⟩ := near x
    obtain ⟨T,tn,t,_⟩ := (loc x).transfer (un x) vn e
    exact ⟨T,tn,t⟩
  obtain ⟨B,bm,bd⟩ := global_mid valid
  refine ⟨B,?_⟩
  intro x
  obtain ⟨T,tn,e⟩ := near x
  obtain ⟨S,sn,r⟩ := bd x
  have eq (a : Y) (ha : a ∈ S ∩ T) (b : Y) (hb : b ∈ S ∩ T) :
      B.d a b = d x a b ∧ B.mid a b = m x a b := by
    rw [r _ ha.1 _ hb.1,bm]
    exact e a ha.2 b hb.2
  obtain ⟨W,wn,l,w⟩ := (loc x).transfer (un x) (inter_mem sn tn) eq
  exact ⟨W,wn,l,fun a ha b hb => eq _ (w ha) _ (w hb)⟩
end Teichmuller.Hubbard
