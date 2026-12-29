/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Intersection.CrossingFiniteness
public import Mathlib.Topology.Subpath
public import Foundations.SurfaceTopology.Epstein.EpsteinLocalJordan
public import Foundations.SurfaceTopology.Epstein.EpsteinOpenArc
public import Foundations.SurfaceTopology.Bigon.SurfaceBaerReduction

/-! # Splicing embedded transverse arcs -/
@[expose] public section
open Surface.Bigon
open Set Function Surface Thurston Topology Filter
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.Position
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {D U A B : Set S} {x y z : S}


theorem splice_injective {a : Path x y} {b : Path y z}
    (ia : Injective a) (ib : Injective b)
    (s : ∀ t u, a t = b u → u = 0) : Injective (a.trans b) := by
  intro t u h
  rw [Path.trans_apply,Path.trans_apply] at h
  split_ifs at h with p q q
  · have e : 2*t.val = 2*u.val := congrArg Subtype.val (ia h)
    exact Subtype.ext (by linarith)
  · have e : 2*u.val-1 = 0 := congrArg Subtype.val (s _ _ h)
    linarith
  · have e : 2*t.val-1 = 0 := congrArg Subtype.val (s _ _ h.symm)
    linarith
  · have e : 2*t.val-1 = 2*u.val-1 := congrArg Subtype.val (ib h)
    exact Subtype.ext (by linarith)

theorem inj_subpath {a : Path x y} (ia : Injective a) {u v : I} (h : u ≠ v) :
    Injective (a.subpath u v) := by
  apply ia.comp
  intro t s ht
  have eq := congrArg Subtype.val ht
  rw [Icc.coe_convexComb,Icc.coe_convexComb] at eq
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr (show v.val ≠ u.val from
    fun e => h (Subtype.ext e.symm)))
  linarith

variable [T2Space S]

theorem restrict_cross {a : Path x y} (ia : Injective a) (c : CrossesLocally (range a) D)
    {u v : I} (_l : u ≤ v) (m : a u ∉ D) (n : a v ∉ D) :
    CrossesLocally (a '' Icc u v) D := by
  rintro _ ⟨⟨t,ht,rfl⟩,d⟩
  obtain ⟨e,s,z,p,q⟩ := c _ ⟨mem_range_self _,d⟩
  have off : a t ∈ (a '' (Ioo u v)ᶜ)ᶜ := by
    rintro ⟨w,h,eq⟩
    exact h (ia eq ▸ (show t ∈ Ioo u v from
      ⟨lt_of_le_of_ne ht.1 (fun j => m (j.symm ▸ d)),lt_of_le_of_ne ht.2 (fun j => n (j ▸ d))⟩))
  have o := ((isOpen_Ioo (a := u) (b := v)).isClosed_compl.isCompact.image a.continuous).isClosed.isOpen_compl
  refine ⟨e,s,z,?_,q⟩
  filter_upwards [o.mem_nhds off,p] with y hy h
  refine Iff.trans ?_ h
  refine ⟨fun h => image_subset_range _ _ h,?_⟩
  rintro ⟨k,rfl⟩
  exact ⟨k,Ioo_subset_Icc_self (Classical.byContradiction fun b => hy ⟨k,b,rfl⟩),rfl⟩

omit [T2Space S] in
theorem union_cross (ac : IsClosed A) (bc : IsClosed B)
    (a : CrossesLocally A D) (b : CrossesLocally B D)
    (sep : ∀ v ∈ A, v ∈ B → v ∉ D) : CrossesLocally (A ∪ B) D := by
  rintro x ⟨u,d⟩
  rcases u with h|h
  · obtain ⟨e,s,z,p,q⟩ := a x ⟨h,d⟩
    refine ⟨e,s,z,?_,q⟩
    have off : x ∈ Bᶜ := fun m => sep x h m d
    filter_upwards [bc.isOpen_compl.mem_nhds off,p] with v hv j
    exact (or_iff_left hv).trans j
  · obtain ⟨e,s,z,p,q⟩ := b x ⟨h,d⟩
    refine ⟨e,s,z,?_,q⟩
    have off : x ∈ Aᶜ := fun m => sep x m h d
    filter_upwards [ac.isOpen_compl.mem_nhds off,p] with v hv j
    exact (or_iff_right hv).trans j

def Reach (D U : Set S) (x z : S) : Prop :=
  ∃ a : Path x z, Injective a ∧ range a ⊆ U ∧ CrossesLocally (range a) D

theorem chase {a : Path x y} {b : Path y z}
    (ia : Injective a) (ib : Injective b) (ca : CrossesLocally (range a) D)
    (cb : CrossesLocally (range b) D)
    (sep : ∀ v ∈ range a, v ∈ range b → v ∉ D)
    (hx : x ∉ D) (hz : z ∉ D) (off : x ∉ range b) :
    Reach D (range a ∪ range b) x z := by
  have c := (isCompact_range a.continuous).isClosed.preimage b.continuous
  obtain ⟨t,⟨m,g⟩⟩ := c.isCompact.exists_isGreatest
    ⟨0,show b 0 ∈ range a from ⟨1,a.target.trans b.source.symm⟩⟩
  obtain ⟨s,eq⟩ := show b t ∈ range a from m
  have n : a s ∉ D := sep _ (mem_range_self _) ⟨t,eq.symm⟩
  have ns : (0:I) ≠ s := fun e => off ⟨t,eq.symm.trans ((congrArg a e.symm).trans a.source)⟩
  let p : Path x (b t) := (a.subpath 0 s).cast a.source.symm eq.symm
  have ip : Injective p := inj_subpath ia ns
  have rp : range p = a '' Icc 0 s := a.range_subpath_of_le _ _ bot_le
  have sp : range p ⊆ range a := rp.subset.trans (image_subset_range _ _)
  have cp : CrossesLocally (range p) D := by
    rw [rp]
    exact restrict_cross ia ca bot_le (by rwa [a.source]) n
  by_cases nt : t = 1
  · have endp : z = b t := by rw [nt,b.target]
    exact ⟨p.cast rfl endp,ip,sp.trans subset_union_left,cp⟩
  let q : Path (b t) z := (b.subpath t 1).cast rfl b.target.symm
  have iq : Injective q := inj_subpath ib nt
  have rq : range q = b '' Icc t 1 := b.range_subpath_of_le _ _ le_top
  have sq : range q ⊆ range b := rq.subset.trans (image_subset_range _ _)
  have cq : CrossesLocally (range q) D := by
    rw [rq]
    exact restrict_cross ib cb le_top (eq ▸ n) (by rwa [b.target])
  refine ⟨p.trans q,splice_injective ip iq ?_,?_,?_⟩
  · intro u v h
    obtain ⟨w,hw,r⟩ := rq.subset (mem_range_self v)
    have l : w ≤ t := g (show b w ∈ range a by rw [r,← h]; exact sp (mem_range_self _))
    exact iq (r.symm.trans ((congrArg b (le_antisymm l hw.1)).trans q.source.symm))
  · rw [Path.trans_range]
    exact union_subset_union sp sq
  · rw [Path.trans_range]
    exact union_cross (isCompact_range p.continuous).isClosed (isCompact_range q.continuous).isClosed
      cp cq (fun _ i j => sep _ (sp i) (sq j))

omit [T2Space S] in
theorem Reach.mono (h : Reach D U x z) (s : U ⊆ A) : Reach D A x z := by
  obtain ⟨a,i,m,c⟩ := h
  exact ⟨a,i,m.trans s,c⟩

omit [T2Space S] in
theorem miss (s : ∀ v ∈ A, v ∉ D) : CrossesLocally A D := by
  rintro v ⟨i,j⟩
  exact (s v i j).elim

/-- Append an embedded interval, suppressing loops. -/
theorem add_segment {a : Path x y} {l r : ℝ} (ia : Injective a)
    (sub : range a ⊆ U) (ca : CrossesLocally (range a) D)
    {f : ℝ → S} (cf : ContinuousOn f (uIcc l r)) (fi : InjOn f (uIcc l r))
    (h : f l = y) (m : ∀ t ∈ uIcc l r, f t ∈ U ∧ f t ≠ x)
    (cb : CrossesLocally (f '' uIcc l r) D) (sep : ∀ v ∈ range a, v ∈ f '' uIcc l r → v ∉ D)
    (hx : x ∉ D) (hz : f r ∉ D) :
    ∃ b : Path x (f r), Injective b ∧ range b ⊆ U ∧ CrossesLocally (range b) D ∧
      range b ⊆ range a ∪ f '' uIcc l r := by
  by_cases eq : l = r
  · have e : f r = y := eq ▸ h
    exact ⟨a.cast rfl e,ia,sub,ca,subset_union_left⟩
  let p := Path.segment l r
  have rp : range p = uIcc l r := by rw [Path.range_segment,segment_eq_uIcc]
  have mp : ∀ t, p t ∈ uIcc l r := fun t => rp.subset (mem_range_self _)
  let b : Path y (f r) := ⟨⟨f ∘ p,cf.comp_continuous p.continuous mp⟩,
    (congrArg f p.source).trans h,congrArg f p.target⟩
  have rb : range b = f '' uIcc l r := by
    change range (f ∘ p) = _
    rw [range_comp,rp]
  have ib : Injective b := fun u t e => Path.segment_injective_of_ne eq (fi (mp u) (mp t) e)
  have off : x ∉ range b := by
    rw [rb]
    rintro ⟨w,hw,e⟩
    exact (m w hw).2 e
  obtain ⟨q,iq,sq,cq⟩ := chase ia ib ca (rb.symm ▸ cb)
    (fun v i j => sep v i (rb.subset j)) hx hz off
  rw [rb] at sq
  exact ⟨q,iq,sq.trans (union_subset sub (image_subset_iff.mpr fun t ht => (m t ht).1)),cq,sq⟩

end Surface.Epstein.Position
end

