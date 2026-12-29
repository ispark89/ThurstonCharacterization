/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Intersection.CrossingParity

@[expose] public section
open Surface.Bigon Surface.Intersection Surface.Curves
/-! # Innermost return intervals for labelled transverse crossings

The labels are allowed to live on the parametrizing line. In particular
they need not descend to the circle. A paired-return condition permits
minimization by the number of interior meetings. The two different
intersection points downstairs force the selected interval to be
strictly shorter than the period.
-/
open Set Function Surface Thurston Thurston.Sphere Topology Filter
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Separation
open Pants CrossingParity

variable {D : Set Y} {f : ℝ → Y}

/-- Local finiteness of the times at which a lifted parameter meets D,
including intervals much longer than one period. -/
theorem _root_.Surface.Curves.Simple.finite_hits (hf : Simple f) (hd : Nonempty (D ≃ₜ Circle))
    (cross : CrossesLocally (range f) D) (a b : ℝ) : (hits f D a b).Finite := by
  have fin : (Icc a b ∩ f ⁻¹' D).Finite := by
    apply (isCompact_Icc.inter_right ((closed_of_circle hd).preimage hf.cont)).finite
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro t ht
    obtain ⟨W,wo,we⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp cross.discrete
      (f t) ⟨mem_range_self _,ht.2⟩
    obtain ⟨V,vo,vt,vi⟩ := hf.cover.isLocalHomeomorph.isLocallyInjective t
    have wt : f t ∈ W :=
      (show f t ∈ W ∩ (range f ∩ D) by rw [we]; exact mem_singleton _).1
    refine ⟨V ∩ f ⁻¹' W,vo.inter (wo.preimage hf.cont),Subset.antisymm ?_
      (singleton_subset_iff.mpr ⟨⟨vt,wt⟩,ht⟩)⟩
    rintro s ⟨⟨sv,sw⟩,_,sd⟩
    have hw : f s ∈ W ∩ (range f ∩ D) := ⟨sw,mem_range_self _,sd⟩
    rw [we,mem_singleton_iff] at hw
    exact vi sv vt (Subtype.ext hw)
  exact fin.subset (fun _ h => ⟨Ioo_subset_Icc_self h.1,h.2⟩)

/-- An interval between successive meetings has length less than a
period whenever the projected intersection has at least two points. -/
theorem _root_.Surface.Curves.Simple.gap_lt_period (hf : Simple f) (two : (range f ∩ D).Nontrivial)
    {a b : ℝ} (ab : a < b) (empty : ∀ t ∈ Ioo a b, f t ∉ D) :
    b < a + 1 ∧ f a ≠ f b := by
  obtain ⟨_,⟨⟨s,rfl⟩,sd⟩,ne⟩ := two.exists_ne (f a)
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico (zero_lt_one : (0:ℝ) < 1) s a
  have eq := (hf.period.zsmul k).sub_eq s
  have turn : a < s - k • (1:ℝ) :=
    hk.1.lt_of_ne (fun h => ne (eq.symm.trans (congrArg f h.symm)))
  have lt : b < a + 1 := by
    by_contra! large
    exact empty _ ⟨turn,hk.2.trans_le large⟩ (eq.symm ▸ sd)
  refine ⟨lt,?_⟩
  intro e
  obtain ⟨n,hn⟩ := hf.inj b a e.symm
  have lo : (0:ℤ) < n := by
    have : (0:ℝ) < n := by linarith
    exact_mod_cast this
  have hi : n < 1 := by
    have : (n:ℝ) < 1 := by linarith
    exact_mod_cast this
  omega

/-- The minimal-return argument is purely order-theoretic. The relation
may encode membership of two lifts in the same component. It suffices
that a different interior label occurs twice in the same interval. -/
theorem innermost_return (hf : Simple f) (hd : Nonempty (D ≃ₜ Circle))
    (cross : CrossesLocally (range f) D) (two : (range f ∩ D).Nontrivial)
    (R : ℝ → ℝ → Prop) (symm : ∀ s t, R s t → R t s)
    (repeatHit : ∃ a b, a < b ∧ f a ∈ D ∧ f b ∈ D ∧ R a b)
    (paired : ∀ a b, a < b → f a ∈ D → f b ∈ D → R a b →
      ∀ c ∈ Ioo a b, f c ∈ D → ¬R a c →
        ∃ d ∈ Ioo a b, f d ∈ D ∧ c ≠ d ∧ R c d) :
    ∃ a b, a < b ∧ f a ∈ D ∧ f b ∈ D ∧ R a b ∧ (∀ t ∈ Ioo a b, f t ∉ D) ∧
      b < a + 1 ∧ f a ≠ f b := by
  classical
  let good (n : ℕ) := ∃ a b, a < b ∧ f a ∈ D ∧ f b ∈ D ∧ R a b ∧ (hits f D a b).ncard = n
  have ex : ∃ n, good n := by
    obtain ⟨a,b,ab,ad,bd,rel⟩ := repeatHit
    exact ⟨_,a,b,ab,ad,bd,rel,rfl⟩
  obtain ⟨a,b,ab,ad,bd,rel,num⟩ := Nat.find_spec ex
  have minimal (s t : ℝ) (st : s < t) (sd : f s ∈ D) (td : f t ∈ D) (rst : R s t)
      (as' : a ≤ s) (tb : t < b) : False := by
    have sub : hits f D s t ⊆ hits f D a b :=
      fun _ h => ⟨⟨as'.trans_lt h.1.1,h.1.2.trans tb⟩,h.2⟩
    have strict : hits f D s t ⊂ hits f D a b := (ssubset_iff_of_subset sub).mpr
      ⟨t,⟨⟨as'.trans_lt st,tb⟩,td⟩,fun h => lt_irrefl _ h.1.2⟩
    have lower : Nat.find ex ≤ (hits f D s t).ncard :=
      Nat.find_min' ex ⟨s,t,st,sd,td,rst,rfl⟩
    exact (ncard_lt_ncard strict (hf.finite_hits hd cross a b)).not_ge (num ▸ lower)
  have empty : ∀ c ∈ Ioo a b, f c ∉ D := by
    intro c hc cd
    by_cases ac : R a c
    · exact minimal a c hc.1 ad cd ac le_rfl hc.2
    obtain ⟨d,h,dd,ne,rc⟩ := paired a b ab ad bd rel c hc cd ac
    rcases ne.lt_or_gt with lt|lt
    · exact minimal c d lt cd dd rc hc.1.le h.2
    · exact minimal d c lt dd cd (symm _ _ rc) h.1.le hc.2
  exact ⟨a,b,ab,ad,bd,rel,empty,hf.gap_lt_period two ab empty⟩

/-- Label form. A single repeated label already ensures nonempty
intersection. Parity supplies the second projected point, even when
the original pair of times happens to differ by an integer. -/
theorem minimal_return_gap {ι : Type*} (hf : Simple f) (hd : Nonempty (D ≃ₜ Circle))
    (cross : CrossesLocally (range f) D) (L : ℝ → ι)
    (repeatHit : ∃ a b, a < b ∧ f a ∈ D ∧ f b ∈ D ∧ L a = L b)
    (paired : ∀ a b, a < b → f a ∈ D → f b ∈ D → L a = L b →
      ∀ c ∈ Ioo a b, f c ∈ D → L a ≠ L c →
        ∃ d ∈ Ioo a b, f d ∈ D ∧ c ≠ d ∧ L c = L d) :
    ∃ a b, a < b ∧ f a ∈ D ∧ f b ∈ D ∧ L a = L b ∧ (∀ t ∈ Ioo a b, f t ∉ D) ∧
      b < a + 1 ∧ f a ≠ f b := by
  have fin := cross.finite (closed_of_circle hf.circle).isCompact (closed_of_circle hd).isCompact
  obtain ⟨n,hn⟩ := cross.even hf.circle hd
  have ne : (range f ∩ D).Nonempty := by
    obtain ⟨a,_,_,ad,_⟩ := repeatHit
    exact ⟨_,mem_range_self a,ad⟩
  have pos := (ncard_pos fin).mpr ne
  have two : (range f ∩ D).Nontrivial := by
    obtain ⟨s,t,hs,ht,ne⟩ := (one_lt_ncard_iff fin).mp (by omega)
    exact ⟨s,hs,t,ht,ne⟩
  exact innermost_return hf hd cross two (fun s t => L s = L t) (fun _ _ h => h.symm)
    repeatHit paired

end Surface.Separation
end
