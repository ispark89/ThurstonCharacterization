/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinAutoTube

@[expose] public section
open Surface.Annulus
open Set Function Topology Surface Thurston Filter
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] {C A B : Set S}


def Strip.empty (C A : Set S) : Strip C A where
  w := fun _ => 0
  cw := continuous_const
  nn _ := le_rfl
  f z := z.1.val
  cf := continuous_subtypeVal.comp continuous_fst
  zero _ := rfl
  into _ _ h k := (h.not_ge k).elim
  inj _ _ _ _ h k e := ⟨Subtype.ext e,(le_antisymm h.2 h.1).trans (le_antisymm k.1 k.2)⟩

theorem Strip.mem (u : Strip C A) (x) (t) (m : t ∈ Icc 0 (u.w x)) : u.f (x,t) ∈ C ∪ A := by
  rcases eq_or_lt_of_le m.1 with e|l
  · rw [← e,u.zero]
    exact Or.inl x.property
  · exact Or.inr (u.into x t l m.2)

def Patch.extend (p : Patch C A) (u : Strip C A) : Strip C A where
  w x := p.w x + u.w x
  cw := p.cw.add u.cw
  nn x := add_nonneg (p.nn x) (u.nn x)
  f z := if p.w z.1 ≤ z.2 then p.j (u.f (z.1,z.2-p.w z.1)) else p.f z
  cf := Continuous.if_le (p.cj.comp (u.cf.comp (continuous_fst.prodMk
      (continuous_snd.sub (p.cw.comp continuous_fst))))) p.cf (p.cw.comp continuous_fst) continuous_snd
    (by
      rintro ⟨x,t⟩ (h : p.w x = t)
      change p.j (u.f (x,t-p.w x)) = p.f (x,t)
      rw [← h,sub_self,u.zero,p.tip])
  zero x := by
    simp only
    split
    · rename_i h
      rw [le_antisymm h (p.nn x),sub_self,u.zero,p.tip,le_antisymm h (p.nn x),p.zero]
    exact p.zero x
  into x t l h := by
    simp only
    split
    · rename_i m
      rcases eq_or_lt_of_le m with e|k
      · rw [e,sub_self,u.zero,p.tip]
        exact p.into x _ (e.symm ▸ l) le_rfl
      exact p.inside _ (u.into _ _ (sub_pos.mpr k) (by linarith))
    · exact p.into _ _ l (le_of_not_ge (by assumption))
  inj x t y s a b e := by
    have rem {z : C} {r : ℝ} (m : r ∈ Icc 0 (p.w z + u.w z)) (l : p.w z ≤ r) :
        r - p.w z ∈ Icc 0 (u.w z) :=
      ⟨sub_nonneg.mpr l,by linarith [m.2]⟩
    simp only at e
    split_ifs at e with l h h
    · obtain ⟨rfl,g⟩ := u.inj _ _ _ _ (rem a l) (rem b h) (p.ij e)
      exact ⟨rfl,sub_left_inj.mp g⟩
    · exact (p.avoid y s b.1 (lt_of_not_ge h) _ (u.mem _ _ (rem a l)) e.symm).elim
    · exact (p.avoid x t a.1 (lt_of_not_ge l) _ (u.mem _ _ (rem b h)) e).elim
    exact p.inj _ _ _ _ ⟨a.1,le_of_not_ge l⟩ ⟨b.1,le_of_not_ge h⟩ e

theorem assemble_strip (hc : IsCompact C) (p : ∀ x : C, ∃ m : Patch C A, 0 < m.w x) :
    ∃ u : Strip C A, ∀ x, 0 < u.w x := by
  classical
  choose m h using p
  let O (x : C) := {z | 0 < (m x).w z}
  have co : CompactSpace C := isCompact_iff_compactSpace.mp hc
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover O
    (fun x => isOpen_lt continuous_const (m x).cw) (fun y _ => mem_iUnion.mpr ⟨y,h y⟩)
  suffices rec' : ∀ t : Finset C, ∃ u : Strip C A, ∀ x ∈ ⋃ i ∈ t, O i, 0 < u.w x by
    obtain ⟨u,hu⟩ := rec' s
    exact ⟨u,fun x => hu x (hs (mem_univ _))⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨Strip.empty C A,by simp⟩
  | @insert a t _ ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨(m a).extend u,?_⟩
    intro x hx
    change 0 < (m a).w x + u.w x
    obtain ⟨i,hi,ix⟩ := mem_iUnion₂.mp hx
    rcases Finset.mem_insert.mp hi with rfl|k
    · exact add_pos_of_pos_of_nonneg ix (u.nn x)
    exact add_pos_of_nonneg_of_pos ((m a).nn x) (hu _ (mem_iUnion₂.mpr ⟨i,k,ix⟩))

private theorem half_band (h : Strip C A) (w : ∀ x, 0 < h.w x) :
    ∃ g : C × ℝ → S, Continuous g ∧ InjOn g (univ ×ˢ Ici 0) ∧
      (∀ x, g (x,0) = x.val) ∧ ∀ x t, 0 < t → g (x,t) ∈ A := by
  let r (t : ℝ) := Real.arctan t / Real.pi
  have c : Continuous r := Real.continuous_arctan.div_const _
  have pos {t} (p : 0 < t) : 0 < r t := div_pos (Real.arctan_pos.mpr p) Real.pi_pos
  have zero : r 0 = 0 := by simp [r]
  have bound (x : C) (t : ℝ) : h.w x * r t ≤ h.w x := by
    apply mul_le_of_le_one_right (h.nn x)
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith [Real.arctan_lt_pi_div_two t,Real.pi_pos]
  let g (z : C × ℝ) := h.f (z.1,h.w z.1 * r z.2)
  have cg : Continuous g := h.cf.comp (continuous_fst.prodMk
    ((h.cw.comp continuous_fst).mul (c.comp continuous_snd)))
  have inj : InjOn g (univ ×ˢ Ici 0) := by
    have mem (x : C) {t} (p : 0 ≤ t) : h.w x * r t ∈ Icc 0 (h.w x) := by
      refine ⟨mul_nonneg (h.nn x) ?_,bound _ _⟩
      rcases p.eq_or_lt with e|k
      · rw [← e,zero]
      exact (pos k).le
    rintro ⟨x,t⟩ ⟨_,a⟩ ⟨y,u⟩ ⟨_,b⟩ e
    obtain ⟨rfl,m⟩ := h.inj x _ y _ (mem x a) (mem y b) e
    exact Prod.ext rfl (Real.arctan_injective
      ((div_left_inj₀ Real.pi_pos.ne').mp (mul_left_cancel₀ (w x).ne' m)))
  refine ⟨g,cg,?_,fun x => ?_,fun x t p => h.into _ _ (mul_pos (w x) (pos p)) (bound x t)⟩
  · exact inj
  · simp [g,zero,h.zero]

/-- Together the two families of local pushes provide one global bicollar. -/
theorem bicollar_of_patches (hc : Jordan C) (d : Disjoint A B) (e : Disjoint C B)
    (l : ∀ x : C, ∃ m : Patch C A, 0 < m.w x)
    (r : ∀ x : C, ∃ m : Patch C B, 0 < m.w x) : Bicollar C := by
  have k := isCompact_iff_compactSpace.mpr hc.some.symm.compactSpace
  obtain ⟨a,ha⟩ := assemble_strip k l
  obtain ⟨b,hb⟩ := assemble_strip k r
  obtain ⟨f,cf,inf',zf,mf⟩ := half_band a ha
  obtain ⟨g,cg,ing,zg,mg⟩ := half_band b hb
  let F (z : C × ℝ) := if 0 ≤ z.2 then f z else g (z.1,-z.2)
  have cont : Continuous F :=
    Continuous.if_le cf (cg.comp (continuous_fst.prodMk continuous_snd.neg))
      continuous_const continuous_snd (by
        rintro ⟨x,t⟩ (h : (0:ℝ) = t)
        change f (x,t) = g (x,-t)
        rw [← h,neg_zero,zf,zg])
  have sep (x y : C) (t u : ℝ) (p : 0 ≤ t) (q : ¬ 0 ≤ u) :
      f (x,t) ≠ g (y,-u) := by
    intro eq
    have m := eq.symm ▸ mg y (-u) (neg_pos.mpr (lt_of_not_ge q))
    rcases p.eq_or_lt with h|h
    · rw [← h,zf] at m
      exact disjoint_left.mp e x.property m
    exact disjoint_left.mp d (mf x t h) m
  have inj : Injective F := by
    rintro ⟨x,t⟩ ⟨y,u⟩ eq
    simp only [F] at eq
    split_ifs at eq with p q q
    · exact @inf' (x,t) ⟨mem_univ x,p⟩ (y,u) ⟨mem_univ y,q⟩ eq
    · exact (sep x y t u p q eq).elim
    · exact (sep y x u t q p eq.symm).elim
    obtain ⟨a',b'⟩ := Prod.mk.inj
      (@ing (x,-t) ⟨mem_univ x,(neg_pos.mpr (lt_of_not_ge p)).le⟩
        (y,-u) ⟨mem_univ y,(neg_pos.mpr (lt_of_not_ge q)).le⟩ eq)
    exact Prod.ext a' (neg_injective b')
  let m := hc.some.symm.prodCongr (Homeomorph.refl ℝ)
  refine ⟨⟨F ∘ m,cont.comp m.continuous⟩,inj.comp m.injective,?_⟩
  have eq : (fun x : Circle => F (m (x,0))) = Subtype.val ∘ hc.some.symm := by
    funext x
    change F (hc.some.symm x,0) = _
    simp [F,zf]
  change range (fun x : Circle => F (m (x,0))) = _
  rw [eq,range_comp,hc.some.symm.surjective.range_eq,image_univ,Subtype.range_val]

end Surface.Epstein
end
#print axioms Surface.Epstein.bicollar_of_patches
