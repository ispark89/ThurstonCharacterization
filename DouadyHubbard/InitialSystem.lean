/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import DouadyHubbard.InsertRing
@[expose] public section
open Surface Thurston Thurston.Sphere Set Filter Topology Function
open scoped Manifold OnePoint Thurston.Sphere
noncomputable section
namespace DouadyHubbard.Initial
open SphereQuadratic Surface.Pants Surface.Separation Surface.Annulus Surface.Peripheral
variable {P C W : Set Y} {p q : Y}
set_option maxHeartbeats 1200000
variable {m : ℕ}

private theorem keep (u : Y ≃ₜ Y) (A : Cylinder P)
    (fix : ∀ x ∈ A.region, u x = x) :
    ∃ D : Cylinder (u '' P), D.modulus = A.modulus ∧ D.core = u '' A.core ∧
      D.region = u '' A.region := by
  have av (z) (hz : z ∈ strip A.h) : A.g z ∉ u '' P := by
    have eq := fix _ (mem_image_of_mem A.g hz)
    rw [← eq,u.injective.mem_set_image]
    exact A.avoids z hz
  let D : Cylinder (u '' P) := ⟨A.h,A.c,A.hpos,A.cpos,A.g,A.hol,av,A.embedded⟩
  have eq : EqOn u id A.region := fix
  have sub : A.core ⊆ A.region := by
    rintro _ ⟨t,rfl⟩
    exact ⟨t,by change |(t:ℂ).im| < A.h/2; simpa using half_pos A.hpos,rfl⟩
  refine ⟨D,rfl,?_,?_⟩
  · rw [(eq.mono sub).image_eq,image_id]; rfl
  · rw [eq.image_eq,image_id]; rfl

private theorem build (fin : P.Finite) (hp : p ∈ P) (C : Fin m → Set Y)
    (ess : ∀ i, EssentialCurve P (C i)) (dis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (H : Fin m → ℝ) (pos : ∀ i, 0 < H i) (s : Set (Fin m))
    (ord : ∀ i ∈ s, ∀ j ∉ s, C i ⊆ side (C j) p) :
    ∃ (b : Y ≃ₜ Y) (V : Fin m → Set Y), Positive b ∧
      (∀ i ∈ s, ∃ A : Cylinder (b '' P), A.modulus = H i ∧
        CurveIsotopic (b '' P) A.core (b '' C i) ∧ A.region = b '' V i) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (V i) (V j)) ∧
      (∀ i ∈ s, ∀ j ∉ s, V i ⊆ side (C j) p) := by
  classical
  generalize hn : s.ncard = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases s.eq_empty_or_nonempty with he|hs
    · subst s
      exact ⟨Homeomorph.refl _,fun _ => ∅,Positive.of_marking positiveId,by simp⟩
    obtain ⟨i,hi,maxi⟩ := s.toFinite.exists_maximalFor (fun i => side (C i) p) s hs
    let t := s \ {i}
    have nt : i ∉ t := fun h => h.2 rfl
    have order (k) (hk : k ∈ t) (j) (hj : j ∉ t) : C k ⊆ side (C j) p := by
      by_cases e : j = i
      · subst j
        have sep := dis i k (Ne.symm hk.2)
        by_cases hit : Disjoint (side (C i) p) (C k)
        · obtain ⟨le,inc⟩ := outside (ess i) (ess k) sep (away (ess i) hp) hit
          obtain ⟨x,hx⟩ := point (ess i)
          exact (side_sub p _ (maxi hk.1 le (inc hx)) hx).elim
        obtain ⟨x,hx,hk'⟩ := Set.not_disjoint_iff.mp hit
        rw [show side (C i) p = side (C i) x from connectedComponentIn_eq hx]
        exact (linked (ess k)).subset_connectedComponentIn hk' (disjoint_right.mp sep)
      exact ord k hk.1 j (fun h => hj ⟨h,e⟩)
    have lt : t.ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard (show t ⊂ s from ⟨sdiff_subset,fun h => nt (h hi)⟩) s.toFinite
    obtain ⟨b,V,pb,cyl,sep,guard⟩ := ih _ lt t order rfl
    let W := P ∪ ⋃ j ∈ sᶜ, (side (C j) p)ᶜ
    have cl : IsClosed W := fin.isClosed.union ((sᶜ).toFinite.isClosed_biUnion
      (fun j _ => (open_side (ess j) p).isClosed_compl))
    have wc : Disjoint W (C i) := by
      apply disjoint_right.mpr
      intro x hx h
      rcases h with h|h
      · exact disjoint_left.mp (ess i).2.1 hx h
      obtain ⟨j,hj,hx'⟩ := mem_iUnion₂.mp h
      exact hx' (ord i hi j hj hx)
    obtain ⟨u,pu,fix,A,mod,core,aw,ao⟩ := insert_ring (fin.image b) ((ess i).image b rfl)
      (mem_image_of_mem b hp) (b.isClosedMap W cl) (image_mono (show P ⊆ W from subset_union_left))
      (disjoint_image_of_injective b.injective wc) (pos i)
    have out : b '' side (C i) p = side (b '' C i) (b p) := by
      unfold side
      rw [b.image_connectedComponentIn (away (ess i) hp),b.image_compl]
    let a := b.trans u
    let U := a ⁻¹' A.region
    have clear : Disjoint U (side (C i) p) := by
      apply disjoint_right.mpr
      intro x hx h
      have bx : b x ∈ side (b '' C i) (b p) := by rw [← out]; exact mem_image_of_mem b hx
      change u (b x) ∈ A.region at h
      rw [fix _ bx] at h
      exact disjoint_left.mp ao h bx
    have old (k) (hk : k ∈ t) : Disjoint (V k) U := clear.symm.mono_left (guard k hk i nt)
    let V' := Function.update V i U
    have vi : V' i = U := Function.update_self _ _ _
    have vk (k) (h : k ≠ i) : V' k = V k := Function.update_of_ne h _ _
    have img (X : Set Y) : a '' X = u '' (b '' X) := image_comp (⇑u) (⇑b) X
    refine ⟨a,V',pb.trans pu,?_,?_,?_⟩
    · intro k hk
      rw [img P,img (C k)]
      by_cases h : k = i
      · subst k
        rw [vi]
        exact ⟨A,mod,core,(image_preimage_eq _ a.surjective).symm⟩
      rw [vk k h,img]
      obtain ⟨D,dm,dc,dr⟩ := cyl k ⟨hk,h⟩
      obtain ⟨E,em,ec,er⟩ := keep u D (fun x hx => fix x (by
        rw [← out]; exact image_mono (guard k ⟨hk,h⟩ i nt) (dr ▸ hx)))
      exact ⟨E,em.trans dm,ec.symm ▸ dc.image u rfl,by rw [er,dr]⟩
    · intro k hk j hj ne
      by_cases h : k = i
      · subst k; rw [vi,vk j ne.symm]; exact (old j ⟨hj,ne.symm⟩).symm
      rw [vk k h]
      by_cases l : j = i
      · subst j; rw [vi]; exact old k ⟨hk,h⟩
      rw [vk j l]
      exact sep k ⟨hk,h⟩ j ⟨hj,l⟩ ne
    intro k hk j hj
    by_cases h : k = i
    · subst k; rw [vi]
      intro x hx
      by_contra no
      have xw : x ∈ W := Or.inr (mem_iUnion₂.mpr ⟨j,hj,no⟩)
      exact disjoint_left.mp aw hx (mem_image_of_mem u (mem_image_of_mem b xw))
    rw [vk k h]
    exact guard k ⟨hk,h⟩ j (fun e => hj e.1)

theorem initial_system (fin : P.Finite) (hp : p ∈ P) (C : Fin m → Set Y)
    (ess : ∀ i, EssentialCurve P (C i)) (dis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (H : Fin m → ℝ) (pos : ∀ i, 0 < H i) :
    ∃ b : Y ≃ₜ Y, PositiveMarking b ∧ ∃ A : Fin m → Cylinder (b '' P),
      (∀ i, (A i).modulus = H i ∧ CurveIsotopic (b '' P) (A i).core (b '' C i)) ∧
      ∀ i j, i ≠ j → Disjoint (A i).region (A j).region := by
  obtain ⟨b,V,pb,cyl,sep,_⟩ := build fin hp C ess dis H pos univ (by simp)
  choose A h c r using fun i => cyl i (mem_univ _)
  refine ⟨b,pb.marking,A,fun i => ⟨h i,c i⟩,fun i j ne => ?_⟩
  rw [r,r]
  exact disjoint_image_of_injective b.injective (sep i (mem_univ _) j (mem_univ _) ne)

end DouadyHubbard.Initial
end
