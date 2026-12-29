/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinRegion
/-! # Detecting a change of side by a single cut

At a point on the curve the two local side labels change simultaneously,
so their sum modulo two is constant. We sum over finite families of cuts.
At each point this calculation works for every sufficiently large finite
family, with one neighborhood independent of the family. Connectedness
then propagates the calculation without choosing a transverse path.
-/
@[expose] public section
open HyperbolicSurface.Representatives
open Set Function Topology Surface Thurston Filter
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {U D A B : Set S} {ι : Type}

private def bit (A : Set S) (t : S) : ZMod 2 := A.indicator (fun _ => 1) t

private theorem bit_same (d : Split D A B) (c : IsPreconnected U) (s : U ⊆ Dᶜ)
    {x y : S} (a : x ∈ U) (b : y ∈ U) : bit A x = bit A y := by
  rcases choose_side c d.oa d.ob d.dis (s.trans d.cover.symm.subset) with l|r
  · rw [bit,bit,indicator_of_mem (l a),indicator_of_mem (l b)]
  · have no : U ⊆ Aᶜ := fun _ h g => disjoint_left.mp d.dis g (r h)
    rw [bit,bit,indicator_of_notMem (no a),indicator_of_notMem (no b)]

private theorem bit_pair (d : Split D A B) {L R T : Set S} {z : S} (h : z ∈ D)
    (n : T ∈ 𝓝 z) (l : IsConnected L) (r : IsConnected R)
    (m : L ∪ R = T \ D) :
    ∃ a : ZMod 2, (∀ t ∈ L, bit A t = a) ∧ (∀ t ∈ R, bit A t = a + 1) := by
  have left {t} (u : t ∈ A) : bit A t = 1 := indicator_of_mem u _
  have right {t} (u : t ∈ B) : bit A t = 0 :=
    indicator_of_notMem (fun v => disjoint_left.mp d.dis v u) _
  rcases d.match_sides l.isPreconnected r.isPreconnected
    (by rw [m]; exact fun _ k => k.2) h
    (by rw [m]; exact inter_mem (mem_nhdsWithin_of_mem_nhds n) self_mem_nhdsWithin) with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨1,fun _ i => left (a i),fun _ i => (right (b i)).trans (by decide)⟩
  · exact ⟨0,fun _ i => right (a i),fun _ i => (left (b i)).trans (by decide)⟩

private theorem propagate (d : Split D A B) (c : IsPreconnected U)
    (g : Finset ι → S → ZMod 2)
    (near : ∀ z ∈ U, ∃ T ∈ 𝓝 z, ∀ᶠ F in atTop, ∃ a, ∀ t ∈ T, t ∉ D → g F t = a)
    {x y : S} (hx : x ∈ U ∩ A) (hy : y ∈ U ∩ B) :
    ∀ᶠ F in atTop, g F x = g F y := by
  let E (z : S) (F : Finset ι) (a : ZMod 2) := ∀ᶠ t in 𝓝[Dᶜ] z, g F t = a
  let P (z w : S) := ∀ᶠ F in atTop, ∃ a, E z F a ∧ E w F a
  have near' : ∀ z ∈ U, ∀ᶠ w in 𝓝[U] z, P z w := by
    intro z hz
    obtain ⟨T,n,hn⟩ := near z hz
    obtain ⟨O,s,o,p⟩ := mem_nhds_iff.mp n
    filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds p)] with w hw
    apply hn.mono
    rintro F ⟨a,k⟩
    have u {q} (hq : q ∈ O) : E q F a := by
      filter_upwards [inter_mem_nhdsWithin Dᶜ (o.mem_nhds hq)] with t ht
      exact k _ (s ht.2) ht.1
    exact ⟨a,u p,u hw⟩
  have tr : ∀ u v w, u ∈ U → v ∈ U → w ∈ U → P u v → P v w → P u w := by
    intro u v w _ _ _ p q
    have : (𝓝[Dᶜ] v).NeBot := by
      apply mem_closure_iff_nhdsWithin_neBot.mp
      by_cases m : v ∈ D
      · exact closure_mono d.off (frontier_subset_closure (d.fa.symm.subset m))
      · exact subset_closure m
    apply (p.and q).mono
    rintro F ⟨⟨a,l,k⟩,b,h,r⟩
    obtain ⟨t,u',v'⟩ := (k.and h).exists
    exact ⟨a,l,(v'.symm.trans u') ▸ r⟩
  have p : P x y := c.induction₂ P near' tr
    (fun _ _ _ _ q => q.mono (by rintro F ⟨a,k,l⟩; exact ⟨a,l,k⟩)) hx.1 hy.1
  apply p.mono
  rintro F ⟨a,k,l⟩
  exact (k.self_of_nhdsWithin (d.off hx.2)).trans
    (l.self_of_nhdsWithin (d.symm.off hy.2)).symm

variable [T2Space S] [ChartedSpace Plane S]

/-- If two points of a region lie on opposite sides of a Jordan curve,
some single cut along its trace in the region separates them. -/
theorem detects (r : Region U) (d : Split D A B) (j : Jordan D)
    (V W : ι → Set S) (v : ∀ i, Region (V i)) (_w : ∀ i, Region (W i))
    (dis : ∀ i, Disjoint (V i) (W i))
    (seam : ∀ i, V i ∪ W i = U \ (frontier (V i) ∩ U))
    (sub : ∀ i, frontier (V i) ∩ U ⊆ D)
    (uniq : ∀ x ∈ D ∩ U, ∃ i, x ∈ frontier (V i) ∧ (∀ k, x ∈ frontier (V k) → k = i) ∧
      ∀ᶠ y in 𝓝 x, y ∈ D → y ∈ frontier (V i))
    {x y : S} (hx : x ∈ U ∩ A) (hy : y ∈ U ∩ B) :
    ∃ i, (x ∈ V i ∧ y ∈ W i) ∨ (x ∈ W i ∧ y ∈ V i) := by
  classical
  let g (F : Finset ι) (t : S) := bit A t + ∑ i ∈ F, bit (V i) t
  have near : ∀ z ∈ U, ∃ T ∈ 𝓝 z, ∀ᶠ F in atTop, ∃ a, ∀ t ∈ T, t ∉ D → g F t = a := by
    intro z hz
    by_cases m : z ∈ D
    · obtain ⟨i,hit,_,n⟩ := uniq z ⟨m,hz⟩
      obtain ⟨O,hO,sm,c⟩ := r.small (subset_closure hz) n
      have q := inter_mem hO (r.op.mem_nhds hz)
      obtain ⟨T,L,R,o,p,s,_,_,l,h,_,e,_,_⟩ := j.sides m q
      have e' : L ∪ R = T \ frontier (V i) := by
        rw [e]
        exact Set.ext (fun t => ⟨fun u => ⟨u.1,fun k => u.2 (sub i ⟨k,(s u.1).2⟩)⟩,
          fun u => ⟨u.1,fun k => u.2 (sm (s u.1).1 k)⟩⟩)
      obtain ⟨a,al,ar⟩ := bit_pair d m (o.mem_nhds p) l h e
      obtain ⟨b,bl,br⟩ := bit_pair (v i).split hit (o.mem_nhds p) l h e'
      refine ⟨T,o.mem_nhds p,?_⟩
      filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with F hF
      have fi := Finset.singleton_subset_iff.mp hF
      refine ⟨(a+b) + ∑ k ∈ F.erase i, bit (V k) z,?_⟩
      intro t ht nt
      have ab : bit A t + bit (V i) t = a+b := by
        rcases e.symm.subset ⟨ht,nt⟩ with u|u
        · rw [al t u,bl t u]
        · rw [ar t u,br t u,add_add_add_comm,show (1:ZMod 2) + 1 = 0 by decide,add_zero]
      unfold g
      rw [← F.add_sum_erase _ fi,← add_assoc,ab]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      apply bit_same (v k).split c _ (s ht) (s p)
      intro u hu ku
      have ui := sm hu.1 (sub k ⟨ku,hu.2⟩)
      obtain ⟨a,_,one,_⟩ := uniq u ⟨sub k ⟨ku,hu.2⟩,hu.2⟩
      exact (Finset.mem_erase.mp hk).1 ((one k ku).trans (one i ui).symm)
    · obtain ⟨T,n,s,c⟩ := r.small (subset_closure hz) (j.compact.isClosed.isOpen_compl.mem_nhds m)
      have q := inter_mem n (r.op.mem_nhds hz)
      refine ⟨T ∩ U,q,Eventually.of_forall fun F => ⟨g F z,?_⟩⟩
      intro t ht _
      unfold g
      rw [bit_same d c (inter_subset_left.trans s) ht (mem_of_mem_nhds q)]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => bit_same (v i).split c
        (fun _ h k => s h.1 (sub i ⟨k,h.2⟩)) ht (mem_of_mem_nhds q))
  obtain ⟨F,hF⟩ := (propagate d r.con.isPreconnected g near hx hy).exists
  have separated : ∃ i, bit (V i) x ≠ bit (V i) y := by
    by_contra! eq
    have sums : (∑ i ∈ F, bit (V i) x) = ∑ i ∈ F, bit (V i) y :=
      Finset.sum_congr rfl (fun i _ => eq i)
    unfold g at hF
    rw [sums] at hF
    have ne : bit A x = bit A y := add_right_cancel hF
    rw [bit,bit,indicator_of_mem hx.2,indicator_of_notMem
      (show y ∉ A from fun k => disjoint_left.mp d.dis k hy.2)] at ne
    exact one_ne_zero ne
  obtain ⟨i,h⟩ := separated
  have left : x ∈ V i ∪ W i := (seam i).symm.subset ⟨hx.1,fun k => d.off hx.2 (sub i k)⟩
  have right : y ∈ V i ∪ W i := (seam i).symm.subset ⟨hy.1,fun k => d.symm.off hy.2 (sub i k)⟩
  refine ⟨i,?_⟩
  rcases left with a|a <;> rcases right with b|b
  · exact (h (by rw [bit,bit,indicator_of_mem a,indicator_of_mem b])).elim
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨a,b⟩
  · have no : W i ⊆ (V i)ᶜ := fun _ k l => disjoint_left.mp (dis i) l k
    exact (h (by rw [bit,bit,indicator_of_notMem (no a),indicator_of_notMem (no b)])).elim

end Surface.Epstein
end

