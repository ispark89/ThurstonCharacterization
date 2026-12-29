/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.AdmissibleEnergy
public import Foundations.Quasiconformal.Tensor.PreferredBounds

@[expose] public section
open Surface Surface.FiniteType
/-! # Locality of the directional energy and the a.e. Beltrami bound -/
open Set Metric Filter Topology MeasureTheory
noncomputable section
namespace Surface.Weyl

variable {D : Set ℂ} {f : ℂ → ℂ}

private theorem sq_integrable (op : IsOpen D) (c : ContinuousOn f D)
    {s : Set ℂ} (cs : IsCompact s) (i : s ⊆ D) {a : ℂ} (ha : ‖a‖ = 1) :
    ∀ᶠ n in atTop, IntegrableOn (fun z => ‖diff f a n z‖ ^ 2) s := by
  obtain ⟨δ,d,inc⟩ := cs.exists_cthickening_subset_open op i
  filter_upwards [step_limit.mono_right nhdsWithin_le_nhds |>.eventually (gt_mem_nhds d)]
    with n hn
  have shift : MapsTo (fun z => z + step n • a) s D := by
    intro z hz
    apply inc
    apply mem_cthickening_of_dist_le _ z _ s hz
    dsimp only
    rw [add_comm,dist_add_self_left,norm_smul,ha,mul_one,Real.norm_of_nonneg (step_pos n).le]
    exact hn.le
  have cd : ContinuousOn (diff f a n) s :=
    ((c.comp (continuous_id.add continuous_const).continuousOn shift).sub (c.mono i)).const_mul _
  exact (cd.norm.pow 2).integrableOn_compact cs

theorem local_energy_of_cover (op : IsOpen D) (cf : ContinuousOn f D)
    (loc : ∀ x ∈ D, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧ LocalEnergy U f) :
    LocalEnergy D f := by
  intro s hs sub a ha
  let R (n : ℕ) (z : ℂ) := ‖diff f a n z‖ ^ 2
  let P (A : Set ℂ) := ∃ t : Set ℂ, A ⊆ t ∧ IsCompact t ∧ t ⊆ D ∧
    ∃ C : ℝ, ∀ᶠ n in atTop, (∫ z in t, R n z) ≤ C
  have H : P s := by
    refine hs.induction_on (p := P) ?_ ?_ ?_ ?_
    · exact ⟨∅,Subset.rfl,isCompact_empty,empty_subset _,0,Eventually.of_forall fun _ => by simp⟩
    · rintro _ _ i ⟨t,b,c,d,e⟩
      exact ⟨t,i.trans b,c,d,e⟩
    · rintro _ _ ⟨t,b,c,d,C,e⟩ ⟨u,j,l,m,L,w⟩
      refine ⟨t ∪ u,union_subset_union b j,c.union l,union_subset d m,C+L,?_⟩
      filter_upwards [e,w,sq_integrable op cf c d ha,sq_integrable op cf l m ha]
        with n et eu it iu
      refine le_trans (integral_mono_measure (Measure.restrict_union_le t u)
        (Eventually.of_forall fun z => sq_nonneg _) (Integrable.add_measure it iu)) ?_
      rw [integral_add_measure it iu]
      exact add_le_add et eu
    · intro x hx
      obtain ⟨U,o,h,i,en⟩ := loc x (sub hx)
      obtain ⟨r,p,inc⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds h)
      have cp := isCompact_closedBall x r
      exact ⟨_,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x p),
        _,Subset.rfl,cp,inc.trans i,en _ cp inc a ha⟩
  obtain ⟨t,b,c,d,C,e⟩ := H
  refine ⟨C,?_⟩
  filter_upwards [e,sq_integrable op cf c d ha] with n en it
  exact (setIntegral_mono_set it (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ h => b h)).trans en

end Surface.Weyl
namespace Quasiconformal.Tensor
open Surface.Beltrami Weyl
private theorem ae_local {ι : Type} {U : ι → Set ℂ} {D : Set ℂ} {P : ℂ → Prop}
    (op : ∀ i, IsOpen (U i)) (cover : ∀ z ∈ D, ∃ i, z ∈ U i)
    (loc : ∀ i, ∀ᵐ z : ℂ, z ∈ U i → P z) : ∀ᵐ z : ℂ, z ∈ D → P z := by
  rcases isEmpty_or_nonempty ι with empty|inh
  · exact Eventually.of_forall fun z hz => isEmptyElim (cover z hz).choose
  obtain ⟨a,cov⟩ := (HereditarilyLindelofSpace.isLindelof (⋃ i, U i)).indexed_countable_subcover
    U op Subset.rfl
  filter_upwards [ae_all_iff.mpr (fun n => loc (a n))] with z hz zd
  obtain ⟨n,hn⟩ := mem_iUnion.mp (cov (mem_iUnion.mpr (cover z zd)))
  exact hz n hn


theorem admissible_of_local_bound {D : Set ℂ} {f : ℂ → ℂ} {k : ℝ}
    (op : IsOpen D) (loc : ∀ x ∈ D, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧
      Admissible U f ∧ ∀ᵐ z, z ∈ U → bound k f z) :
    Admissible D f ∧ ∀ᵐ z, z ∈ D → ‖dbar (fderiv ℝ f z)‖ ≤ k * ‖dz (fderiv ℝ f z)‖ := by
  choose U o m i a b using fun x : D => loc x x.property
  have c : ContinuousOn f D := fun x hx =>
    ((a ⟨x,hx⟩).1.continuousAt ((o _).mem_nhds (m ⟨x,hx⟩))).continuousWithinAt
  have t := ae_local (D := D) o (fun x hx => ⟨⟨x,hx⟩,m _⟩) b
  exact ⟨⟨c,t.mono fun _ h e => (h e).1,local_energy_of_cover op c
    fun x hx => ⟨_,o _,m ⟨x,hx⟩,i _,(a _).2.2⟩⟩,t.mono fun _ h e => (h e).2⟩

end Quasiconformal.Tensor
end
