/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.RelativePatch
public import Foundations.TeichmullerSpaces.Hubbard.IsotopyOrientation
public import Mathlib.Topology.Order.IsLUB

@[expose] public section
open Surface Surface.FiniteType Surface.Beltrami Surface.Weyl
open Quasiconformal.Rings Set Filter Topology MeasureTheory
open scoped ComplexConjugate Manifold ContDiff unitInterval
noncomputable section
namespace Quasiconformal.Tensor

variable {X Y Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

private theorem relative_ae_cover {ι : Type} {U : ι → Set ℂ} {D : Set ℂ} {p : ℂ → Prop}
    (op : ∀ i, IsOpen (U i)) (cover : ∀ z ∈ D, ∃ i, z ∈ U i)
    (loc : ∀ i, ∀ᵐ z : ℂ, z ∈ U i → p z) :
    ∀ᵐ z : ℂ, z ∈ D → p z := by
  rcases isEmpty_or_nonempty ι with empty|inh
  · exact Eventually.of_forall fun z hz => isEmptyElim (cover z hz).choose
  obtain ⟨a,cov⟩ := (HereditarilyLindelofSpace.isLindelof (⋃ i, U i)).indexed_countable_subcover
    U op Subset.rfl
  filter_upwards [ae_all_iff.mpr (fun n => loc (a n))] with z hz zd
  obtain ⟨n,hn⟩ := mem_iUnion.mp (cov (mem_iUnion.mpr (cover z zd)))
  exact hz n hn

/-- The exact relative Beltrami bound transfers to every preferred
coordinate of the relative surface homeomorphism. The source charts
are merely a countable open cover; a global planar model is not used. -/
theorem relative_preferred_bounds {g : X ≃ₜ Y} {f : X ≃ₜ Z}
    {μ : Ball X} {ν : Ball X} (gs : Solves μ g) (fs : Solves ν f)
    {K : ℝ} (qc : RingQC K (g.symm.trans f)) {r : ℝ}
    (bd : ∀ p : Param X, ∀ᵐ z : ℂ,
      ‖(ν.val p z-μ.val p z)/(1-conj (μ.val p z)*ν.val p z)‖ ≤ r) :
    ∀ (y : Y) (z : Z), ∀ᵐ w : ℂ, w ∈ (chartAt ℂ y).target →
      (g.symm.trans f) ((chartAt ℂ y).symm w) ∈ (chartAt ℂ z).source →
      bound r (chartAt ℂ z ∘ (g.symm.trans f) ∘ (chartAt ℂ y).symm) w := by
  intro y z
  let b := chartAt ℂ y
  let c := chartAt ℂ z
  let h := g.symm.trans f
  let H := c ∘ h ∘ b.symm
  let V := b.target ∩ (h ∘ b.symm) ⁻¹' c.source
  have opV : IsOpen V := (h.continuous.comp_continuousOn b.symm.continuousOn).isOpen_inter_preimage
    b.open_target c.open_source
  obtain ⟨rr,cc,ii⟩ := qc.patch ((localParam y).hol.mono (show V ⊆ b.target from inter_subset_left))
    (b.symm.injOn.mono inter_subset_left) z (fun _ h => h.2)
  have hd := (rr.admissible opV cc ii).2.1
  obtain ⟨L,qg⟩ := gs.1
  let a (x : X) := chartAt ℂ x
  let W (x : X) := ((a x).target ∩ (g ∘ (a x).symm) ⁻¹' b.source) ∩
    (f ∘ (a x).symm) ⁻¹' c.source
  let G (x : X) := b ∘ g ∘ (a x).symm
  let F (x : X) := c ∘ f ∘ (a x).symm
  have opW (x : X) : IsOpen (W x) := by
    have o : IsOpen ((a x).target ∩ (g ∘ (a x).symm) ⁻¹' b.source) :=
      (g.continuous.comp_continuousOn (a x).symm.continuousOn).isOpen_inter_preimage
        (a x).open_target b.open_source
    exact (f.continuous.comp_continuousOn ((a x).symm.continuousOn.mono inter_subset_left)
      ).isOpen_inter_preimage o c.open_source
  have oG (x : X) {s : Set ℂ} (os : IsOpen s) (sub : s ⊆ W x) : IsOpen (G x '' s) := by
    rw [show G x = b ∘ g ∘ (a x).symm from rfl,image_comp,image_comp]
    exact b.isOpen_image_of_subset_source
      (g.isOpenMap _ ((a x).symm.isOpen_image_of_subset_source os
        (sub.trans (inter_subset_left.trans inter_subset_left))))
      (by rintro _ ⟨w,⟨t,ht,rfl⟩,rfl⟩; exact (sub ht).1.2)
  have cover (w : ℂ) (hw : w ∈ V) : ∃ x, w ∈ G x '' W x := by
    let x := g.symm (b.symm w)
    have sx : x ∈ (a x).source := mem_chart_source _ _
    have ex : (a x).symm (a x x) = x := (a x).left_inv sx
    have eg : g x = b.symm w := g.apply_symm_apply _
    refine ⟨x,a x x,⟨⟨(a x).map_source sx,?_⟩,?_⟩,?_⟩
    · change g ((a x).symm (a x x)) ∈ b.source
      rw [ex,eg]
      exact b.map_target hw.1
    · change f ((a x).symm (a x x)) ∈ c.source
      rw [ex]
      exact hw.2
    · change b (g ((a x).symm (a x x))) = w
      rw [ex,eg,b.right_inv hw.1]
  have loc (x : X) : ∀ᵐ w : ℂ, w ∈ G x '' W x →
      ‖dbar (fderiv ℝ H w)‖ ≤ r * ‖dz (fderiv ℝ H w)‖ := by
    have sub : W x ⊆ (a x).target := inter_subset_left.trans inter_subset_left
    obtain ⟨q,co,inj⟩ := qg.patch ((localParam x).hol.mono sub)
      ((a x).symm.injOn.mono sub) y (fun _ h => h.1.2)
    apply relative_patch_bound (u := μ.val (localParam x)) (v := ν.val (localParam x))
      (opW x) (q.admissible (opW x) co inj) inj (fun os s => oG x os s)
    · intro w hw
      change c (f (g.symm (b.symm (b (g ((a x).symm w)))))) = c (f ((a x).symm w))
      rw [b.left_inv (show g ((a x).symm w) ∈ b.source from hw.1.2),g.symm_apply_apply]
    filter_upwards [gs.2 (localParam x) y,fs.2 (localParam x) z,bd (localParam x),
      Surface.Beltrami.ae_bound (μ.val (localParam x)),
      Surface.Beltrami.ae_bound (ν.val (localParam x))] with w eg ef eb bm bn hw
    have a₁ := eg hw.1.1 hw.1.2
    have a₂ := ef hw.1.1 hw.2
    exact ⟨bm.trans_lt (local_norm μ _),bn.trans_lt (local_norm ν _),
      a₁.2,a₂.1,a₂.2,eb⟩
  filter_upwards [relative_ae_cover (fun x => oG x (opW x) Subset.rfl) cover loc,hd] with w bnd diff hw hsrc
  exact ⟨diff ⟨hw,hsrc⟩,bnd ⟨hw,hsrc⟩⟩

omit [T2Space X] in
/-- A positively marked QC map has a solution tensor whose norm is
bounded by *every* nonnegative preferred-coordinate bound, instead of
choosing an independent tensor for each bound. This avoids assuming
uniqueness of tensors at a vanishing real differential. -/
theorem optimal_tensor_of_preferred_bounds
    {g : X ≃ₜ Z} {K k : ℝ} (qc : RingQC K g) (kn : 0 ≤ k) (kl : k < 1)
    (b : ∀ (x : X) (y : Z), ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target →
      g ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y).source →
      bound k (chartAt ℂ y ∘ g ∘ (chartAt ℂ x).symm) z) :
    ∃ μ : Ball X, Solves μ g ∧ ∀ r : ℝ, 0 ≤ r →
      (∀ (x : X) (y : Z), ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target →
      g ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y).source →
      bound r (chartAt ℂ y ∘ g ∘ (chartAt ℂ x).symm) z) → ‖μ.val‖ ≤ r := by
  let A := {r : ℝ | 0 ≤ r ∧ ∀ (x : X) (y : Z), ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target →
    g ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y).source →
    bound r (chartAt ℂ y ∘ g ∘ (chartAt ℂ x).symm) z}
  have mem : k ∈ A := ⟨kn,b⟩
  have ne : A.Nonempty := ⟨k,mem⟩
  have low : BddBelow A := ⟨0,fun _ h => h.1⟩
  have nn : 0 ≤ sInf A := le_csInf ne (fun _ h => h.1)
  have lt : sInf A < 1 := (csInf_le low mem).trans_lt kl
  obtain ⟨a,_,lim,ha⟩ := exists_seq_tendsto_sInf ne low
  obtain ⟨μ,nμ,sol⟩ := fixed_tensor_of_preferred_bounds g qc nn lt (by
    intro x y
    filter_upwards [ae_all_iff.mpr (fun n => (ha n).2 x y)] with z h hx hy
    refine ⟨(h 0 hx hy).1,?_⟩
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds (lim.mul_const _)
      (fun n => (h n hx hy).2))
  exact ⟨μ,sol,fun r rn br => nμ.trans (csInf_le low ⟨rn,br⟩)⟩

end Quasiconformal.Tensor
end
