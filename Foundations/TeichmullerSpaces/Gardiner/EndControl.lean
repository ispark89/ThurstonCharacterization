/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.PuncturedLimit
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
@[expose] public section
open Set Filter Topology Metric Surface Function
noncomputable section
namespace Teichmuller.Gardiner
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  {P : Set X}

omit [T2Space X] in
theorem puncture_disk (fin : P.Finite) {x : X} {U : Set X} (nu : U ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsConnected (V \ P) := by
  let c := chartAt ℂ x
  have m : x ∈ c.source := mem_chart_source _ _
  have t := c.map_source m
  have n : c.symm ⁻¹' U ∈ 𝓝 (c x) :=
    c.continuousAt_symm t (by rw [c.left_inv m]; exact nu)
  obtain ⟨r,rp,s⟩ := Metric.mem_nhds_iff.mp (inter_mem (c.open_target.mem_nhds t) n)
  let B := ball (c x) r
  let b : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall (c x) r
  have src : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have tgt : b.target = B := OpenPartialHomeomorph.univBall_target _ rp
  have sub : B ⊆ c.target := fun _ h => (s h).1
  refine ⟨c.symm '' B,(c.symm.isOpen_image_iff_of_subset_source sub).mpr isOpen_ball,
    ⟨_,mem_ball_self rp,c.left_inv m⟩,image_subset_iff.mpr (fun _ h => (s h).2),?_⟩
  let F := c.symm ∘ b
  have bm (z : ℂ) : b z ∈ B := tgt ▸ b.map_source (by rw [src]; trivial)
  have i : Injective F := fun z w e => b.injOn (by rw [src]; trivial) (by rw [src]; trivial)
    (c.symm.injOn (sub (bm z)) (sub (bm w)) e)
  have cf : Continuous F := c.continuousOn_symm.comp_continuous
    (OpenPartialHomeomorph.continuous_univBall _ _) (fun z => sub (bm z))
  have con := (fin.preimage i.injOn).countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  have eq : F '' (F ⁻¹' P)ᶜ = c.symm '' B \ P := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨_,bm z,rfl⟩,hz⟩
    · rintro ⟨⟨z,hz,rfl⟩,h⟩
      have e : F (b.symm z) = c.symm z := congrArg c.symm (b.right_inv (by rwa [tgt]))
      exact ⟨_,show F (b.symm z) ∉ P by rwa [e],e⟩
  rw [← eq]
  exact con.image F cf.continuousOn

variable [CompactSpace X] {Y : Type} [TopologicalSpace Y] {ι : Type}
  {l : Filter ι} {g : ι → (Y ≃ₜ Y)} {j : Y → X}

theorem inverse_trap (fin : P.Finite) (emb : IsOpenEmbedding j) (ran : range j = Pᶜ)
    (lim : Tendsto (fun i => (g i).toContinuousMap) l (𝓝 (Homeomorph.refl Y).toContinuousMap))
    {x : X} {U : Set X} (nu : U ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ᶠ i in l, ∀ y, j y ∈ V → j ((g i).symm y) ∈ U := by
  have a : x ∈ U ∩ (P \ {x})ᶜ := ⟨mem_of_mem_nhds nu,by simp⟩
  obtain ⟨W,o,m,s,_⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) (isOpen_interior (s := U ∩ (P \ {x})ᶜ))
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr
      (inter_mem nu (fin.sdiff.isClosed.isOpen_compl.mem_nhds a.2))))
  have mx := singleton_subset_iff.mp m
  have wu : W ⊆ U := subset_closure.trans (s.trans (interior_subset.trans inter_subset_left))
  obtain ⟨O,oo,mo,so,_⟩ := exists_open_between_and_isCompact_closure isCompact_singleton o m
  obtain ⟨V,vo,vx,vs,con⟩ := puncture_disk fin (oo.mem_nhds (singleton_subset_iff.mp mo))
  have vw := vs.trans (subset_closure.trans so)
  have fr : frontier W ⊆ range j := by
    rw [ran]
    intro z hz h
    exact (interior_subset (s hz.1)).2 ⟨h,fun e => hz.2 (o.interior_eq.symm ▸
      (show z ∈ W from (show z = x from e).symm ▸ mx))⟩
  have cp : IsCompact (j ⁻¹' frontier W) := by
    rw [emb.isInducing.isCompact_iff,image_preimage_eq_of_subset fr]
    exact isClosed_frontier.isCompact
  have avoid : MapsTo (Homeomorph.refl Y).toContinuousMap (j ⁻¹' frontier W) (j ⁻¹' (closure O)ᶜ) :=
    fun y hy h => hy.2 (o.interior_eq.symm ▸ so h)
  have ev := ContinuousMap.tendsto_nhds_compactOpen.mp lim _ cp _
    (isClosed_closure.isOpen_compl.preimage emb.continuous) avoid
  obtain ⟨z,hz,hp⟩ := con.nonempty
  obtain ⟨y,rfl⟩ := (show z ∈ range j by rw [ran]; exact hp)
  have hit := ContinuousMap.tendsto_nhds_compactOpen.mp lim _ (isCompact_singleton (x := y))
    (j ⁻¹' V) (vo.preimage emb.continuous) (by simpa using hz)
  refine ⟨V,vo,vx,vw.trans wu,?_⟩
  filter_upwards [ev,hit] with i away h
  let F := j ∘ (g i).symm
  have eq : j '' (j ⁻¹' V) = V \ P := by rw [image_preimage_eq_inter_range,ran]; rfl
  have c : IsPreconnected (j ⁻¹' V) := emb.isInducing.isPreconnected_image.mp (eq.symm ▸ con.2)
  have cov : F '' (j ⁻¹' V) ⊆ W ∪ (closure W)ᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases m : F t ∈ closure W
    · left
      by_contra n
      have r : j ((g i).symm t) ∈ frontier W := ⟨m,fun e => n (interior_subset e)⟩
      have u : j (g i ((g i).symm t)) ∉ closure O := away r
      rw [Homeomorph.apply_symm_apply] at u
      exact u (subset_closure (vs ht))
    exact Or.inr m
  intro t ht
  apply wu
  by_contra n
  have b : F t ∈ (closure W)ᶜ := (cov ⟨t,ht,rfl⟩).resolve_left n
  have e : F (g i y) = j y := by simp [F]
  obtain ⟨v,_,hv,hn⟩ := (c.image F (emb.continuous.comp (g i).symm.continuous).continuousOn)
    W (closure W)ᶜ o isClosed_closure.isOpen_compl cov
    ⟨_,⟨g i y,h (mem_singleton y),e⟩,vw hz⟩ ⟨_,⟨t,ht,rfl⟩,b⟩
  exact hn (subset_closure hv)

end Teichmuller.Gardiner
end
