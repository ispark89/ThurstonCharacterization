/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.SurfaceInvariance
/-!
# Exhausting a surface by planar charts

The planar Schönflies theorem extends the transition map on a compact disk.
Consequently a sequence of charts can be chosen to agree on increasingly
large round disks while their images exhaust the surface.
-/
@[expose] public section
open Surface.Disk Surface.Isotopy Surface.Separation
open Set Function Topology Surface Thurston Metric Filter
noncomputable section
namespace Surface.Epstein.Brown
open Surface.Curves

/-- A disk embedded in the plane with the identity boundary has the standard image. -/
theorem fixed_image {k : UnitDisk → ℂ} (c : Continuous k) (inj : Injective k)
    (fix : ∀ z, ‖z.val‖ = 1 → k z = z.val) : range k = UnitDisk := by
  let : ChartedSpace Plane ℂ := Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.chartedSpace
  let R := DiskRegion.of_homeomorph (c.isClosedEmbedding inj).isEmbedding.toHomeomorph
  have inside (z : UnitDisk) : k z ∈ interior (range k) ↔ ‖z.val‖ < 1 := R.interior_eq z
  have dich (z : UnitDisk) : k z ∈ interior (range k) ∨ ‖k z‖ = 1 := by
    by_cases h : ‖z.val‖ < 1
    · exact Or.inl ((inside z).mpr h)
    have eq : ‖z.val‖ = 1 := le_antisymm (by simpa only [UnitDisk,mem_closedBall,dist_zero_right] using z.property) (le_of_not_gt h)
    exact Or.inr (by rw [fix z eq,eq])
  have kc := isCompact_range c
  let z₀ : UnitDisk := ⟨0,mem_closedBall_self zero_le_one⟩
  have sub : range k ⊆ UnitDisk := by
    obtain ⟨x,⟨z,rfl⟩,mx⟩ := kc.exists_isMaxOn ⟨k z₀,mem_range_self _⟩ continuous_norm.continuousOn
    have m : range k ⊆ closedBall 0 ‖k z‖ := by
      intro x hx
      rw [mem_closedBall,dist_zero_right]
      exact mx hx
    have h : ‖k z‖ = 1 := by
      rcases dich z with hi|h
      · have a := interior_mono m hi
        by_cases hz : ‖k z‖ = 0
        · rw [hz,closedBall_zero,interior_singleton] at a
          exact a.elim
        rw [interior_closedBall _ hz,mem_ball,dist_zero_right] at a
        exact (lt_irrefl _ a).elim
      · exact h
    rwa [h] at m
  have strict : interior (range k) ⊆ ball 0 1 := by
    have h := interior_mono sub
    rwa [interior_closedBall _ one_ne_zero] at h
  have fill : ball (0:ℂ) 1 ⊆ interior (range k) := by
    apply (isConnected_ball zero_lt_one).isPreconnected.subset_left_of_subset_union
      isOpen_interior kc.isClosed.isOpen_compl
    · exact disjoint_left.mpr fun _ hi h => h (interior_subset hi)
    · intro x hx
      by_cases hx' : x ∈ range k
      · obtain ⟨z,rfl⟩ := hx'
        rw [mem_ball,dist_zero_right] at hx
        exact Or.inl ((dich z).resolve_right hx.ne)
      · exact Or.inr hx'
    · have h := (inside z₀).mpr (by simp [z₀])
      exact ⟨_,strict h,h⟩
  refine Subset.antisymm sub ?_
  intro z hz
  have h : ‖z‖ ≤ 1 := by simpa [UnitDisk] using hz
  rcases h.eq_or_lt with eq|lt
  · exact ⟨⟨z,hz⟩,fix _ eq⟩
  · exact interior_subset (fill (by simpa using lt))

/-- Planar Schönflies with a prescribed parametrization on the entire disk. -/
theorem extend_disk {k : UnitDisk → ℂ} (c : Continuous k) (inj : Injective k) :
    ∃ d : ℂ ≃ₜ ℂ, ∀ z : UnitDisk, d z.val = k z := by
  let j : Circle → ℂ := fun z => k ⟨z.val,sphere_subset_closedBall z.property⟩
  have cj : Continuous j := c.comp (continuous_subtypeVal.subtype_mk _)
  have ij : Injective j := fun z w h => Subtype.ext (congrArg (fun z : UnitDisk => z.val) (inj h))
  let b := (cj.isClosedEmbedding ij).isEmbedding.toHomeomorph
  let a : ℂ ≃ₜ Schoenflies.Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let s : Circle ≃ₜ ↥(a '' (sphere 0 1)) := a.image (sphere 0 1)
  let t := a.image (range j)
  let F := s.symm.trans (b.trans t)
  obtain ⟨u,hu⟩ := Schoenflies.jordan_schoenflies_of_homeomorph
    (plane_jordan ⟨s.symm⟩) (plane_jordan ⟨t.symm.trans b.symm⟩) F
  let e := (a.trans u).trans a.symm
  have he (z : Circle) : e z.val = j z := by
    have h := hu (s z)
    change u (a z.val) = (t (b (s.symm (s z)))).val at h
    rw [s.symm_apply_apply] at h
    exact a.symm_apply_eq.mpr h
  let g := e.symm ∘ k
  have cg := e.symm.continuous.comp c
  have ig := e.symm.injective.comp inj
  have edge (z : UnitDisk) (hz : ‖z.val‖ = 1) : g z = z.val :=
    e.symm_apply_eq.mpr (he ⟨z.val,mem_sphere_zero_iff_norm.mpr hz⟩).symm
  have rg : range g = UnitDisk := fixed_image cg ig edge
  let l := (cg.isClosedEmbedding ig).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr rg)
  have fix (z : UnitDisk) (hz : z.val ∈ frontier UnitDisk) : l z = z := by
    rw [frontier_closedBall _ one_ne_zero] at hz
    exact Subtype.ext (edge z (mem_sphere_zero_iff_norm.mp hz))
  obtain ⟨h,hg,_⟩ := extend_closed_homeomorph isClosed_closedBall l fix
  refine ⟨h.trans e,fun z => ?_⟩
  rw [Homeomorph.trans_apply,hg z]
  exact e.apply_symm_apply _

variable {E : Type} [TopologicalSpace E]

/-- Reparametrize a larger chart to agree with a previous chart on a round disk. -/
theorem match_chart {f g : ℂ → E} (ef : IsOpenEmbedding f) (eg : IsOpenEmbedding g)
    {r : ℝ} (hr : 0 < r) (sub : f '' closedBall 0 r ⊆ range g) :
    ∃ h : ℂ → E, IsOpenEmbedding h ∧ range h = range g ∧ EqOn h f (closedBall 0 r) := by
  let d : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero r hr.ne'
  have dr (z : ℂ) : d z ∈ closedBall 0 r ↔ z ∈ UnitDisk := by
    change r • z ∈ closedBall 0 r ↔ z ∈ closedBall 0 1
    rw [mem_closedBall,mem_closedBall,dist_zero_right,dist_zero_right,norm_smul,
      Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_iff_right₀ hr).symm.trans (by simp) |>.symm
  let a : UnitDisk → E := f ∘ d ∘ Subtype.val
  have ca : Continuous a := ef.continuous.comp (d.continuous.comp continuous_subtypeVal)
  have ia : Injective a := ef.injective.comp (d.injective.comp Subtype.val_injective)
  let k := invFun g ∘ a
  have hl (z : UnitDisk) : g (k z) = a z :=
    invFun_eq (sub ⟨_,(dr _).mpr z.property,rfl⟩)
  have hk : g ∘ k = a := funext hl
  have ck : Continuous k := eg.isEmbedding.continuous_iff.mpr (by rw [hk]; exact ca)
  have ik : Injective k := fun x y e => ia ((hl x).symm.trans ((congrArg g e).trans (hl y)))
  obtain ⟨u,hu⟩ := extend_disk ck ik
  let e := d.symm.trans u
  refine ⟨g ∘ e,eg.comp e.isOpenEmbedding,by rw [range_comp,e.surjective.range_eq,image_univ],?_⟩
  intro z hz
  obtain ⟨w,rfl⟩ := d.surjective z
  change g (u (d.symm (d w))) = f (d w)
  rw [d.symm_apply_apply,hu ⟨w,(dr w).mp hz⟩]
  exact hl _

structure Stage (E : Type) [TopologicalSpace E] where
  chart : ℂ → E
  emb : IsOpenEmbedding chart
  r : ℝ
  pos : 0 < r

/-- Each stage can absorb one more compact set without changing the previous disk. -/
theorem step (h : ∀ K : Set E, IsCompact K → ∃ f : ℂ → E, IsOpenEmbedding f ∧ K ⊆ range f)
    (K : Set E) (kc : IsCompact K) (a : Stage E) :
    ∃ b : Stage E, a.r + 1 ≤ b.r ∧ EqOn b.chart a.chart (closedBall 0 a.r) ∧
      K ⊆ b.chart '' ball 0 b.r := by
  have ac := (isCompact_closedBall 0 a.r).image a.emb.continuous
  obtain ⟨g,eg,sub⟩ := h _ (kc.union ac)
  obtain ⟨f,ef,rg,eq⟩ := match_chart a.emb eg a.pos (subset_union_right.trans sub)
  have kf : K ⊆ range f := by rw [rg]; exact subset_union_left.trans sub
  have c : IsCompact (f ⁻¹' K) := ef.isEmbedding.isCompact_iff.mpr
    (by rw [image_preimage_eq_of_subset kf]; exact kc)
  obtain ⟨r,hr⟩ := c.isBounded.subset_ball 0
  let R := max (a.r + 1) r
  have rR : a.r + 1 ≤ R := le_max_left _ _
  refine ⟨⟨f,ef,R,lt_of_lt_of_le (by linarith [a.pos]) rR⟩,rR,eq,?_⟩
  intro y hy
  obtain ⟨z,rfl⟩ := kf hy
  exact ⟨z,ball_subset_ball (le_max_right _ r) (hr hy),rfl⟩

/-- Exhaustion by open planes with compact containment implies the plane. -/
theorem plane [T2Space E] [SecondCountableTopology E] [ChartedSpace Plane E]
    (h : ∀ K : Set E, IsCompact K → ∃ f : ℂ → E, IsOpenEmbedding f ∧ K ⊆ range f) :
    Nonempty (E ≃ₜ ℂ) := by
  have : LocallyCompactSpace E := ChartedSpace.locallyCompactSpace Plane E
  let K := CompactExhaustion.choice E
  obtain ⟨f,ef,_⟩ := h _ isCompact_empty
  let start : Stage E := ⟨f,ef,1,one_pos⟩
  choose next hn using fun (n : ℕ) => step h (K n) (K.isCompact n)
  let u : ℕ → Stage E := Nat.rec start next
  have succ (n : ℕ) : u (n+1) = next n (u n) := rfl
  have inc (n : ℕ) : (u n).r + 1 ≤ (u (n+1)).r := (hn n (u n)).1
  have mono : Monotone fun n => (u n).r :=
    monotone_nat_of_le_succ (fun n => (le_add_of_nonneg_right zero_le_one).trans (inc n))
  have large (n : ℕ) : (n : ℝ) < (u n).r := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact (u 0).pos
    | succ n ih => rw [Nat.cast_succ]; exact (add_lt_add_left ih _).trans_le (inc n)
  have agree {m n : ℕ} (le : m ≤ n) {z : ℂ} (hz : ‖z‖ < (u m).r) :
      (u n).chart z = (u m).chart z := by
    induction n,le using Nat.le_induction with
    | base => rfl
    | succ n mn ih =>
      rw [succ]
      exact ((hn n (u n)).2.1 (show z ∈ closedBall 0 (u n).r by
        rw [mem_closedBall,dist_zero_right]; exact hz.le.trans (mono mn))).trans ih
  choose i hi using fun z : ℂ => exists_nat_gt ‖z‖
  let F := fun z => (u (i z)).chart z
  have local_eq (n : ℕ) (z : ℂ) (hz : ‖z‖ < (u n).r) : F z = (u n).chart z := by
    rcases le_total n (i z) with h'|h'
    · exact agree h' hz
    · exact (agree h' ((hi z).trans (large _))).symm
  have cf : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply (u (i z)).emb.continuous.continuousAt.congr
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖z‖ < (u (i z)).r from (hi z).trans (large _))] with w hw
    exact (local_eq _ _ hw).symm
  have inj : Injective F := by
    intro z w eq
    obtain ⟨n,hn⟩ := exists_nat_gt (max ‖z‖ ‖w‖)
    rw [local_eq n z (((le_max_left _ _).trans_lt hn).trans (large _)),
        local_eq n w (((le_max_right _ _).trans_lt hn).trans (large _))] at eq
    exact (u n).emb.injective eq
  have sur : Surjective F := by
    intro x
    obtain ⟨n,hx⟩ := K.exists_mem x
    obtain ⟨z,hz,he⟩ := (hn n (u n)).2.2 hx
    rw [mem_ball,dist_zero_right] at hz
    exact ⟨z,(local_eq (n+1) z hz).trans he⟩
  have op : IsOpenMap F := fun _ hu => plane_surface_open hu cf.continuousOn inj.injOn
  exact ⟨((Equiv.ofBijective F ⟨inj,sur⟩).toHomeomorphOfContinuousOpen cf op).symm⟩

end Surface.Epstein.Brown
end
open Surface.Epstein
#print axioms Brown.extend_disk
#print axioms Brown.match_chart
#print axioms Brown.plane
