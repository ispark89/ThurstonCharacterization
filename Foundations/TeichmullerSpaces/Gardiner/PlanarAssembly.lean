/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SurfaceSmoothing
public import Foundations.TeichmullerSpaces.Gardiner.PlaneOrientation
public import Foundations.TeichmullerSpaces.Gardiner.PlanarGrid

@[expose] public section
open Set Filter Topology Metric Surface Surface.Isotopy Surface.FiniteType Thurston
noncomputable section
namespace Teichmuller.Gardiner

/-- A disk replacement without any prescribed modulus of approximation.
The protected compactum records regularity at earlier stages. -/
def DiskReplacement : Prop :=
  ∀ (e : OpenPartialHomeomorph ℂ ℂ) (z : ℂ) (r : ℝ), 0 < r →
    closedBall z r ⊆ e.source →
    (∀ w ∈ closedBall z r, SameOrientation w id e) →
    ∀ C : Set ℂ, IsCompact C → C ⊆ closedBall z r →
      (∀ w ∈ C, ChartPositive e w) →
      ∃ f : ℂ ≃ₜ ℂ, (∀ w ∉ closedBall z r, f w = w) ∧
        ∀ w ∈ closedBall z (r/2) ∪ C, ChartPositive (e ∘ f) w

namespace DiskReplacement

variable {z : ℂ} {r ρ : ℝ} {e : OpenPartialHomeomorph ℂ ℂ} {C : Set ℂ}

def cores (F : Finset ℂ) (ρ : ℝ) : Set ℂ :=
  ⋃ w ∈ F, closedBall w (ρ/2)

theorem compact_cores (F : Finset ℂ) (ρ : ℝ) : IsCompact (cores F ρ) :=
  F.finite_toSet.isCompact_biUnion fun _ _ => isCompact_closedBall _ _

private theorem supported_maps {g : ℂ ≃ₜ ℂ} {K : Set ℂ} (off : ∀ x ∉ K, g x = x) :
    MapsTo g K K := by
  intro x hx
  by_contra h
  exact h ((g.injective (off _ h)).symm ▸ hx)

/-- Within one family the supports are disjoint. Even with many disks,
every point travels by at most one diameter. -/
theorem disjoint_family (patch : DiskReplacement)
    (sub : closedBall z r ⊆ e.source)
    (pos : ∀ w ∈ closedBall z r, SameOrientation w id e)
    (cp : IsCompact C) (good : ∀ w ∈ C, ChartPositive e w)
    (hp : 0 < ρ) (F : Finset ℂ)
    (inc : ∀ w ∈ F, closedBall w ρ ⊆ closedBall z r)
    (sep : ∀ w ∈ F, ∀ v ∈ F, w ≠ v → 2*ρ < dist w v) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ x, (∀ v ∈ F, x ∉ closedBall v ρ) → g x = x) ∧
      (∀ x, dist (g x) x ≤ 2*ρ) ∧ ∀ w ∈ cores F ρ ∪ C, ChartPositive (e ∘ g) w := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨Homeomorph.refl ℂ,fun _ _ => rfl,fun x => ?_,?_⟩
    · simp [hp.le]
    · simpa [cores] using good
  | @insert w F nw ih =>
    have old (v : ℂ) (hv : v ∈ F) : v ∈ insert w F := Finset.mem_insert.mpr (Or.inr hv)
    have new := Finset.mem_insert_self w F
    obtain ⟨g,away,bound,reg⟩ := ih (fun v hv => inc v (old v hv))
      (fun v hv u hu => sep v (old v hv) u (old u hu))
    have ij := inc w new
    obtain ⟨h,off,act⟩ := patch e w ρ hp (ij.trans sub) (fun _ y => pos _ (ij y))
      (C ∩ closedBall w ρ) (cp.inter_right isClosed_closedBall) inter_subset_right
      (fun _ y => good _ y.1)
    have miss (x : ℂ) (hx : x ∈ closedBall w ρ) (v : ℂ) (hv : v ∈ F) :
        x ∉ closedBall v ρ := by
      intro xv
      have s := sep w new v (old v hv) (fun eq => nw (eq.symm ▸ hv))
      have t := dist_triangle w x v
      rw [dist_comm w x] at t
      linarith [mem_closedBall.mp hx,mem_closedBall.mp xv]
    refine ⟨h.trans g,?_,?_,?_⟩
    · intro x a
      change g (h x) = x
      rw [off x (a w new),away x (fun v hv => a v (old v hv))]
    · intro x
      change dist (g (h x)) x ≤ _
      by_cases hx : x ∈ closedBall w ρ
      · have k := supported_maps off hx
        rw [away _ (miss _ k)]
        linarith [dist_triangle_right (h x) x w,mem_closedBall.mp k,mem_closedBall.mp hx]
      · rw [off x hx]
        exact bound x
    · intro x hx
      have union : cores (insert w F) ρ = closedBall w (ρ/2) ∪ cores F ρ := by
        unfold cores
        rw [Finset.set_biUnion_insert]
      rw [union] at hx
      by_cases xw : x ∈ closedBall w ρ
      · have val : x ∈ closedBall w (ρ/2) ∪ (C ∩ closedBall w ρ) := by
          rcases hx with (hx | hx) | hx
          · exact Or.inl hx
          · obtain ⟨v,hv,xv⟩ := mem_iUnion₂.mp hx
            exact (miss x xw v hv (closedBall_subset_closedBall (half_le_self hp.le) xv)).elim
          · exact Or.inr ⟨hx,xw⟩
        apply (act x val).congr
        have ev : ∀ᶠ y in 𝓝 x, ∀ v : ↥F, h y ∉ closedBall v.val ρ := by
          refine eventually_all.mpr fun v =>
            h.continuous.continuousAt.eventually
              (isClosed_closedBall.isOpen_compl.eventually_mem
                (miss _ (supported_maps off xw) v.val v.property))
        filter_upwards [ev] with y hy
        exact congrArg e (away _ (fun v hv => hy ⟨v,hv⟩))
      · have val : x ∈ cores F ρ ∪ C :=
          hx.imp_left fun y => y.resolve_left fun a =>
            xw (closedBall_subset_closedBall (half_le_self hp.le) a)
        apply (reg x val).congr
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds xw] with y hy
        exact congrArg (e ∘ g) (off y hy)

theorem small_uniform {V : Set C(ℂ,ℂ)} (hv : V ∈ 𝓝 (Homeomorph.refl ℂ).toContinuousMap) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℂ ≃ₜ ℂ, (∀ w, dist (g w) w ≤ δ) → g.toContinuousMap ∈ V := by
  obtain ⟨T,tf,ht,sub⟩ := ContinuousMap.mem_nhds_iff.mp hv
  let := tf.fintype
  have ev : ∀ᶠ δ : ℝ in 𝓝 (0:ℝ), ∀ j : T, cthickening δ j.val.1 ⊆ j.val.2 := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨cp,op,inc⟩ := ht _ _ j.property
    obtain ⟨d,hd,h⟩ := cp.exists_cthickening_subset_open op inc
    filter_upwards [gt_mem_nhds hd] with δ hδ
    exact (cthickening_mono hδ.le _).trans h
  obtain ⟨δ,hδ,hd⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  exact ⟨δ,hd,fun g hg => sub fun K U hu w hw =>
    hδ ⟨(K,U),hu⟩ (mem_cthickening_of_dist_le _ w _ K hw (hg w))⟩


/-- A fixed number of disjoint families removes the need for a displacement
bound in the single disk theorem. Regularity on the old compact set is
the only compatibility required between different colors. -/
theorem controlled (patch : DiskReplacement) : PlanarDiskSmoothing := by
  classical
  intro e z r hr sub pos C cp _ good V hv
  obtain ⟨δ,hd,close⟩ := small_uniform hv
  obtain ⟨ρ,G,hp,tiny,inc,sep,cov⟩ := planar_grid_cover z hr (show 0 < δ/200 by positivity)
  let A (F : Finset (Fin 100)) := (⋃ i ∈ F, cores (G i) ρ) ∪ C
  have act (F : Finset (Fin 100)) :
      ∃ g : ℂ ≃ₜ ℂ, (∀ w ∉ closedBall z r, g w = w) ∧
        (∀ w, dist (g w) w ≤ F.card * (2*ρ)) ∧
        ∀ w ∈ A F, ChartPositive (e ∘ g) w := by
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨Homeomorph.refl ℂ,fun _ _ => rfl,fun x => ?_,?_⟩
      · simp
      · simpa [A] using good
    | @insert i F hi ih =>
      obtain ⟨g,off,bound,reg⟩ := ih
      obtain ⟨src,orient⟩ := positive_precompose sub pos g off
      have ca : IsCompact (A F) :=
        (F.finite_toSet.isCompact_biUnion fun j _ => compact_cores (G j) ρ).union cp
      obtain ⟨h,away,dis,act'⟩ :=
        patch.disjoint_family src orient ca reg hp (G i) (inc i) (sep i)
      refine ⟨h.trans g,?_,?_,?_⟩
      · intro w hw
        change g (h w) = w
        rw [away w (fun v hv m => hw (inc i v hv m)),off _ hw]
      · intro w
        change dist (g (h w)) w ≤ _
        rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        exact (dist_triangle _ (h w) _).trans (add_le_add (bound _) (dis _))
      · have eq : A (insert i F) = cores (G i) ρ ∪ A F := by
          unfold A
          rw [Finset.set_biUnion_insert,union_assoc]
        rw [eq]
        exact act'
  obtain ⟨g,off,bound,reg⟩ := act Finset.univ
  refine ⟨g,close g (fun w => (bound w).trans ?_),off,fun w hw => reg w ?_⟩
  · simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
    linarith
  · refine hw.imp_left fun m => ?_
    obtain ⟨i,v,hv,hx⟩ := cov w m
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,mem_iUnion₂.mpr ⟨v,hv,hx⟩⟩

end DiskReplacement
end Teichmuller.Gardiner
end
