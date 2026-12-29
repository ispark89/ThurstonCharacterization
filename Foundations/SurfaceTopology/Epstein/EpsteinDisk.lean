/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Bigon.SurfaceBigonLift
public import Foundations.SurfaceTopology.Covering.HomotopyDeck
public import Foundations.SurfaceTopology.Annulus.SurfaceAnnulus
@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon Surface.Disk
open Set Function Topology Surface Thurston Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S] {p : ℂ → S}

/-- No deck translate of a compact disk can be strictly inside it.
The orbit of a boundary point would give a nonsurjective injection
of a finite set into itself. -/
theorem no_nesting (cov : IsCoveringMap p) (d : ℂ ≃ₜ ℂ)
    (over : ∀ z, p (d z) = p z)
    (inside : MapsTo d (sphere (0:ℂ) 1) (ball (0:ℂ) 1)) : False := by
  have allin : MapsTo d UnitDisk (ball (0:ℂ) 1) := by
    have kc := isCompact_closedBall (0:ℂ) 1
    obtain ⟨x,hx,mx⟩ := kc.exists_isMaxOn (nonempty_closedBall.mpr zero_le_one)
      d.continuous.norm.continuousOn
    have bd : x ∈ sphere (0:ℂ) 1 := by
      rw [← frontier_closedBall (0:ℂ) one_ne_zero]
      refine ⟨subset_closure hx,fun h => ?_⟩
      have sm := d.isOpenMap.image_interior_subset _ (mem_image_of_mem d h)
      have sub : d '' closedBall (0:ℂ) 1 ⊆ closedBall 0 ‖d x‖ := by
        rintro _ ⟨y,hy,rfl⟩
        rw [mem_closedBall,dist_zero_right]; exact mx hy
      have a := interior_mono sub sm
      by_cases z : ‖d x‖ = 0
      · rw [z,closedBall_zero,interior_singleton] at a
        exact a
      rw [interior_closedBall _ z,mem_ball,dist_zero_right] at a
      exact lt_irrefl _ a
    intro z hz
    have a := inside bd
    rw [mem_ball,dist_zero_right] at a ⊢
    exact lt_of_le_of_lt (mx hz) a
  let K := UnitDisk ∩ p ⁻¹' {p 1}
  have fin : K.Finite := by
    apply ((isCompact_closedBall (0:ℂ) 1).inter_right
      (isClosed_singleton.preimage cov.continuous)).finite
    exact (isDiscrete_iff_discreteTopology.mpr (cov (p 1)).1).mono inter_subset_right
  have := fin.to_subtype
  let f : K → K := fun x => ⟨d x,ball_subset_closedBall (allin x.property.1),
    (over x).trans x.property.2⟩
  have inj : Injective f := fun x y e => Subtype.ext (d.injective (congrArg Subtype.val e))
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj ⟨1,by simp [UnitDisk],rfl⟩
  have e : d x = 1 := congrArg Subtype.val hx
  have h := allin x.property.1
  simp [e] at h

/-- Epstein 1.6 for a round disk in a planar universal covering. -/
theorem disk_projection (cov : IsCoveringMap p) (edge : InjOn p (sphere 0 1)) :
    InjOn p UnitDisk := by
  have clear : Disjoint (ball (0:ℂ) 1) (p ⁻¹' (p '' sphere 0 1)) := by
    apply disjoint_left.mpr
    rintro x hx ⟨y,hy,e⟩
    obtain ⟨d,dy,over⟩ := universal_deck_at cov e
    have off (z : ℂ) (hz : z ∈ sphere (0:ℂ) 1) : ‖d z‖ ≠ 1 := by
      intro h
      have eq := edge (show d z ∈ sphere (0:ℂ) 1 by simpa using h) hz (over z)
      have same := deck_eq_id_of_fixed cov d over eq y
      rw [← dy,same] at hx
      simp at hx hy
      linarith
    apply no_nesting cov d over
    intro z hz
    rw [mem_ball,dist_zero_right]
    by_contra! h
    have sm : ‖d y‖ < 1 := by simpa [dy] using hx
    obtain ⟨a,ha,he⟩ := (isPreconnected_sphere (by simp) (0:ℂ) 1).intermediate_value
      hy hz d.continuous.norm.continuousOn (show (1:ℝ) ∈ _ from ⟨sm.le,h⟩)
    exact off a ha he
  have R : DiskRegion UnitDisk :=
    ⟨Homeomorph.refl _,fun z => by simp [UnitDisk,interior_closedBall _ one_ne_zero]⟩
  apply R.injective_projection cov (K:=p '' sphere 0 1)
  · rw [show frontier UnitDisk = sphere (0:ℂ) 1 from frontier_closedBall _ one_ne_zero]
    exact subset_preimage_image _ _
  · rw [show interior UnitDisk = ball (0:ℂ) 1 from interior_closedBall _ one_ne_zero]; exact clear
  · rw [show frontier UnitDisk = sphere (0:ℂ) 1 from frontier_closedBall _ one_ne_zero]; exact edge

/-- A disk with a specified boundary image. -/
def BoundsDisk (B : Set S) : Prop :=
  ∃ k : C(UnitDisk,S), Injective k ∧ k '' {z | ‖z.val‖ = 1} = B

/-- Epstein 1.7 for a surface equipped with a surjective planar covering.
The plane is used only to round a closed lift by Jordan–Schoenflies. -/
theorem null_disk (cov : IsCoveringMap p) (onto : Surjective p)
    {f : ℝ → S} (hf : Simple f) {x : S} (null : Move ∅ f (fun _ => x)) :
    BoundsDisk (range f) := by
  obtain ⟨z,hz⟩ := onto x
  obtain ⟨u,_,proj,step⟩ := null.common_deck cov hf.cont hf.period
    (continuous_const (y:=z)) (fun _ => hz) (Homeomorph.refl ℂ) (fun _ => rfl) (fun _ => rfl)
  have per : Periodic u 1 := fun t => (step t).symm
  have su : Simple u := ⟨u.continuous,per,fun s t e => hf.inj s t
    ((proj s).symm.trans ((congrArg p e).trans (proj t)))⟩
  have edge : InjOn p (range u) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
    obtain ⟨n,hn⟩ := hf.inj s t ((proj s).symm.trans (e.trans (proj t)))
    rw [hn]; simpa using per.zsmul n t
  obtain ⟨e,round⟩ := round_plane_jordan su.circle
  have rg : e.symm '' sphere (0:ℂ) 1 = range u := by rw [← round]; exact e.toEquiv.symm_image_image _
  have inj : InjOn (p ∘ e.symm) UnitDisk := by
    apply disk_projection (cov.comp_homeomorph e.symm)
    exact edge.comp (e.symm.injective.injOn) (fun t ht => rg ▸ mem_image_of_mem e.symm ht)
  let k : C(UnitDisk,S) := ⟨(p ∘ e.symm) ∘ Subtype.val,
    (cov.continuous.comp e.symm.continuous).comp continuous_subtypeVal⟩
  refine ⟨k,fun a b h => Subtype.ext (inj a.property b.property h),?_⟩
  have bd : (Subtype.val : UnitDisk → ℂ) '' {z | ‖z.val‖ = 1} = sphere 0 1 := by
    ext y
    constructor
    · rintro ⟨z,h,rfl⟩; simpa using (show ‖z.val‖ = 1 from h)
    · intro h
      exact ⟨⟨y,sphere_subset_closedBall h⟩,by simpa using h,rfl⟩
  change ((p ∘ e.symm) ∘ Subtype.val) '' _ = _
  rw [image_comp,bd,image_comp,rg,← range_comp,show p ∘ u = f from funext proj]

omit [T2Space S] in
/-- The map to a capped component kills the second curve as soon
as it kills the first. The project's Free allows reversed parametrizations. -/
theorem collapse_homotopy {M : Type} [TopologicalSpace M] {f g : ℝ → M}
    (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (F : C(M,S)) {x : S} (kill : ∀ t, F (f t) = x) :
    Move ∅ (F ∘ g) (fun _ => x) := by
  obtain ⟨ε,_,H,_,loop,first,last⟩ := free.symm hf.period hg.period
  exact ⟨⟨F ∘ H,F.continuous.comp H.continuous⟩,fun _ => notMem_empty _,
    fun t => congrArg F (loop t),fun t => congrArg F (first t),
    fun t => (congrArg F (last t)).trans (kill _)⟩

theorem capped_disk {M : Type} [TopologicalSpace M] {f g : ℝ → M}
    (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (F : C(M,S)) {x : S} (kill : ∀ t, F (f t) = x)
    (keep : InjOn F (range g)) (cov : IsCoveringMap p) (onto : Surjective p) :
    BoundsDisk (F '' range g) := by
  rw [← range_comp]
  have sg : Simple (F ∘ g) := ⟨F.continuous.comp hg.cont,fun t => congrArg F (hg.period t),
    fun s t e => hg.inj s t (keep (mem_range_self _) (mem_range_self _) e)⟩
  exact null_disk cov onto sg (collapse_homotopy hf hg free F kill)
end Surface.Epstein
end
open Surface.Epstein
#print axioms disk_projection
#print axioms null_disk
#print axioms capped_disk
