/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinDisk
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Descent of a disk bounded by a closed lift

A deck translate of the lifted boundary which meets the interior of
a disk is disjoint from its frontier. Round it inside this single disk
and use the smaller disk instead. This terminates by counting one
fiber in a compact set, even if the whole cover has no planar chart.
-/

@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon Surface.Disk
open Set Function Topology Surface Thurston Metric
noncomputable section
namespace Surface
open Surface.Curves
variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X]

/-- Plane coordinates on the interior of a disk region. -/
def _root_.Surface.Disk.DiskRegion.planeInterior {B : Set E} (R : DiskRegion B) :
    ℂ ≃ₜ interior B := by
  let j := Set.inclusion (show ball (0:ℂ) 1 ⊆ UnitDisk from ball_subset_closedBall)
  let f := Subtype.val ∘ R.e ∘ j
  have emb : IsEmbedding f := .comp .subtypeVal (R.e.isEmbedding.comp (.inclusion _))
  have rg : range f = interior B := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact (R.interior_eq _).mpr (by
        change ‖z.val‖ < 1; simpa only [mem_ball,dist_zero_right] using z.property)
    · intro hx
      let a := R.e.symm ⟨x,interior_subset hx⟩
      have eq : (R.e a).val = x := by simp [a]
      have h : a.val ∈ ball (0:ℂ) 1 := by
        rw [mem_ball,dist_zero_right]
        exact (R.interior_eq _).mp (by rwa [eq])
      exact ⟨⟨a.val,h⟩,eq⟩
  exact Homeomorph.unitBall.trans (emb.toHomeomorph.trans (Homeomorph.setCongr rg))

namespace Epstein

/-- A simple curve in a planar patch bounds a disk in the same patch. -/
theorem disk_in_patch {U : Set E} (a : ℂ ≃ₜ U) {v : ℝ → E}
    (hv : Simple v) (inside : range v ⊆ U) :
    ∃ h : C(UnitDisk,E), Injective h ∧ h '' {z | ‖z.val‖ = 1} = range v ∧
      range h ⊆ U := by
  let w (t : ℝ) : U := ⟨v t,inside (mem_range_self t)⟩
  have sw : Simple (a.symm ∘ w) :=
    ⟨a.symm.continuous.comp (hv.cont.subtype_mk _),
      fun t => congrArg a.symm (Subtype.ext (hv.period t)),
      fun i j e => hv.inj i j (congrArg (Subtype.val : U → E) (a.symm.injective e))⟩
  obtain ⟨r,rr⟩ := round_plane_jordan sw.circle
  have rg : r.symm '' sphere (0:ℂ) 1 = range (a.symm ∘ w) := by
    rw [← rr]; exact r.toEquiv.symm_image_image _
  let j := (Subtype.val : UnitDisk → ℂ)
  have bd : j '' {z | ‖z.val‖ = 1} = sphere 0 1 := by
    ext z
    refine ⟨?_,fun h => ⟨⟨z,sphere_subset_closedBall h⟩,mem_sphere_zero_iff_norm.mp h,rfl⟩⟩
    rintro ⟨z,hz,rfl⟩; exact mem_sphere_zero_iff_norm.mpr hz
  let k := (Subtype.val : U → E) ∘ a
  have ck := continuous_subtypeVal.comp a.continuous
  refine ⟨⟨k ∘ r.symm ∘ j,ck.comp (r.symm.continuous.comp continuous_subtypeVal)⟩,
    Subtype.val_injective.comp (a.injective.comp (r.symm.injective.comp Subtype.val_injective)),?_,?_⟩
  · change (k ∘ r.symm ∘ j) '' _ = _
    rw [image_comp k,image_comp r.symm j,bd,rg,← range_comp]
    refine congrArg range (funext fun t => ?_)
    exact congrArg Subtype.val (a.apply_symm_apply (w t))
  · rintro _ ⟨x,rfl⟩
    exact (a (r.symm (j x))).property

variable [T2Space E] [ChartedSpace Plane E]

/-- The ambient frontier corresponds exactly to the parameter boundary. -/
theorem disk_frontier {h : C(UnitDisk,E)} (inj : Injective h) :
    frontier (range h) = h '' {z | ‖z.val‖ = 1} := by
  let R := DiskRegion.of_homeomorph (h.continuous.isClosedEmbedding inj).isEmbedding.toHomeomorph
  have inside (z) : h z ∈ interior (range h) ↔ ‖z.val‖ < 1 := R.interior_eq z
  rw [frontier,(isCompact_range h.continuous).isClosed.closure_eq]
  ext y
  constructor
  · rintro ⟨⟨z,rfl⟩,hz⟩
    have le : ‖z.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using z.property
    exact ⟨z,le.antisymm (le_of_not_gt (fun sm => hz ((inside z).mpr sm))),rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨mem_range_self _, fun h => ((inside z).mp h).ne hz⟩

variable [SimplyConnectedSpace E] [T2Space X] {p : E → X}

private theorem descend_bounded (cov : IsCoveringMap p) (n : ℕ) {u : ℝ → E}
    (hu : Simple u) (edge : InjOn p (range u))
    (h : C(UnitDisk,E)) (inj : Injective h) (bd : h '' {z | ‖z.val‖ = 1} = range u)
    (count : (range h ∩ p ⁻¹' {p (u 0)}).ncard ≤ n) : BoundsDisk (p '' range u) := by
  let : LocallyPathConnectedSpace E := ChartedSpace.locallyPathConnectedSpace Plane E
  induction n using Nat.strongRecOn generalizing u h with
  | ind n ih =>
    let B := range h
    have compact : IsCompact B := isCompact_range h.continuous
    have fr : frontier B = range u := (disk_frontier inj).trans bd
    let R := DiskRegion.of_homeomorph (h.continuous.isClosedEmbedding inj).isEmbedding.toHomeomorph
    by_cases clear : Disjoint (interior B) (p ⁻¹' (p '' range u))
    · have proj : InjOn p B := R.injective_projection cov (by rw [fr]; exact subset_preimage_image _ _)
        clear (by rw [fr]; exact edge)
      refine ⟨⟨p ∘ h,cov.continuous.comp h.continuous⟩,
        fun _ _ e => inj (proj (mem_range_self _) (mem_range_self _) e),?_⟩
      change (p ∘ h) '' _ = _
      rw [image_comp,bd]
    obtain ⟨x,hx,y,hy,e⟩ := not_disjoint_iff.mp clear
    obtain ⟨d,dy,over⟩ := universal_deck_at cov e
    let v := d ∘ u
    have sv : Simple v := ⟨d.continuous.comp hu.cont,fun t => congrArg d (hu.period t),
      fun i j eq => hu.inj i j (d.injective eq)⟩
    have img : range v = d '' range u := range_comp _ _
    have px : p '' range v = p '' range u := by
      rw [img,← image_comp,show p ∘ d = p from funext over]
    have ev : InjOn p (range v) := by
      rw [img]
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ eq
      exact congrArg d (edge ha hb ((over a).symm.trans (eq.trans (over b))))
    have inside : range v ⊆ interior B := by
      have split : range v ⊆ interior B ∪ Bᶜ := by
        rw [img]
        rintro _ ⟨z,hz,rfl⟩
        by_cases a : d z ∈ interior B
        · exact Or.inl a
        · right
          intro b
          have m : d z ∈ range u := fr.subset ⟨subset_closure b,a⟩
          have fix := deck_eq_id_of_fixed cov d over (edge m hz (over z)) y
          have yi : y ∈ interior B := (fix.symm.trans dy).symm ▸ hx
          exact (fr.symm.subset hy).2 yi
      have xm : x ∈ range v := by rw [img]; exact ⟨y,hy,dy⟩
      exact (isPreconnected_range sv.cont).subset_left_of_subset_union isOpen_interior
        compact.isClosed.isOpen_compl (disjoint_left.mpr (fun _ i o => o (interior_subset i)))
        split ⟨x,xm,hx⟩
    obtain ⟨k,ki,kbd,sub⟩ := disk_in_patch R.planeInterior sv inside
    have fin : (B ∩ p ⁻¹' {p (u 0)}).Finite := by
      apply (compact.inter_right (isClosed_singleton.preimage cov.continuous)).finite
      exact (isDiscrete_iff_discreteTopology.mpr (cov (p (u 0))).1).mono inter_subset_right
    have smaller : (range k ∩ p ⁻¹' {p (v 0)}).ncard < n := by
      rw [show p (v 0) = p (u 0) from over _]
      refine lt_of_lt_of_le (Set.ncard_lt_ncard ?_ fin) count
      have mem := fr.symm.subset (mem_range_self (f:=u) 0)
      refine Set.ssubset_iff_exists.mpr ⟨inter_subset_inter (sub.trans interior_subset) Subset.rfl,
        u 0,⟨compact.isClosed.closure_eq.subset mem.1,rfl⟩,fun bad => mem.2 (sub bad.1)⟩
    rw [← px]
    exact ih _ smaller sv ev k ki kbd le_rfl

/-- A closed lift bounding a disk descends to an embedded disk.
Only the interior of the given disk needs a plane chart. -/
theorem descend_disk (cov : IsCoveringMap p) {u : ℝ → E} (hu : Simple u)
    (edge : InjOn p (range u)) (disk : BoundsDisk (range u)) :
    BoundsDisk (p '' range u) := by
  obtain ⟨h,inj,bd⟩ := disk
  exact descend_bounded cov _ hu edge h inj bd le_rfl

/-- Reduce the null-homotopic curve problem to the Jordan disk problem
on the universal cover. No global classification of that cover is used. -/
theorem null_disk_cover (cov : IsCoveringMap p) (onto : Surjective p)
    (all : ∀ v : ℝ → E, Simple v → BoundsDisk (range v))
    {f : ℝ → X} (hf : Simple f) {x : X} (null : Move ∅ f (fun _ => x)) :
    BoundsDisk (range f) := by
  let : LocallyPathConnectedSpace E := ChartedSpace.locallyPathConnectedSpace Plane E
  obtain ⟨z,hz⟩ := onto x
  obtain ⟨u,_,proj,step⟩ := null.common_deck cov hf.cont hf.period
    (continuous_const (y:=z)) (fun _ => hz) (Homeomorph.refl E) (fun _ => rfl) (fun _ => rfl)
  have per : Periodic u 1 := fun t => (step t).symm
  have su : Simple u := ⟨u.continuous,per,fun s t e => hf.inj s t
    ((proj s).symm.trans ((congrArg p e).trans (proj t)))⟩
  have edge : InjOn p (range u) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
    obtain ⟨n,hn⟩ := hf.inj s t ((proj s).symm.trans (e.trans (proj t)))
    rw [hn]; simpa using per.zsmul n t
  have h := descend_disk cov su edge (all _ su)
  rwa [← range_comp,show p ∘ u = f from funext proj] at h

end Epstein
end Surface
end
open Surface.Epstein
#print axioms disk_in_patch
#print axioms descend_disk
#print axioms null_disk_cover
