/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.StripCorridor
public import Foundations.SurfaceTopology.Disk.CrosscutCorrection
public import Mathlib.Topology.Subpath

@[expose] public section
open Set Function Metric Topology Filter Surface
open scoped unitInterval
noncomputable section
namespace Surface.Disk

variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- The middle subarc is a genuine proper crosscut, and compact-open
closeness plus a little overlap with the fixed end pieces suffices
for the disk crosscut extension theorem. -/
theorem core_crosscut_extension_eventually {x y : S} (a : Path x y) (ia : Injective a)
    (D : IsotopyCell S) {δ η : ℝ} (dp : 0 < δ) (dl : δ < 1/2) (ep : 0 < η)
    (inter : ∀ t : I, δ < t.val → t.val < 1-δ → a t ∈ interior D.A)
    (ends : ∀ t : I, t.val = δ ∨ t.val = 1-δ → a t ∈ frontier D.A) :
    ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ h : S ≃ₜ S, h.toContinuousMap = g →
      (∀ z ∈ edgeEndPieces a (δ+η), h z = z) →
      ∃ inc : MapsTo h (edgeCore a δ) D.A, ∃ f : UnitDisk ≃ₜ UnitDisk,
        (∀ z : UnitDisk, ‖z.val‖ = 1 → f z = z) ∧
        ∀ z (hz : z ∈ edgeCore a δ), (D.e (f (D.e.symm ⟨h z,inc hz⟩))).val = z := by
  let l : I := ⟨δ,by constructor <;> linarith⟩
  let r : I := ⟨1-δ,by constructor <;> linarith⟩
  have lr : l < r := by change δ < 1-δ; linarith
  let b := a.subpath l r
  have blend (t : I) : (Icc.convexComb l r t).val = δ+(1-2*δ)*t.val := by
    rw [Icc.coe_convexComb]
    change (1-t.val)*δ + t.val*(1-δ) = _
    ring
  have bi : Injective b := by
    intro t s eq
    have q := congrArg Subtype.val (ia eq)
    rw [blend,blend] at q
    apply Subtype.ext
    exact mul_left_cancel₀ (by linarith : 1-2*δ ≠ 0) (add_left_cancel q)
  have rg : range b = edgeCore a δ := a.range_subpath_of_le l r lr.le
  have ins (t : I) (ht : 0 < t.val) (ht' : t.val < 1) : b t ∈ interior D.A := by
    apply inter (Icc.convexComb l r t)
    · rw [blend]
      have := mul_pos (by linarith : 0 < 1-2*δ) ht
      linarith
    · rw [blend]
      have := mul_pos (by linarith : 0 < 1-2*δ) (sub_pos.mpr ht')
      nlinarith
  let α := η/(1-2*δ)
  have ap : 0 < α := div_pos ep (by linarith)
  have hx : a l ∈ frontier D.A := ends l (Or.inl rfl)
  have hy : a r ∈ frontier D.A := ends r (Or.inr rfl)
  filter_upwards [edge_corridor_neighborhood D b hx hy ins ap] with g gc h he hfix
  subst g
  have bfix : ∀ z ∈ edgeEndPieces b α, h z = z := by
    rintro z ⟨t,ht,rfl⟩
    apply hfix
    refine ⟨Icc.convexComb l r t,?_,rfl⟩
    change (Icc.convexComb l r t).val ≤ δ+η ∨ 1-(δ+η) ≤ (Icc.convexComb l r t).val
    change t.val ≤ α ∨ 1-α ≤ t.val at ht
    rw [blend]
    rcases ht with ht|ht
    · left
      have q := (le_div_iff₀ (by linarith : 0 < 1-2*δ)).mp ht
      linarith
    · right
      have q := (le_div_iff₀ (by linarith : 0 < 1-2*δ)).mp
        (show 1-t.val ≤ η/(1-2*δ) from by dsimp [α] at ht; linarith)
      nlinarith
  obtain ⟨inc,ins'⟩ := gc bfix
  have ib : MapsTo h (range b) D.A := by rintro _ ⟨t,rfl⟩; exact inc t
  have fl : h (a l) = a l := hfix _ ⟨l,Or.inl (by change δ ≤ δ+η; linarith),rfl⟩
  have fr : h (a r) = a r := hfix _ ⟨r,Or.inr (by change 1-(δ+η) ≤ 1-δ; linarith),rfl⟩
  obtain ⟨f,ff,fc⟩ := D.crosscut_extension b bi hx hy ins h fl fr ib ins'
  exact ⟨rg ▸ ib,f,ff,fun z hz => fc z (rg.symm ▸ hz)⟩

end Surface.Disk
end
