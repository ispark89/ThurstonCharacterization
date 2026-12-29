/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.BoundedTracks
public import Foundations.TeichmullerSpaces.Hubbard.TrackDisk

@[expose] public section
open Set Topology Filter
noncomputable section
namespace Teichmuller.Hubbard

variable {X W : Type} [TopologicalSpace X] [MetricSpace W]

/-- Local control in either an ordinary coordinate disk or a punctured
coordinate disk with the radial bound for a simple pole. -/
def DiskTrackData (P : Set X) (E : C(↥(Pᶜ : Set X),W)) : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, ∃ (R C : ℝ) (m : Bool)
    (φ : C(↥(U ∩ Pᶜ : Set X), ↥(TrackDisk R m))) (ψ : C(↥(TrackDisk R m), ↥(Pᶜ : Set X))),
    0 < R ∧ 0 ≤ C ∧ (∀ z, (ψ (φ z)).val = z.val) ∧
    (∀ z : ↥(TrackDisk R m), ∀ᶠ w in 𝓝 z, dist (E (ψ w)) (E (ψ z)) ≤
      (if m then C / Real.sqrt ‖z.val‖ else C) * dist w z)

theorem localTrackBound_of_disk_lemma (P : Set X) (E : C(↥(Pᶜ : Set X),W))
    (disk_track : ∀ {R C : ℝ} {m : Bool}, 0 < R → 0 ≤ C → ∀ E : C(↥(TrackDisk R m), W),
      (∀ z : ↥(TrackDisk R m), ∀ᶠ w in 𝓝 z, dist (E w) (E z) ≤
        (if m then C / Real.sqrt ‖z.val‖ else C) * dist w z) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ (a b : ↥(TrackDisk R m)) (p : Path a b),
        ∃ r : Path a b, p.Homotopic r ∧ (r.map E.continuous).length ≤ ENNReal.ofReal B)
    (data : DiskTrackData P E) : LocalTrackBound P E := by
  intro x
  obtain ⟨U,un,R,C,m,φ,ψ,rp,cp,back,lip⟩ := data x
  obtain ⟨B,bp,rep⟩ := disk_track rp cp (E.comp ψ) lip
  refine ⟨U,un,B,bp,?_⟩
  intro a b p hp
  let u : unitInterval → ↥(U ∩ Pᶜ : Set X) := fun t => ⟨(p t).val,hp t,(p t).property⟩
  have cu : Continuous u := (continuous_subtypeVal.comp p.continuous).subtype_mk _
  let v : Path (φ (u 0)) (φ (u 1)) := ⟨⟨φ ∘ u,φ.continuous.comp cu⟩,rfl,rfl⟩
  have eq (t) : ψ (v t) = p t := Subtype.ext (back (u t))
  have e₀ : a = ψ (φ (u 0)) := (p.source.symm.trans (eq 0).symm)
  have e₁ : b = ψ (φ (u 1)) := (p.target.symm.trans (eq 1).symm)
  obtain ⟨r,h,l⟩ := rep _ _ v
  have same : (v.map ψ.continuous).cast e₀ e₁ = p := Path.ext (funext eq)
  have ht := (h.map ψ).pathCast e₀ e₁
  rw [same] at ht
  exact ⟨_,ht,l⟩
end Teichmuller.Hubbard
