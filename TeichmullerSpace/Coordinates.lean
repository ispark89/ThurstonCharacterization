/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.RootChart

@[expose] public section
/-! # Oriented source coordinates adapted to the target complex structure -/

open Surface Topology Filter Set
open scoped Manifold ContDiff
namespace Thurston
noncomputable section

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]

/-- An oriented change b to c of charts based at a common point lifts
through every positive power. -/
theorem oriented_change {x : S} {b c : OpenPartialHomeomorph S ℂ}
    (hb : OrientedChart b) (hc : OrientedChart c)
    (bx : x ∈ b.source) (cx : x ∈ c.source) :
    SameOrientation (b x) id (b.symm.trans c) := by
  let a := chartAt Plane x
  have ha : a ∈ atlas Plane S := chart_mem_atlas _ _
  have ax : x ∈ a.source := mem_chart_source _ _
  have h := ((orientedChart_iff _).mp hb a ha x ax bx).symm.trans
    ((orientedChart_iff _).mp hc a ha x ax cx)
  refine (h.chart b.symm (b.map_source bx) (b.left_inv bx)).congr ?_ .rfl
  filter_upwards [b.open_target.mem_nhds (b.map_source bx)] with y hy
  exact b.right_inv hy

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

theorem marking_iff (f : S ≃ₜ X) : IsOrientationPreservingMarking f ↔
    ∀ b ∈ atlas ℂ X, OrientedChart (f.toOpenPartialHomeomorph.trans b) := by
  constructor
  · intro h b hb a ha
    simpa only [OpenPartialHomeomorph.trans_assoc] using h a ha b hb
  · intro h a ha b hb
    simpa only [OpenPartialHomeomorph.trans_assoc] using h b hb a ha

theorem oriented_translate (b : OpenPartialHomeomorph S ℂ) (hb : OrientedChart b) (z : ℂ) :
    OrientedChart (b.trans (Homeomorph.addRight (-z)).toOpenPartialHomeomorph) := by
  apply (orientedChart_iff _).mpr
  intro a ha x hx h
  obtain ⟨L, hl⟩ := (orientedChart_iff _).mp hb a ha x hx h.1
  refine ⟨L, ?_⟩
  filter_upwards [hl] with y hy
  refine ⟨hy.1, ?_⟩
  change b y + -z - (b x + -z) = _
  rw [add_sub_add_right_eq_sub, hy.2]

/-- Adapt the source chart to a prescribed target coordinate j centered
at the critical value. The power identity holds on the entire new chart. -/
theorem adaptPower {f : S → S} {x : S} {d : ℕ} (hx : PowerModel f x d)
    (j : OpenPartialHomeomorph S ℂ) (hj : OrientedChart j)
    (jx : f x ∈ j.source) (jz : j (f x) = 0) :
    ∃ a : OpenPartialHomeomorph S ℂ, x ∈ a.source ∧ OrientedChart a ∧
      ∀ y ∈ a.source, f y ∈ j.source ∧ j (f y) = (a y)^d := by
  obtain ⟨hd, c, b, hc, hb, cx, bx, cz, bz, model⟩ := hx
  let h := b.symm.trans j
  have hs : (0 : ℂ) ∈ h.source := by
    rw [← bz]
    exact ⟨b.map_source bx, show b.symm (b (f x)) ∈ j.source by rwa [b.left_inv bx]⟩
  have h0 : h 0 = 0 := by
    change j (b.symm 0) = 0
    rw [← bz, b.left_inv bx, jz, bz]
  have ho : SameOrientation 0 id h := by
    simpa only [bz] using oriented_change hb hj bx jx
  obtain ⟨e, es, _, he⟩ := rootChart hd h hs h0 ho
  have near : ∀ᶠ y in 𝓝 x, y ∈ c.source ∧ c y ∈ e.source ∧ SameOrientation (c y) id e ∧
      f y ∈ j.source ∧ j (f y) = (e (c y))^d := by
    have t : Tendsto c (𝓝 x) (𝓝 0) := by simpa only [cz] using (c.continuousAt cx).tendsto
    have pow : Tendsto (fun y => c y ^ d) (𝓝 x) (𝓝 0) := by
      simpa only [zero_pow hd.ne'] using t.pow d
    filter_upwards [model, t.eventually he, t (e.open_source.mem_nhds es),
      pow (h.open_source.mem_nhds hs)] with y a v hy ht
    obtain ⟨cy, by', eq⟩ := a
    have eq' : b.symm (c y ^ d) = f y := by rw [← eq, b.left_inv by']
    have jy : b.symm (c y ^ d) ∈ j.source := ht.2
    refine ⟨cy, hy, v.2, eq' ▸ jy, ?_⟩
    rw [v.1]
    exact congrArg j eq'.symm
  obtain ⟨U, hU, op, mem⟩ := mem_nhds_iff.mp near
  let a := (c.trans e).restrOpen U op
  refine ⟨a, ⟨⟨cx, show c x ∈ e.source by rwa [cz]⟩, mem⟩, ?_, fun y hy => (hU hy.2).2.2.2⟩
  apply (orientedChart_iff _).mpr
  intro k hk y hy hya
  have hv := hU hya.2
  exact ((orientedChart_iff _).mp hc k hk y hy hv.1).trans
    (hv.2.2.1.chart c hv.1 rfl)

end
end Thurston
