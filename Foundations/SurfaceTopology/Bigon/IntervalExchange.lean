/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Bigon.CutExchange
public import Foundations.SurfaceTopology.Curves.ArcParameters

@[expose] public section
open HyperbolicSurface.Representatives Surface.Separation Surface.Curves
/-! # Exchanging a parametrized interval for an embedded detour -/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval
noncomputable section
namespace Surface.Bigon
open Pants
variable {P D N : Set Y} {f : ℝ → Y} {β : I → Y} {s t : ℝ}

/-- The detour meets the old loop exactly at the endpoints. Removing it
from that loop leaves the two open parameter intervals. -/
private theorem detour_intervals (hf : Simple f)
    (l : β 0 = f s) (r : β 1 = f t)
    (mid : ∀ t : I, 0 < t.val → t.val < 1 → β t ∉ range f)
    (st : s < t) (ts : t < s+1) :
    f '' Ioo s t ∪ f '' Ioo t (s+1) = range f \ range β := by
  have rev := hf.interval_complement (show t-1 < s by linarith) (show s < t-1+1 by linarith)
  rw [sub_add_cancel] at rev
  have endpt {x : Y} (hx : x ∈ range f) (h : x ∈ range β) : x = f s ∨ x = f t := by
    obtain ⟨u,rfl⟩ := h
    rcases u.property.1.eq_or_lt with a|a
    · exact Or.inl ((congrArg β (show u = 0 from Subtype.ext a.symm)).trans l)
    rcases u.property.2.eq_or_lt with b|b
    · exact Or.inr ((congrArg β (show u = 1 from Subtype.ext b)).trans r)
    exact (mid u a b hx).elim
  rw [hf.interval_complement st ts]
  ext x
  constructor
  · rintro (h|h)
    · rw [rev] at h
      refine ⟨h.1,fun m => h.2 ?_⟩
      rcases endpt h.1 m with e|e
      · exact ⟨s,⟨by linarith,le_rfl⟩,e.symm⟩
      · exact ⟨t-1,⟨le_rfl,by linarith⟩,(hf.period.sub_eq t).trans e.symm⟩
    · refine ⟨h.1,fun m => h.2 ?_⟩
      rcases endpt h.1 m with e|e
      · exact ⟨s,⟨le_rfl,st.le⟩,e.symm⟩
      · exact ⟨t,⟨st.le,le_rfl⟩,e.symm⟩
  · rintro ⟨h,m⟩
    by_cases i : x ∈ f '' Icc s t
    · obtain ⟨u,hu,rfl⟩ := i
      exact Or.inl ⟨u,⟨hu.1.lt_of_ne (fun e => m ⟨0,l.trans (congrArg f e)⟩),
        hu.2.lt_of_ne (fun e => m ⟨1,r.trans (congrArg f e.symm)⟩)⟩,rfl⟩
    · exact Or.inr ⟨h,i⟩

/-- A detour disjoint from the second curve and lying in a small unmarked
region gives a strict reduction, with the surviving crossings still transverse. -/
theorem exchange_interval (fin : P.Finite) (hf : Simple f) (ec : EssentialCurve P (range f))
    (cross : CrossesLocally (range f) D) (cb : Continuous β) (ib : Injective β)
    (l : β 0 = f s) (r : β 1 = f t)
    (mid : ∀ t : I, 0 < t.val → t.val < 1 → β t ∉ range f)
    (st : s < t) (ts : t < s+1) (avoid : Disjoint (range β) D)
    (meet : ((f '' Ioo s t) ∩ D).Nonempty) (con : IsPreconnected Nᶜ)
    (small : (f '' Ioo s t) ∪ range β ⊆ N) (outside : ¬ range f ⊆ N)
    (clear : Disjoint N P) :
    ∃ E, CurveIsotopic P (range f) E ∧ CrossesLocally E D ∧ E ∩ D ⊂ range f ∩ D := by
  obtain ⟨u,hu,hv⟩ := exists_between (zero_lt_one : (0:I) < 1)
  have inside : β '' Ioo (0:I) 1 ⊆ side (range f) (β u) := by
    refine (isPreconnected_Ioo.image β cb.continuousOn).subset_connectedComponentIn
      ⟨u,⟨hu,hv⟩,rfl⟩ ?_
    rintro _ ⟨z,hz,rfl⟩
    exact mid z hz.1 hz.2
  obtain ⟨U,V,cut⟩ := sphere_crosscut hf.circle (show β u ∈ (range f)ᶜ from mid u hu hv)
    cb ib (by rw [l]; exact mem_range_self _) (by rw [r]; exact mem_range_self _)
    (fun z a b => inside ⟨z,⟨a,b⟩,rfl⟩)
  refine exchange_detour fin ec cross cut (isPreconnected_Ioo.image f hf.cont.continuousOn)
    (isPreconnected_Ioo.image f hf.cont.continuousOn) (detour_intervals hf l r mid st ts)
    ?_ avoid meet con small outside clear
  intro W hw sub
  have cl := (jordan_arc_complement hw cb ib sub).2
  have hh : β 0 ∈ closure (W \ range β) := by
    rw [cl]
    exact ⟨sub (mem_range_self _),fun h => h.2 (Or.inl rfl)⟩
  exact closure_nonempty_iff.mp ⟨_,hh⟩

end Surface.Bigon
end
