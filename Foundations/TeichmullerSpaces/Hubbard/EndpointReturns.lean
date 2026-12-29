/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.GeneralReturns

/-! A regular endpoint of a transverse section can receive at most two
first arrivals, one for each horizontal direction. -/
@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P J : Set X} {q : QuadraticDifferential P}
  {D : Set ℂ} {f : ℂ → X}

/-- First arrivals with the same direction must come from the same
departure, by propagating the germ backwards. -/
theorem FirstReturn.same_start_of_end_germ {x y T S : ℝ}
    (A : FirstReturn D f J x T) (B : FirstReturn D f J y S)
    (od : IsOpen D) (nd : NaturalDevelopment q D f)
    (ev : f =ᶠ[𝓝 (xy T x)] (f ∘ fun z => xy S y+(z-xy T x))) :
    T = S ∧ f (xy 0 x) = f (xy 0 y) := by
  let τ := fun z : ℂ => xy S y+(1:ℂ)*(z-xy T x)
  have act (t : ℝ) : τ (xy t x) = xy (S+(t-T)) y := by simp [τ,xy]; ring
  let m := max 0 (T-S)
  have mt : m ≤ T := max_le A.1.le (by linarith [B.1])
  have m0 : 0 ≤ m := le_max_left _ _
  let E := (fun t : ℝ => xy t x) '' Icc m T
  have conn : IsPreconnected E := isPreconnected_Icc.image _ (by unfold xy; fun_prop)
  have sub : E ⊆ D := by
    rintro _ ⟨t,ht,rfl⟩
    exact A.2.1 _ ⟨m0.trans ht.1,ht.2⟩
  have map : MapsTo τ E D := by
    rintro _ ⟨t,ht,rfl⟩
    rw [act]
    apply B.2.1
    have lm := le_max_right (0:ℝ) (T-S)
    exact ⟨by linarith [ht.1,lm],by linarith [ht.2]⟩
  have eq := (nd.propagate_affine_germ od (s := 1) (by simp)
    (by simpa only [one_mul] using ev) conn
    (show xy T x ∈ E from ⟨T,⟨mt,le_rfl⟩,rfl⟩) sub map
    (show xy m x ∈ E from ⟨m,⟨le_rfl,mt⟩,rfl⟩)).eq_of_nhds
  change f (xy m x) = f (τ (xy m x)) at eq
  rw [act] at eq
  rcases lt_trichotomy T S with h|h|h
  · rw [show m = 0 from max_eq_left (by linarith),show S+(0-T)=S-T by ring] at eq
    exact (B.2.2.2.2 _ ⟨by linarith,by linarith [A.1]⟩ (eq ▸ A.2.2.1)).elim
  · rw [show m=0 by simp [m,h],show S+(0-T)=0 by linarith] at eq
    exact ⟨h,eq⟩
  · rw [show m=T-S from max_eq_right (by linarith),show S+(T-S-T)=0 by ring] at eq
    exact (A.2.2.2.2 _ ⟨by linarith,by linarith [B.1]⟩ (eq.symm ▸ B.2.2.1)).elim

/-- For a fixed endpoint p, the entire set of first-hit departure
coordinates is finite. -/
theorem finite_first_arrivals (od : IsOpen D) (nd : NaturalDevelopment q D f)
    {B : Set ℝ} (inj : InjOn (fun y => f (xy 0 y)) B) (p : X) :
    {y ∈ B | ∃ T, FirstReturn D f J y T ∧ f (xy T y) = p}.Finite := by
  classical
  let E : Set ℝ := {y ∈ B | ∃ T, FirstReturn D f J y T ∧ f (xy T y) = p}
  by_cases emp : E = ∅
  · change E.Finite
    rw [emp]
    exact finite_empty
  obtain ⟨w,hw⟩ := Set.ne_empty_iff_nonempty.symm.mpr emp
  let t (y : E) : ℝ := y.property.2.choose
  have spec (y : E) := y.property.2.choose_spec
  let v : E := ⟨w,hw⟩
  let z (y : E) := xy (t y) y
  have dom (y : E) : z y ∈ D := (spec y).1.2.1 _ ⟨(spec y).1.1.le,le_rfl⟩
  have hit (y : E) : f (z y) = f (z v) := (spec y).2.trans (spec v).2.symm
  choose s ss ev using fun y : E => nd.match_germs nd od od (dom y) (dom v) (hit y)
  have same {y u : E} (e : s y = s u) : y = u := by
    let τ := fun a : ℂ => z u + (a-z y)
    have ct : Continuous τ := by unfold τ; fun_prop
    have tv : τ (z y) = z u := by simp [τ]
    have tc : Tendsto τ (𝓝 (z y)) (𝓝 (z u)) := by rw [← tv]; exact ct.continuousAt
    have eu : ∀ᶠ a in 𝓝 (z y), f (τ a) = f (z v+s u*(τ a-z u)) :=
      tc.eventually (ev u)
    have ef : f =ᶠ[𝓝 (z y)] (f ∘ τ) := by
      filter_upwards [ev y,eu] with a ha hb
      change f a = f (z v+s y*(a-z y)) at ha
      change f a = f (τ a)
      rw [ha,hb,e]
      congr 1
      simp [τ]
    have se : f (xy 0 y) = f (xy 0 u) :=
      ((spec y).1.same_start_of_end_germ (spec u).1 od nd ef).2
    exact Subtype.ext (inj y.property.1 u.property.1 se)
  have fin : Set.Finite ({z : ℂ | z^2 = 1}) := by
    apply (show ({1,-1} : Set ℂ).Finite from (finite_singleton _).insert _).subset
    intro z hz
    rcases sq_eq_one_iff.mp hz with h|h <;> simp [h]
  have efin : (Set.univ : Set E).Finite :=
    fin.of_injOn (fun y _ => ss y) (fun y _ u _ h => same h)
  have : Finite E := Set.finite_univ_iff.mp efin
  exact Set.toFinite E

theorem finite_arrivals_at_endpoints (od : IsOpen D) (nd : NaturalDevelopment q D f)
    {B : Set ℝ} (inj : InjOn (fun y => f (xy 0 y)) B) {V : Set X} (fin : V.Finite) :
    {y ∈ B | ∃ T, FirstReturn D f J y T ∧ f (xy T y) ∈ V}.Finite := by
  apply (fin.biUnion (fun p _ => finite_first_arrivals od nd inj p)).subset
  rintro y ⟨hy,T,ht,hp⟩
  exact mem_iUnion₂.mpr ⟨_,hp,hy,T,ht,rfl⟩

end Teichmuller.Hubbard
