/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.ReturnBoxes
public import Foundations.RiemannSurfaces.Flat.GeneralEndpoints
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Data.Set.Finite.Lattice

/-! Local constancy of the first return time on the regular transverse
intervals. The only discontinuities can occur where a trajectory hits an
endpoint of the section or where the regular development terminates. -/

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P J : Set X} {q : QuadraticDifferential P}

def FirstReturn (D : Set ℂ) (f : ℂ → X) (J : Set X) (y T : ℝ) : Prop :=
  0 < T ∧ (∀ t ∈ Icc 0 T, xy t y ∈ D) ∧
  f (xy 0 y) ∈ J ∧ f (xy T y) ∈ J ∧ ∀ t ∈ Ioo 0 T, f (xy t y) ∉ J

omit [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem FirstReturn.unique {D : Set ℂ} {f : ℂ → X} {y T S : ℝ}
    (a : FirstReturn D f J y T) (b : FirstReturn D f J y S) : T = S := by
  rcases lt_trichotomy T S with h|h|h
  · exact (b.2.2.2.2 T ⟨a.1,h⟩ a.2.2.2.1).elim
  · exact h
  · exact (a.2.2.2.2 S ⟨b.1,h⟩ b.2.2.2.1).elim

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
/-- Compactness of a horizontal segment and the two transverse endpoint
germs give an entire neighborhood of starting coordinates with exactly the
same first return time. No bounds on return times are assumed. -/
theorem FirstReturn.stable {D : Set ℂ} {f : ℂ → X} {y T : ℝ}
    (a : FirstReturn D f J y T) (op : IsOpen D) (nat : NaturalDevelopment q D f)
    (closed : IsClosed J)
    (start : ∀ᶠ z in 𝓝 (xy 0 y), f z ∈ J ↔ z.re = 0)
    (back : ∀ᶠ z in 𝓝 (xy T y), f z ∈ J ↔ z.re = T) :
    ∀ᶠ w in 𝓝 y, FirstReturn D f J w T := by
  obtain ⟨U,us,uo,yu⟩ := mem_nhds_iff.mp start
  obtain ⟨V,vs,vo,yv⟩ := mem_nhds_iff.mp back
  let W := D ∩ ((D ∩ f ⁻¹' Jᶜ) ∪ U ∪ V)
  have wo : IsOpen W := op.inter
    (((nat.hol.continuousOn.isOpen_inter_preimage op closed.isOpen_compl).union uo).union vo)
  let F : ℝ × ℝ → ℂ := fun p => xy p.1 p.2
  have fc : Continuous F := by unfold F xy; fun_prop
  have seg : Icc 0 T ×ˢ ({y} : Set ℝ) ⊆ F ⁻¹' W := by
    rintro ⟨t,w⟩ ⟨ht,hw⟩
    change w = y at hw
    subst w
    change t ∈ Icc 0 T at ht
    refine ⟨a.2.1 t ht,?_⟩
    rcases eq_or_lt_of_le ht.1 with h|h
    · exact Or.inl (Or.inr (by subst t; exact yu))
    rcases eq_or_lt_of_le ht.2 with h'|h'
    · exact Or.inr (by subst t; exact yv)
    exact Or.inl (Or.inl ⟨a.2.1 t ht,a.2.2.2.2 t ⟨h,h'⟩⟩)
  obtain ⟨A,B,_,bo,ha,hb,sub⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton (wo.preimage fc) seg
  have e0 : ∀ᶠ w in 𝓝 y, xy 0 w ∈ U := by
    have ct : Continuous (fun w => xy 0 w) := by unfold xy; fun_prop
    exact ct.continuousAt (uo.mem_nhds yu)
  have eT : ∀ᶠ w in 𝓝 y, xy T w ∈ V := by
    have ct : Continuous (fun w => xy T w) := by unfold xy; fun_prop
    exact ct.continuousAt (vo.mem_nhds yv)
  filter_upwards [bo.mem_nhds (hb (mem_singleton y)),e0,eT] with w bw wu wv
  refine ⟨a.1,fun t ht => (sub (show (t,w) ∈ A ×ˢ B from ⟨ha ht,bw⟩)).1,
    (us wu).mpr (by simp [xy]),(vs wv).mpr (by simp [xy]),?_⟩
  intro t ht hit
  have mem : xy t w ∈ W := sub (show (t,w) ∈ A ×ˢ B from ⟨ha (Ioo_subset_Icc_self ht),bw⟩)
  rcases mem.2 with (safe|u)|v
  · exact safe.2 hit
  · exact ht.1.ne' (by simpa [xy] using (us u).mp hit)
  · exact ht.2.ne (by simpa [xy] using (vs v).mp hit)

omit [T2Space X] in
/-- A regular interior hit of an embedded transverse section is precisely
a line in any local developing coordinate. -/
theorem transverse_germ_of_match {D E : Set ℂ} {f g : ℂ → X}
    (nd : NaturalDevelopment q D f) (ng : NaturalDevelopment q E g)
    (od : IsOpen D) (oe : IsOpen E) {T y w : ℝ}
    (ud : xy T y ∈ D) (ve : xy 0 w ∈ E)
    (hit : f (xy T y) = g (xy 0 w))
    (sect : ∀ᶠ z in 𝓝 (xy 0 w), g z ∈ J ↔ z.re = 0) :
    ∀ᶠ z in 𝓝 (xy T y), f z ∈ J ↔ z.re = T := by
  obtain ⟨s,ss,ev⟩ := nd.match_germs ng od oe ud ve hit
  let τ := fun z : ℂ => xy 0 w + s*(z - xy T y)
  have ct : Continuous τ := by unfold τ; fun_prop
  have e : τ (xy T y) = xy 0 w := by simp [τ]
  have sec : ∀ᶠ z in 𝓝 (xy T y), g (τ z) ∈ J ↔ (τ z).re = 0 :=
    ct.continuousAt.tendsto (e.symm ▸ sect)
  filter_upwards [ev,sec] with z eq hz
  change f z = g (τ z) at eq
  rw [eq,hz]
  rcases sq_eq_one_iff.mp ss with hs|hs <;>
    simp [τ,hs,xy,sub_re,sub_eq_zero,eq_comm]

end Teichmuller.Hubbard
