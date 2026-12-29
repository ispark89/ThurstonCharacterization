/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.GlobalPieces

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {Y : Set X} {g : ℂ → X}

/-- All full horizontal strips carrying a fixed initial germ in Y.
Immersions are allowed so that continuation across a seam is unrestricted. -/
structure BandExtension (q : QuadraticDifferential P) (Y : Set X) (g : ℂ → X) where
  heights : Set ℝ
  op : IsOpen heights
  cv : Convex ℝ heights
  zero : 0 ∈ heights
  f : ℂ → X
  nat : NaturalDevelopment q (im ⁻¹' heights) f
  into : MapsTo f (im ⁻¹' heights) Y
  germ : f =ᶠ[𝓝 (0:ℂ)] g

namespace BandExtension

def domain (A : BandExtension q Y g) := im ⁻¹' A.heights

variable (A B : BandExtension q Y g)
omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem opened : IsOpen A.domain := A.op.preimage continuous_im

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem center : (0:ℂ) ∈ A.domain := A.zero

theorem agree : EqOn A.f B.f (A.domain ∩ B.domain) :=
  holomorphic_eqOn_of_eventuallyEq (A.opened.inter B.opened)
    ((A.cv.linear_preimage imLm).inter (B.cv.linear_preimage imLm)).isPreconnected
    (A.nat.hol.mono inter_subset_left) (B.nat.hol.mono inter_subset_right)
    ⟨A.center,B.center⟩ (A.germ.trans B.germ.symm)

/-- The leading germ determines the values on all common strips. -/
theorem maximal (seed : BandExtension q Y g) :
    ∃ M : BandExtension q Y g, ∀ E : BandExtension q Y g, E.domain ⊆ M.domain := by
  classical
  let H := ⋃ E : BandExtension q Y g, E.heights
  have sub (E : BandExtension q Y g) : E.heights ⊆ H := subset_iUnion _ E
  have ho : IsOpen H := isOpen_iUnion fun E => E.op
  have hc : Convex ℝ H := by
    intro x hx y hy r s hr hs h
    obtain ⟨U,hu⟩ := mem_iUnion.mp hx
    obtain ⟨V,hv⟩ := mem_iUnion.mp hy
    have cv : Convex ℝ (U.heights ∪ V.heights) :=
      (IsPreconnected.union 0 U.zero V.zero U.cv.isPreconnected V.cv.isPreconnected).ordConnected.convex
    exact union_subset (sub U) (sub V) (cv (Or.inl hu) (Or.inr hv) hr hs h)
  let f := fun z : ℂ => if h : ∃ E : BandExtension q Y g, z ∈ E.domain then h.choose.f z else g z
  have eq (E : BandExtension q Y g) {z : ℂ} (hz : z ∈ E.domain) : f z = E.f z := by
    have h : ∃ B : BandExtension q Y g, z ∈ B.domain := ⟨E,hz⟩
    unfold f
    rw [dite_eq_left h]
    exact h.choose.agree E ⟨h.choose_spec,hz⟩
  have loc (E : BandExtension q Y g) {z : ℂ} (hz : z ∈ E.domain) : f =ᶠ[𝓝 z] E.f :=
    (E.opened.eventually_mem hz).mono (fun _ m => eq E m)
  have aux (z : ℂ) (hz : z ∈ im ⁻¹' H) :
      ∃ E : BandExtension q Y g, z ∈ E.domain ∧ f =ᶠ[𝓝 z] E.f := by
    obtain ⟨E,m⟩ := mem_iUnion.mp (show z.im ∈ H from hz)
    exact ⟨E,m,loc E m⟩
  have nf : NaturalDevelopment q (im ⁻¹' H) f := by
    constructor
    · intro z hz
      obtain ⟨E,m,l⟩ := aux z hz
      exact ((E.nat.hol.mdifferentiableAt (E.opened.mem_nhds m)).congr_of_eventuallyEq l).mdifferentiableWithinAt
    · intro z hz
      obtain ⟨E,m,l⟩ := aux z hz
      rw [l.eq_of_nhds]
      exact E.nat.avoids _ m
    intro z hz e he
    obtain ⟨E,m,l⟩ := aux z hz
    have d : e.val ∘ f =ᶠ[𝓝 z] e.val ∘ E.f := l.mono fun _ h => congrArg e.val h
    rw [l.eq_of_nhds,d.deriv_eq]
    exact E.nat.unit z m e (l.eq_of_nhds ▸ he)
  have into : MapsTo f (im ⁻¹' H) Y := by
    intro z hz
    obtain ⟨E,m,l⟩ := aux z hz
    rw [l.eq_of_nhds]; exact E.into m
  exact ⟨⟨H,ho,hc,sub seed seed.zero,f,nf,into,(loc seed seed.center).trans seed.germ⟩,
    fun E => preimage_mono (sub E)⟩

/-- Align and glue a second strip, including sign-reversing overlaps. -/
theorem absorb (mx : ∀ E : BandExtension q Y g, E.domain ⊆ A.domain)
    {J : Set ℝ} (jo : IsOpen J) (jc : Convex ℝ J) {k : ℂ → X}
    (nk : NaturalDevelopment q (im ⁻¹' J) k) (into : MapsTo k (im ⁻¹' J) Y)
    {u v : ℂ} (hu : u ∈ A.domain) (hv : v ∈ im ⁻¹' J) (eq : A.f u = k v) :
    k '' (im ⁻¹' J) ⊆ A.f '' A.domain := by
  classical
  have op := jo.preimage continuous_im
  obtain ⟨s,ss,ev⟩ := A.nat.match_germs nk A.opened op hu hv eq
  let τ := fun z : ℂ => v+s*(z-u)
  let L := (fun t : ℝ => v.im+s.re*(t-u.im)) ⁻¹' J
  have lo : IsOpen L := jo.preimage (by fun_prop)
  have lc : Convex ℝ L := by
    intro a ha b hb r t hr ht h
    have e : v.im+s.re*(r • a+t • b-u.im) =
        r • (v.im+s.re*(a-u.im)) + t • (v.im+s.re*(b-u.im)) := by
      simp only [smul_eq_mul]
      linear_combination (s.re*u.im-v.im)*h
    change v.im+s.re*(r • a+t • b-u.im) ∈ J
    rw [e]
    exact jc ha hb hr ht h
  have dl : im ⁻¹' L = τ ⁻¹' (im ⁻¹' J) := by
    ext z
    rcases sq_eq_one_iff.mp ss with rfl|rfl <;> simp [L,τ]
  have nt : NaturalDevelopment q (im ⁻¹' L) (k ∘ τ) := by
    rw [dl,show τ = fun z => s*(z-(u-s*v)) by
      funext z; dsimp [τ]; linear_combination -v*ss]
    exact nk.affine_precomp op ss
  have ul : u ∈ im ⁻¹' L := by rw [dl]; simpa [τ] using hv
  have ag : EqOn A.f (k ∘ τ) (A.domain ∩ im ⁻¹' L) :=
    holomorphic_eqOn_of_eventuallyEq (A.opened.inter (lo.preimage continuous_im))
      ((A.cv.linear_preimage imLm).inter (lc.linear_preimage imLm)).isPreconnected
      (A.nat.hol.mono inter_subset_left) (nt.hol.mono inter_subset_right) ⟨hu,ul⟩ ev
  let F := fun z => @ite X (z ∈ A.domain) (Classical.propDecidable _) (A.f z) (k (τ z))
  have extA : EqOn F A.f A.domain := fun _ m => ite_eq_left m
  have extL : EqOn F (k ∘ τ) (im ⁻¹' L) := by
    intro z hz
    by_cases h : z ∈ A.domain
    · exact (extA h).trans (ag ⟨h,hz⟩)
    exact ite_eq_right h
  have cv : Convex ℝ (A.heights ∪ L) :=
    (IsPreconnected.union u.im hu ul A.cv.isPreconnected lc.isPreconnected).ordConnected.convex
  have nf : NaturalDevelopment q (im ⁻¹' (A.heights ∪ L)) F :=
    A.nat.glue nt A.opened (lo.preimage continuous_im) ag
  have fy : MapsTo F (im ⁻¹' (A.heights ∪ L)) Y := by
    rintro z (m|m)
    · rw [extA m]; exact A.into m
    rw [extL (show z ∈ im ⁻¹' L from m)]
    exact into (show z ∈ τ ⁻¹' (im ⁻¹' J) by rw [← dl]; exact m)
  have ge : F =ᶠ[𝓝 (0:ℂ)] g :=
    Filter.EventuallyEq.trans ((A.opened.eventually_mem A.center).mono (fun _ m => extA m)) A.germ
  let E : BandExtension q Y g := ⟨_,A.op.union lo,cv,Or.inl A.zero,F,nf,fy,ge⟩
  rintro _ ⟨z,hz,rfl⟩
  let w := u+s*(z-v)
  have tw : τ w = z := by dsimp [τ,w]; linear_combination (z-v)*ss
  have wl : w ∈ im ⁻¹' L := by rw [dl,mem_preimage,tw]; exact hz
  have wa := mx E (a := w) (Or.inr wl)
  exact ⟨w,wa,(extA wa).symm.trans ((extL wl).trans (congrArg k tw))⟩

end BandExtension
end Teichmuller.Hubbard
