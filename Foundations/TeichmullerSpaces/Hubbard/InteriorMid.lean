/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.MidRule
public import Foundations.TeichmullerSpaces.Hubbard.LocalFlatBound
public import Foundations.TeichmullerSpaces.Hubbard.ShorteningGrid

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology Complex
open RiemannSurface.Flat Teichmuller.Extremal
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Hubbard

/-- Pull back the shortening data along the retraction, choosing the original point
itself as its own midpoint even off the retract. -/
private theorem pin_shortening {X : Type} {Y : Set X} (y : ↥Y) (B : ShorteningData ↥Y) :
    ∃ C : ShorteningData X, C.d = (fun a b => B.d (pin y a) (pin y b)) ∧
      ∀ a ∈ Y, ∀ b ∈ Y, C.mid a b = (B.mid (pin y a) (pin y b)).val := by
  classical
  let m := fun a b : X => if a = b then a else (B.mid (pin y a) (pin y b)).val
  have pm (a b : X) : pin y (m a b) = B.mid (pin y a) (pin y b) := by
    by_cases e : a = b
    · subst b; simp [m,B.same]
    simp [m,e]
  refine ⟨⟨fun a b => B.d (pin y a) (pin y b),m,B.ρ,B.pos,fun _ _ => B.nonneg _ _,
    fun _ => B.refl _,fun _ _ => B.symm _ _,fun _ _ _ => B.triangle _ _ _,?_,
    fun a => by simp [m]⟩,rfl,?_⟩
  · intro a b c e
    rw [pm,pm]
    exact B.avg _ _ _ _
  intro a ha b _
  change m a b = _
  by_cases h : a = b
  · subst b; simp [m,B.same,pin_val y ha]
  simp [m,h]

private theorem box_le_stretch {K : ℝ} (kp : 0 < K) (w : ℂ) :
    max |w.re| (1/K * |w.im|) ≤ ‖stretch 1 (1/K) w‖ := by
  apply max_le
  · simpa [stretch_apply] using abs_re_le_norm (stretch 1 (1/K) w)
  simpa [stretch_apply,abs_mul,abs_of_pos kp] using abs_im_le_norm (stretch 1 (1/K) w)

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  {P : Set X} {q : QuadraticDifferential P} {K : ℝ}

/-- Shortening on an excised surface suffices for compact sets in its interior.
The horizontal coordinate rule gives the exact speed, while domination by the
global flat distance follows from testing truncated local distances. -/
theorem interior_mid [CompactSpace X] (kp : 0 < K) {A Y : Set X} (ay : A ⊆ interior Y)
    (B : ShorteningData ↥Y) (loc : ∀ x : ↥Y, ∃ V ∈ 𝓝 x, LocalMid B.d B.mid V)
    (rule : ∀ x : ↥Y, x.val ∈ interior Y → MidRule q K B.d B.mid x) :
    ∃ B : ShorteningData X,
    (∀ x ∈ A, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, B.d a b ≤ flatDist q K a b) ∧
    (∀ {D : Set ℂ} {f : ℂ → X}, IsOpen D → NaturalDevelopment q D f →
      ∀ z ∈ D, f z ∈ A → ∃ U ∈ 𝓝 z, ∀ u ∈ U, ∀ v ∈ U, u.im = v.im →
      B.d (f u) (f v) = |v.re-u.re| ∧ B.mid (f u) (f v) = f ((u+v)/2)) := by
  by_cases ne : A.Nonempty
  case neg =>
    refine ⟨⟨fun _ _ => 0,fun a _ => a,1,one_pos,fun _ _ => le_rfl,fun _ => rfl,
      fun _ _ => rfl,by intros; simp,by intros; simp,fun _ => rfl⟩,
      fun x hx => (ne ⟨x,hx⟩).elim,?_⟩
    intro D f op nf z hz ha
    exact (ne ⟨_,ha⟩).elim
  obtain ⟨x₀,h₀⟩ := ne
  let y : ↥Y := ⟨x₀,interior_subset (ay h₀)⟩
  obtain ⟨C,cd,cm⟩ := pin_shortening y B
  have coord {D : Set ℂ} {f : ℂ → X} (op : IsOpen D) (nf : NaturalDevelopment q D f)
      (z : ℂ) (hz : z ∈ D) (zy : f z ∈ interior Y) :
      ∃ W ∈ 𝓝 z, ∀ u ∈ W, ∀ v ∈ W,
        C.d (f u) (f v) = max |(u-v).re| (1/K * |(u-v).im|) ∧
        C.mid (f u) (f v) = f ((u+v)/2) := by
    obtain ⟨V,vn,r⟩ := rule ⟨f z,interior_subset zy⟩ zy op nf z hz rfl
    have n := nf.hol.continuousOn.continuousAt (op.mem_nhds hz) (mem_interior_iff_mem_nhds.mp zy)
    refine ⟨V ∩ f ⁻¹' Y,inter_mem vn n,?_⟩
    intro u hu v hv
    rw [cd,cm _ hu.2 _ hv.2]
    exact r _ hu.1 _ hv.1 _ _ (pin_val y hu.2).symm (pin_val y hv.2).symm
  refine ⟨C,?_,?_⟩
  · intro x hx
    obtain ⟨V,vn,l⟩ := loc (pin y x)
    have fg : ∀ᶠ a in 𝓝 x, ContinuousAt (pin y) a ∧ (pin y a).val = a := by
      filter_upwards [isOpen_interior.mem_nhds (ay hx)] with a ha
      exact ⟨pin_ct_at y (mem_interior_iff_mem_nhds.mp ha),pin_val y (interior_subset ha)⟩
    obtain ⟨T,tn,t⟩ := mid_transport (pin y) Subtype.val fg
      (.of_forall fun a => ⟨continuous_subtypeVal.continuousAt,pin_sub y a⟩) vn l
    let U := interior T ∩ interior Y
    have ou : IsOpen U := isOpen_interior.inter isOpen_interior
    have xu : x ∈ U := ⟨mem_interior_iff_mem_nhds.mpr tn,ay hx⟩
    have j := t.mono (show U ⊆ T from inter_subset_left.trans interior_subset)
    rw [← cd] at j
    refine local_flat_le ou j.ct j.nonneg j.refl j.symm j.pos j.triangle ?_ xu
    intro D f op nf z hz hu
    obtain ⟨W,wn,r⟩ := coord op nf z hz hu.2
    filter_upwards [wn] with w hw
    rw [C.symm,(r w hw z (mem_of_mem_nhds wn)).1]
    exact box_le_stretch kp _
  intro D f op nf z hz ha
  obtain ⟨W,wn,r⟩ := coord op nf z hz (ay ha)
  refine ⟨W,wn,?_⟩
  intro u hu v hv eq
  refine ⟨?_,(r u hu v hv).2⟩
  rw [(r u hu v hv).1,sub_re,sub_im,eq,sub_self,abs_zero,mul_zero,
    max_eq_left (abs_nonneg _),abs_sub_comm]

end Teichmuller.Hubbard
