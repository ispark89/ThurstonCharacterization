/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.LoopLift
public import Foundations.HyperbolicSurfaces.Collar.PrimitiveImage
public import Foundations.HyperbolicSurfaces.Collar.AffineAxis

@[expose] public section
/-! # Straightening each strip of a cut collar on an arbitrary filling -/
open Set Function
open scoped Manifold ContDiff unitInterval
noncomputable section
namespace Surface.Collar.Cuts
open Curves

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace ℂ X] [ChartedSpace ℂ Y] {P : Finset X} {C : Cover X} {D : Cover Y}

def route (h : ClosedGeodesic D) (s : ℝ) := h.path (h.length*s)

theorem simple_route (h : ClosedGeodesic D) (hh : h.Simple) :
    Simple (route h) ∧ range (route h) = h.trace := by
  have per : Periodic h.path h.length := h.periodic
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact (LiftLines.line_cont D h.liftLine).comp (continuous_const.mul continuous_id)
  · intro t
    unfold route
    rw [mul_add,mul_one]
    exact h.periodic _
  · intro s t eq
    obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico h.pos (h.length*s) 0
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico h.pos (h.length*t) 0
    rw [zero_add] at hm hn
    have e := hh hm hn ((per.sub_zsmul_eq m).trans (eq.trans (per.sub_zsmul_eq n).symm))
    refine ⟨m-n,mul_left_cancel₀ h.pos.ne' ?_⟩
    rw [Int.cast_sub]
    simp only [zsmul_eq_mul] at e
    linear_combination e
  · apply Set.Subset.antisymm
    · rintro _ ⟨s,rfl⟩
      exact ⟨h.length*s,rfl⟩
    · rintro _ ⟨s,rfl⟩
      exact ⟨s / h.length,by rw [route,mul_div_cancel₀ _ h.pos.ne']⟩

/-- Reversing the orientation of the loop reverses the strip parameter.
Both conventions yield the same embedded annulus. -/
theorem chart_of_free {k : ClosedGeodesic D}
    {m : ℝ} (f : ℂ → Y) (pos : 0 < m) (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (Strip m))
    (per : ∀ z ∈ Strip m, f (z + 1) = f z)
    (inj : ∀ z ∈ Strip m, ∀ w ∈ Strip m, f z = f w → ∃ a : ℤ, z = w + a)
    (same : Free ∅ (route k) (fun t : ℝ => f t)) :
    AnnulusInClass k (f '' Strip m) m := by
  obtain ⟨ε,sign,L,_,closed,start,finish⟩ := same

  right
  rcases sign with rfl|rfl
  · refine ⟨pos,f,hol,rfl,per,inj,L,closed,start,?_⟩
    intro s
    simpa using finish s
  have neg {z : ℂ} (hz : z ∈ Strip m) : -z ∈ Strip m := by
    simpa [Strip] using hz
  refine ⟨pos,fun z => f (-z),hol.comp differentiable_neg.mdifferentiable.mdifferentiableOn
    (fun _ hz => neg hz),?_,?_,?_,L,closed,start,?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨-z,neg hz,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨-z,neg hz,by simp⟩
  · intro z hz
    have step := per _ (neg (show z+1 ∈ Strip m from by simpa [Strip] using hz))
    rwa [show -(z+1)+1 = -z by ring,eq_comm] at step
  · intro z hz w hw h
    obtain ⟨a,eq⟩ := inj _ (neg hz) _ (neg hw) h
    refine ⟨-a,?_⟩
    rw [Int.cast_neg]
    linear_combination -eq
  · intro s
    simpa using finish s

variable [T2Space X] [T2Space Y] [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y]

/-- The core of an embedded strip in a filling admits a primitive
geodesic representative if its image represents a closed geodesic.
For a simple representative the annulus can also be used with any
other simple parametrization of the same trace. -/
theorem straighten (D : Cover Y) {j : Filling Y P} {g : ClosedGeodesic C}
    {U : Set X} {m : ℝ} {f : ℂ → Y} (cut : CutSection j g U m f) :
    ∃ h : ClosedGeodesic D, AnnulusInClass h (f '' Strip m) m ∧ j.SameClass g h ∧
      (h.Simple → ∀ k : ClosedGeodesic D, k.Simple → k.trace = h.trace →
        AnnulusInClass k (f '' Strip m) m) := by
  let u (s : ℝ) := f s
  let r : ContinuousMap I Y := ⟨fun t => u t,
    cut.hol.continuousOn.comp_continuous (by fun_prop) (fun _ => Strip.real cut.pos _)⟩
  have ends : r 0 = r 1 := by simpa [r,u] using (cut.period _ (Strip.real cut.pos 0)).symm
  obtain ⟨q,v,a,b,hol,into,dist,ha,deck,hv,first,ev⟩ := normalize_loop D r ends
  obtain ⟨H,loop,start,finish⟩ := cut.same
  have move : Move ∅ (route g) (j.incl ∘ u) := ⟨H,fun _ bad => bad,loop,start,finish⟩
  obtain ⟨l,L,pos,per,up⟩ := affine_line j g move D hol into dist ha deck hv first ev
  obtain ⟨K,_,cl,left,right⟩ := joined j move up
  have prim := primitive_image j g l pos per ⟨K,cl,left,right⟩
  let h : ClosedGeodesic D := ⟨l,L,pos,per,prim⟩
  have back : Move ∅ (route h) u := up.symm
  have free : Free ∅ (route h) u := free_iff.mpr (Or.inl back)
  refine ⟨h,chart_of_free f cut.pos cut.hol cut.period cut.inj free,
    ⟨1,Or.inl rfl,K,cl,left,?_⟩,?_⟩
  · intro s
    rw [one_mul]
    exact right s
  intro hh k hk eq
  obtain ⟨sh,rh⟩ := simple_route h hh
  obtain ⟨sk,rk⟩ := simple_route k hk
  have same : Free ∅ (route k) (route h) := by
    apply of_iso sk sh (by simp)
    rw [rk,rh,eq]
    exact Thurston.CurveIsotopic.refl _ _
  have periodic : Periodic u 1 := by
    intro t
    simpa [u] using cut.period _ (Strip.real cut.pos t)
  exact chart_of_free f cut.pos cut.hol cut.period cut.inj (same.trans free sh.period periodic)

end Surface.Collar.Cuts
end
