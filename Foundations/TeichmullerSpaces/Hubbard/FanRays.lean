/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.MetricUniqueness

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat RiemannSurface.Flat.ConeFan
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P : Set X} {q : QuadraticDifferential P} {p : X}
namespace Fan
omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem square_inj (C : ConeCoordinate q p) {x : X} (src : x ∈ C.surfaceDomain)
    (nz : C.squaredCoord x ≠ 0) :
    ∃ U ∈ 𝓝 x, InjOn C.squaredCoord U := by
  have cn : coneMap C x ≠ 0 := by
    intro h
    apply nz
    change (coneMap C x)^C.n = 0
    rw [h,zero_pow C.pos.ne']
  have dn : (C.n:ℂ) * (coneMap C x)^(C.n-1) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast C.pos.ne') (pow_ne_zero _ cn)
  let d := (hasStrictDerivAt_pow C.n (coneMap C x)).hasStrictFDerivAt_equiv dn
  let o := d.toOpenPartialHomeomorph (fun z => z^C.n)
  have h : coneMap C x ∈ o.source := d.mem_toOpenPartialHomeomorph_source
  have nb := C.surfaceDomain_open.mem_nhds src
  refine ⟨C.surfaceDomain ∩ coneMap C ⁻¹' o.source,inter_mem nb
    ((cone_cont C).continuousAt nb (o.open_source.mem_nhds h)),?_⟩
  exact fun _ m _ n e => C.surfaceCoord_inj m.1 n.1 (o.injOn m.2 n.2 e)

variable (L : LocalFan q p)
omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem ray_unique (i j : Fin (2*(L.order+2))) {r s : ℝ}
    (rp : 0 < r) (sp : 0 < s) (rr : r < L.R) (ss : s < L.R)
    (e : L.g i r = L.g j s) : i = j ∧ r = s := by
  obtain ⟨C,_,model⟩ := L.model
  have rt : (r : ℂ) ∈ triangle L.R := by simp [triangle,rp.le,rr.le]
  have st : (s : ℂ) ∈ triangle L.R := by simp [triangle,sp.le,ss.le]
  have eq := (model i r rt).2.symm.trans ((congrArg C.squaredCoord e).trans (model j s st).2)
  have n := congrArg norm eq
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_real,
    Real.norm_eq_abs,abs_of_pos rp,abs_of_pos sp] at n
  have rs : r = s := by nlinarith
  subst s
  have signs := mul_right_cancel₀ (pow_ne_zero 2 (show (r:ℂ) ≠ 0 by exact_mod_cast rp.ne')) eq
  obtain ⟨U,nu,inj⟩ := square_inj C (model i r rt).1 (by
    rw [(model i r rt).2]; have : (r:ℂ) ≠ 0 := by exact_mod_cast rp.ne'
    exact mul_ne_zero (by simp) (pow_ne_zero _ this))
  have ci := L.ct i r rt nu
  have cj := L.ct j r rt (show U ∈ 𝓝 (L.g j r) by rwa [← e])
  let z := fun t : ℝ => xy r t
  have td : Tendsto z (𝓝[>] (0:ℝ)) (𝓝[triangle L.R] (r:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have ct : Continuous z := by unfold z xy; fun_prop
    refine ⟨by simpa [z,xy] using (ct.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr rr))] with t tp tl
    have h : 0 < t := tp
    simpa [z,xy,triangle,h.le,rp.le] using (show r+t ≤ L.R by linarith)
  obtain ⟨t,tp,ht,hi,hj⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    ((td.eventually (show ∀ᶠ w in 𝓝[triangle L.R] (r:ℂ), w ∈ triangle L.R from self_mem_nhdsWithin)).and
    ((show ∀ᶠ t in 𝓝[>] (0:ℝ), L.g i (z t) ∈ U from td ci).and
     (show ∀ᶠ t in 𝓝[>] (0:ℝ), L.g j (z t) ∈ U from td cj)))).exists
  have g := inj hi hj (by rw [(model _ _ ht).2,(model _ _ ht).2,signs])
  exact ⟨(L.disjoint i j (z t) (z t) ht ht (by simpa [z,xy]) (by simpa [z,xy]) g).1,rfl⟩
end Fan
end Teichmuller.Hubbard
