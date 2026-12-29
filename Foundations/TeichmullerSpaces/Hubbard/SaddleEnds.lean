/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.RayEscape

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X]
local notation "D" => horizontalDomain
local notation "F" => horizontalDevelopment

def FiniteEnd (A : Transversal (opposite q)) : Prop :=
  ∃ T > 0, ∃ p ∈ singularSet q,
    (∀ t ∈ Ico 0 T, xy t 0 ∈ D A) ∧
    Tendsto (fun t => F A (xy t 0)) (𝓝[<] T) (𝓝 p) ∧
    InjOn (fun t => F A (xy t 0)) (Ico 0 T)

omit [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X] in
theorem regular_pair {p : X} (pr : p ∉ singularSet q) :
    ∃ A B : Transversal (opposite q), 0 ∈ Ioo A.l A.r ∧ 0 ∈ Ioo B.l B.r ∧
      F A (xy 0 0) = p ∧ F B (xy 0 0) = p ∧
      F A =ᶠ[𝓝 (0 : ℂ)] (F B ∘ Neg.neg) := by
  rw [← singularSet_opposite] at pr
  obtain ⟨_,V,_,g,_,vo,_,v0,_,g0,_,_,_,_,_,ng,_⟩ := regular_local_development pr
  obtain ⟨r,rp,b⟩ := Metric.isOpen_iff.mp vo 0 v0
  let d := r/3
  have dp : 0 < d := by unfold d; positivity
  let S := transverseRect (-d) d (-d) d
  have small (z : ℂ) (h : z ∈ S) : z ∈ Metric.ball (0:ℂ) r := by
    rw [Metric.mem_ball,dist_zero_right]
    apply lt_of_le_of_lt (norm_le_abs_re_add_abs_im _)
    have re := abs_lt.mpr (And.intro h.1 h.2.1)
    have im := abs_lt.mpr (And.intro h.2.2.1 h.2.2.2)
    dsimp [d] at re im; linarith
  let A : Transversal (opposite q) := ⟨-d,d,-d,d,by linarith,by linarith,dp,g,
    ng.mono (fun z h => b (small z h))⟩
  have neg : NaturalDevelopment (opposite q) (Neg.neg ⁻¹' V) (g ∘ Neg.neg) := by
    simpa using ng.affine_precomp vo (s := -1) (c := 0) (by norm_num)
  let B : Transversal (opposite q) := ⟨-d,d,-d,d,by linarith,by linarith,dp,g ∘ Neg.neg,
    neg.mono (fun z h => b (a := -z) (by simpa [Metric.mem_ball] using small z h))⟩
  have ha : 0 ∈ Ioo A.l A.r := ⟨neg_lt_zero.mpr dp,dp⟩
  have hb : 0 ∈ Ioo B.l B.r := ⟨neg_lt_zero.mpr dp,dp⟩
  have ga := (initial_germ A (y := 0) (by simpa using ha)).2
  have gb := (initial_germ B (y := 0) (by simpa using hb)).2
  refine ⟨A,B,ha,hb,ga.eq_of_nhds.trans ?_,gb.eq_of_nhds.trans ?_,?_⟩
  · simp [A,xy,g0]
  · simp [B,xy,g0]
  simp only [xy,ofReal_zero,zero_mul,add_zero] at ga gb
  have tn : Tendsto Neg.neg (𝓝 (0:ℂ)) (𝓝 0) := by simpa using (continuous_neg.continuousAt (x := (0:ℂ))).tendsto
  filter_upwards [ga,tn.eventually gb] with z l r
  simp [l,r,A,B]

theorem finite_end (a : q.area univ = 1) (A : Transversal (opposite q))
    (ha : 0 ∈ Ioo A.l A.r) (cr : CriticalLeaf q (horizontalLeaf q (F A (xy 0 0)))) :
    FiniteEnd A := by
  have op := horizontalDomain_open A
  have nf := horizontalDevelopment_natural A
  have no (t : ℝ) (tp : 0 < t) (seg : ∀ s ∈ Icc 0 t, xy s 0 ∈ D A)
      (e : F A (xy 0 0) = F A (xy t 0)) : False := by
    obtain ⟨p,hp,h⟩ := cr.2.2
    exact h ((compact_loop op nf tp seg e).isClosed.closure_eq ▸ hp)
  rcases section_continuation_dichotomy
    (coefficient_nonzero_of_area ((opposite_area q univ).trans a)) A
    (x := -(0:ℝ)) (by simpa using ha) with inf|⟨T,tp,p,ps,seg,lim⟩
  · have run (t : ℝ) (ht : 0 ≤ t) : xy t 0 ∈ D A := (horizontal_domain_at A t 0).mpr (inf t ht)
    obtain ⟨t,h,e⟩ := isolated_ray_period (coefficient_nonzero_of_area a) op nf run cr.2.1
    exact (no t h (fun _ m => run _ m.1) e).elim
  rw [singularSet_opposite] at ps
  have dom (t : ℝ) (ht : t ∈ Ico 0 T) := (horizontal_domain_at A t 0).mpr (seg t ht)
  refine ⟨T,tp,p,ps,dom,by simpa only [horizontal_at] using lim,?_⟩
  have sep (u v : ℝ) (hu : u ∈ Ico 0 T) (hv : v ∈ Ico 0 T) (lt : u < v)
      (e : F A (xy u 0) = F A (xy v 0)) : False := by
    have run (t : ℝ) (ht : t ∈ Icc 0 v) := dom t ⟨ht.1,ht.2.trans_lt hv.2⟩
    have hit := horizontal_period nf op hu.1 lt run e
    exact no (v-u) (sub_pos.mpr lt) (fun t ht => run t ⟨ht.1,by linarith [ht.2,hu.1]⟩) (by simpa using hit)
  intro u hu v hv e
  exact le_antisymm (le_of_not_gt fun lt => sep v u hv hu lt e.symm)
    (le_of_not_gt fun lt => sep u v hu hv lt e)

theorem saddle_ends (a : q.area univ = 1) {p : X} (pr : p ∉ singularSet q)
    (cr : CriticalLeaf q (horizontalLeaf q p)) :
    ∃ A B : Transversal (opposite q),
      F A (xy 0 0) = p ∧ F B (xy 0 0) = p ∧
      F A =ᶠ[𝓝 (0 : ℂ)] (F B ∘ Neg.neg) ∧ FiniteEnd A ∧ FiniteEnd B := by
  obtain ⟨A,B,ha,hb,ea,eb,g⟩ := regular_pair pr
  exact ⟨A,B,ea,eb,g,finite_end a A ha (by rwa [ea]),finite_end a B hb (by rwa [eb])⟩
end Teichmuller.Hubbard
