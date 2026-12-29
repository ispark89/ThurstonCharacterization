/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinParametrize

@[expose] public section
open Set Function Topology Surface Thurston Filter Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] {f g : C(Circle,S)}

def turn (t : ℝ) : Circle := Circle.exp (2 * Real.pi * t - Real.pi)

theorem turn_onto : Surjective turn := by
  intro z
  obtain ⟨t,e⟩ := Circle.exp_surjective z
  refine ⟨(t+Real.pi)/(2*Real.pi),?_⟩
  unfold turn
  rwa [mul_div_cancel₀ _ Real.two_pi_pos.ne',add_sub_cancel_right]

theorem circle_move (h : f.Homotopic g) : Move ∅ (f ∘ turn) (g ∘ turn) := by
  obtain ⟨H⟩ := h
  have c : Continuous turn := Circle.exp.continuous.comp (by fun_prop)
  have t : turn 0 = turn 1 := Circle.exp_eq_exp.mpr ⟨-1,by simp; ring⟩
  refine ⟨⟨fun z => H (z.1,turn z.2),H.continuous.comp
    (continuous_fst.prodMk (c.comp (continuous_subtypeVal.comp continuous_snd)))⟩,
    fun _ => notMem_empty _,fun a => congrArg (fun z => H (a,z)) t,
    fun _ => H.apply_zero _,fun _ => H.apply_one _⟩

theorem circle_simple (e : IsEmbedding f) : Simple (f ∘ turn) :=
  walk_simple e.toHomeomorph

theorem circle_trace (f : C(Circle,S)) : range (f ∘ turn) = range f := by
  rw [range_comp,turn_onto.range_eq,image_univ]

variable [T2Space S] [ChartedSpace Plane S]

/-- Epstein 1.7, using circle embeddings and ordinary free homotopy. -/
theorem theorem_1_7_circle (e : IsEmbedding f) {x : S} (h : f.Homotopic (.const Circle x)) :
    BoundsDisk (range f) := by
  have n : Move ∅ (f ∘ turn) (fun _ => x) := circle_move h
  obtain ⟨k,i,b,_⟩ := theorem_1_7_rel isClosed_empty (circle_simple e) n
  exact ⟨k,i,b.trans (circle_trace f)⟩

end Surface.Epstein
end

