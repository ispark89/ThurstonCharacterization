/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Domain
public import Mathlib.Analysis.Complex.Schwarz
@[expose] public section

open Topology TopologicalSpace Filter Set Metric Complex InnerProductSpace
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {p : X} {D E : Set X}

namespace DiskMap
variable (f : DiskMap D p) (g : DiskMap E p) (e : OpenPartialHomeomorph X ℂ)

def potential (x : X) :=
  if x = p then -Real.log ‖deriv (f.F ∘ e.symm) 0‖
  else if x ∈ D then -Real.log ‖f.F x‖ else 0

lemma positive {x : X} (h : x ∈ D) (n : x ≠ p) : 0 < f.potential e x := by
  rw [potential,ite_eq_right n,ite_eq_left h]
  exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr (f.nz h n)) (mem_ball_zero_iff.mp (f.maps h)))

variable {e}

lemma potential_mono (s : D ⊆ E) (he : e ∈ atlas ℂ X) (m : (0:ℂ) ∈ e.target)
    (z : e.symm 0 = p) : f.potential e ≤ g.potential e := by
  intro x
  by_cases n : x = p
  · simp only [potential,ite_eq_left n]
    exact neg_le_neg (Real.log_le_log (norm_pos_iff.mpr (g.deriv_ne he m z))
      (f.deriv_le g s he m z))
  by_cases h : x ∈ D
  · simp only [potential,ite_eq_right n,ite_eq_left h,ite_eq_left (s h)]
    exact neg_le_neg (Real.log_le_log (norm_pos_iff.mpr (g.nz (s h) n)) (f.schwarz g s x h))
  rw [potential,ite_eq_right n,ite_eq_right h]
  by_cases a : x ∈ E
  · exact (g.positive e a n).le
  simp [potential,n,a]

lemma regular {R : ℝ} (s : ball 0 R ⊆ e.target) (he : e ∈ atlas ℂ X)
    (m : (0:ℂ) ∈ e.target) (z : e.symm 0 = p) (a : MapsTo e.symm (ball 0 R) D) :
    HarmonicOnNhd ((f.potential e ∘ e.symm) + pole 0) (ball 0 R) := by
  let H := f.F ∘ e.symm
  have hz : H 0 = 0 := by simp [H,z,f.zero]
  have n (w) (hw : w ∈ ball (0:ℂ) R) : w ≠ 0 → e.symm w ≠ p :=
    fun t q => t (e.symm.injOn (s hw) m (q.trans z.symm))
  have eq (w) (hw : w ∈ ball (0:ℂ) R) :
      ((f.potential e ∘ e.symm) + pole 0) w = -Real.log ‖dslope H 0 w‖ := by
    by_cases q : w = 0
    · subst w
      simp [H,potential,z,pole,dslope_same]
    rw [Pi.add_apply,Function.comp_apply,potential,ite_eq_right (n w hw q),ite_eq_left (a hw),
      dslope_of_ne _ q,slope_def_field,hz,sub_zero,sub_zero,norm_div,
      Real.log_div (x := ‖H w‖) (norm_ne_zero_iff.mpr (f.nz (a hw) (n w hw q))) (norm_ne_zero_iff.mpr q)]
    simp only [H,pole,sub_zero,Function.comp_apply]
    ring
  intro w hw
  have b : dslope H 0 w ≠ 0 := by
    by_cases q : w = 0
    · rw [q,dslope_same]
      exact f.deriv_ne he m z
    rw [dslope_of_ne _ q,slope_def_field,hz,sub_zero,sub_zero]
    exact div_ne_zero (f.nz (a hw) (n w hw q)) q
  have d : AnalyticAt ℂ H w := f.hol e he w (s hw) (a hw)
  apply (harmonicAt_congr_nhds _).mpr ((d.dslope 0).harmonicAt_log_norm b).neg
  exact eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) (fun _ h => eq _ h)

lemma away (j : OpenPartialHomeomorph X ℂ) (hj : j ∈ atlas ℂ X) {R : ℝ} {c : ℂ}
    (s : ball c R ⊆ j.target) (b : MapsTo j.symm (ball c R) (D \ {p})) :
    HarmonicOnNhd (f.potential e ∘ j.symm) (ball c R) := by
  intro w hw
  have d := f.hol j hj w (s hw) (b hw).1
  apply (harmonicAt_congr_nhds _).mpr (d.harmonicAt_log_norm (f.nz (b hw).1 (b hw).2)).neg
  filter_upwards [isOpen_ball.mem_nhds hw] with t ht
  simp only [Function.comp_apply,potential,ite_eq_right (show j.symm t ≠ p from (b ht).2),
    ite_eq_left (b ht).1,Pi.neg_apply]

end DiskMap

structure DiskExhaustion (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] (p : X) where
  D : ℕ → Set X
  mono : Monotone D
  covers : ∀ x, ∃ n, x ∈ D n
  maps : ∀ n, DiskMap (D n) p

namespace DiskExhaustion
variable (a : DiskExhaustion X p) {e : OpenPartialHomeomorph X ℂ}

def green (e : OpenPartialHomeomorph X ℂ) (n : ℕ) := (a.maps n).potential e

theorem rise [T2Space X] (he : e ∈ atlas ℂ X) (m : (0:ℂ) ∈ e.target) (z : e.symm 0 = p) :
    GreenRise (a.green e) e := by
  refine ⟨fun k n h => (a.maps k).potential_mono (a.maps n) (a.mono h) he m z,m,?_,?_⟩
  · intro j hj w hw n
    obtain ⟨N,b⟩ := a.covers (j.symm w)
    have s := ((a.maps N).op.sdiff isClosed_singleton).mem_nhds
      (show j.symm w ∈ a.D N \ {p} from ⟨b,by rwa [z] at n⟩)
    obtain ⟨r,t,i⟩ := Metric.mem_nhds_iff.mp (inter_mem (j.open_target.mem_nhds hw)
      ((j.symm.continuousAt hw) s))
    refine ⟨r,t,?_⟩
    filter_upwards [eventually_ge_atTop N] with l hl
    exact (a.maps l).away j hj (i.trans inter_subset_left)
      (fun _ h => ⟨a.mono hl (i h).2.1,(i h).2.2⟩)
  have b : e.symm 0 ∈ a.D 0 := z.symm ▸ (a.maps 0).center
  obtain ⟨r,t,i⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds m)
    ((e.symm.continuousAt m) ((a.maps 0).op.mem_nhds b)))
  exact ⟨r,t,i.trans inter_subset_left,.of_forall fun n =>
    (a.maps n).regular (i.trans inter_subset_left) he m z (fun _ h => a.mono (Nat.zero_le n) (i h).2)⟩

theorem alternative [T2Space X] [PreconnectedSpace X] (he : e ∈ atlas ℂ X)
    (m : (0:ℂ) ∈ e.target) (z : e.symm 0 = p) :
    (∃ G : X → ℝ, HarmonicOff G p ∧ (∀ x ≠ p, 0 < G x) ∧
      (∀ x, Tendsto (fun n => a.green e n x) atTop (𝓝 (G x))) ∧
      ∃ R : ℝ, 0 < R ∧ ball 0 R ⊆ e.target ∧
        HarmonicOnNhd ((G ∘ e.symm) + pole 0) (ball 0 R)) ∨
    ∀ x, Tendsto (fun n => a.green e n x) atTop atTop := by
  have h := a.rise he m z
  rcases h.dichotomy with ⟨d,l,r⟩|q
  · refine Or.inl ⟨_,by rw [z] at d; exact d,?_,l,r⟩
    intro x n
    obtain ⟨N,b⟩ := a.covers x
    exact ((a.maps N).positive e b n).trans_le
      ((show Monotone (fun k => a.green e k x) from fun _ _ t => h.mono t x).ge_of_tendsto (l x) N)
  exact Or.inr q

theorem of_bordered_domains [T2Space X] [IsManifold 𝓘(ℂ) ω X]
    [SecondCountableTopology X] (U : ℕ → Opens X)
    (nest : Monotone U) (base : p ∈ U 0) (cover : ∀ x, ∃ n, x ∈ U n)
    [∀ n, SimplyConnectedSpace (U n)] [∀ n, LocallyPathConnectedSpace (U n)]
    {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)] [∀ n, T2Space (Y n)]
    [∀ n, CompactSpace (Y n)] (i : ∀ n, U n → Y n)
    (h : ∀ n, Border (i n)) (ex : ∀ n, ExteriorCharts (i n)) :
    Nonempty (DiskExhaustion X p) := by
  have maps (n : ℕ) : Nonempty (DiskMap (U n) p) :=
    domain_map (U n) (h n) (ex n) ⟨p,nest (Nat.zero_le n) base⟩
  exact ⟨⟨fun n => U n,fun _ _ l => nest l,cover,fun n => (maps n).some⟩⟩
