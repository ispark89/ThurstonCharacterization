/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.TorusLift
@[expose] public section
open Set Filter Topology Function Surface Surface.FiniteType MeasureTheory Quasiconformal.Tensor
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Gardiner.Torus
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [T2Space X] [CompactSpace X] {T : ℂ → X}

theorem fill (cov : IsCoveringMap T) (onto : Surjective T)
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T) (q : QuadraticDifferential {T 0}) :
    ∃ Q : QuadraticDifferential (∅ : Set X), Q.area univ = q.area univ ∧
    ∀ k μ, TensorOf q k μ → TensorOf Q k μ := by
  classical
  let p := T 0
  have patch (e : Coordinate X) : ∃ f : ℂ → ℂ,
      (∀ z, (p ∈ e.val.source → z ≠ e.val p) → f z = q.coeff e z) ∧
      (∀ z, z ∉ e.val.target → f z = 0) ∧ ∀ z ∈ e.val.target, AnalyticAt ℂ f z := by
    by_cases hp : p ∈ e.val.source
    · let a := e.val p
      obtain ⟨v,av,eq⟩ := removable cov onto hol q e a (e.val.map_source hp) (e.val.left_inv hp)
      let f := update (q.coeff e) a (v a)
      refine ⟨f,fun _ n => update_of_ne (n hp) _ _,?_,?_⟩
      · intro z hz
        have n : z ≠ a := fun h => hz (h.symm ▸ e.val.map_source hp)
        rw [show f z = q.coeff e z from update_of_ne n _ _]
        exact q.zero_off e z (.inl hz)
      intro z hz
      by_cases n : z = a
      · subst z
        apply av.congr
        apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
        · filter_upwards [eq,self_mem_nhdsWithin] with t h m
          exact h.symm.trans (update_of_ne (show t ≠ a from m) _ _).symm
        · simp [f]
      · have ne : e.val.symm z ≠ p := fun h => n ((e.val.right_inv hz).symm.trans (congrArg e.val h))
        apply (q.analytic e z hz ne).congr
        filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ ({a} : Set ℂ)ᶜ from n)] with t ht
        exact (update_of_ne (show t ≠ a from ht) _ _).symm
    · refine ⟨q.coeff e,fun _ _ => rfl,fun z hz => q.zero_off e z (.inl hz),?_⟩
      intro z hz
      exact q.analytic e z hz (fun h => hp ((show e.val.symm z = p from h) ▸ e.val.map_target hz))
  choose F agree off an using patch
  have same (e : Coordinate X) (x : X) (he : x ∈ e.val.source) (n : x ≠ p) :
      F e (e.val x) = q.coeff e (e.val x) := by
    exact agree e _ (fun m h => n (e.val.injOn he m h))
  have ae (e : Coordinate X) : ∀ᵐ z : ℂ, F e z = q.coeff e z := by
    have ev : ∀ᵐ z : ℂ, z ∉ ({e.val p} : Set ℂ) := by simp [ae_iff]
    filter_upwards [ev] with z h using agree e z (fun _ => h)
  have overlap (e b : Coordinate X) (x : X) (he : x ∈ e.val.source) (hb : x ∈ b.val.source) :
      F e (e.val x) = F b (b.val x) * deriv (b.val ∘ e.val.symm) (e.val x) ^ 2 := by
    let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
    let a := e.val x
    let t := b.val ∘ e.val.symm
    have ma : a ∈ e.val.target := e.val.map_source he
    have ex : e.val.symm a = x := e.val.left_inv he
    have near : ∀ᶠ z in 𝓝 a, z ∈ e.val.target ∧ e.val.symm z ∈ b.val.source :=
      (e.val.open_target.eventually_mem ma).and (e.val.continuousAt_symm ma
        (b.val.open_source.mem_nhds (by rwa [ex])))
    have at' : AnalyticAt ℂ t a := by
      apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      filter_upwards [near] with z m
      exact mdifferentiableAt_iff_differentiableAt.mp
        ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) b.property m.2).comp z
          (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) e.property m.1))
    have tx : t a = b.val x := congrArg b.val ex
    have ct := ((an b (t a) (by rw [tx]; exact b.val.map_source hb)).comp at').mul (at'.deriv.pow 2)
    have c := ct.continuousAt
    have ev : F e =ᶠ[𝓝[≠] (e.val p) ⊓ 𝓝 a] (fun z => F b (t z) * deriv t z ^ 2) := by
      filter_upwards [mem_inf_of_left self_mem_nhdsWithin,mem_inf_of_right near] with z n m
      have nz : e.val.symm z ≠ p := fun h => n ((e.val.right_inv m.1).symm.trans (congrArg e.val h))
      rw [agree e z (fun _ => n),show t z = b.val (e.val.symm z) from rfl,same b _ m.2 nz]
      simpa only [e.val.right_inv m.1] using q.overlap e b _ (e.val.map_target m.1) m.2 nz
    by_cases xp : x = p
    · rw [show e.val p = a from congrArg e.val xp.symm,inf_eq_left.mpr nhdsWithin_le_nhds] at ev
      have h := tendsto_nhds_unique_of_eventuallyEq (an e a ma).continuousAt.continuousWithinAt
        c.continuousWithinAt ev
      change F e a = F b (t a) * deriv t a ^ 2 at h
      rwa [tx] at h
    rw [same e x he xp,same b x hb xp,q.overlap e b x he hb xp]
  let Q : QuadraticDifferential (∅ : Set X) :=
    { coeff := F
      zero_off := fun e z h => off e z (h.resolve_right (notMem_empty _))
      analytic := fun e z h _ => an e z h
      overlap := fun e b x h k _ => overlap e b x h k
      simple := fun _ _ _ h => False.elim h
      integrable := fun e => (q.integrable e).congr (by
        filter_upwards [ae_restrict_of_ae (s := e.val.target) (ae e)] with z h using congrArg norm h.symm) }
  refine ⟨Q,?_,?_⟩
  · have int (e : Coordinate X) (s : Set ℂ) :
        (∫ z in s, ‖Q.coeff e z‖) = ∫ z in s, ‖q.coeff e z‖ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (s := s) (ae e)] with z h using congrArg norm h
    unfold QuadraticDifferential.area
    simp only [int]
  · intro k μ h
    refine ⟨h.1,fun b => ?_⟩
    have ev : ∀ᵐ z : ℂ, z ∉ b.U ∩ b.f ⁻¹' {p} := by
      simpa only [ae_iff,not_not,ofPred_mem_eq] using (b.fin p).measure_zero (μ := volume)
    filter_upwards [h.2 b,ev] with z hz n m e i
    have o : b.f z ≠ p := fun l => n ⟨m,l⟩
    simpa only [Q,same e _ i o] using hz m e i

end Teichmuller.Gardiner.Torus
end
