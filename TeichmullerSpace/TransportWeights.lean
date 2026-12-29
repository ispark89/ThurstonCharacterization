/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Periodic

@[expose] public section
/-! # Invariance of the dynamical orbifold under a commuting square

The two homeomorphisms need agree only on the postcritical set. This avoids
assuming a global conjugacy when transporting the orbifold weights.
-/

open Surface Set
namespace Thurston.ThurstonMap

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  [ChartedSpace Plane S] [ChartedSpace Plane T]

/-- The dynamical weight is minimal in the divisibility order among
functions satisfying the one-step orbifold divisibility condition. -/
theorem weight_minimal (F : ThurstonMap S) (w : S → ℕ)
    (step : ∀ x, w x * F.localDegree x ∣ w (F.f x)) (y : S) : F.weight y ∣ w y := by
  apply F.weight_dvd
  rintro x n rfl
  induction n with
  | zero => simp [iterateDegree]
  | succ n ih =>
    rw [iterateDegree_succ, Function.iterate_succ_apply']
    exact (Nat.mul_dvd_mul_right ih _).trans (step _)

variable (F : ThurstonMap S) (G : ThurstonMap T) (a b : S ≃ₜ T)

/-- Transport the source weight forward by the target identification.
On the unmarked part either identification gives weight one. -/
theorem weight_dvd_transport (agree : EqOn a b F.P)
    (sq : ∀ x, G.f (b x) = a (F.f x))
    (deg : ∀ x, G.localDegree (b x) = F.localDegree x) (x : S) :
    G.weight (a x) ∣ F.weight x := by
  have same (z : S) : F.weight (a.symm (b z)) = F.weight z := by
    by_cases hz : z ∈ F.P
    · rw [← agree hz, a.symm_apply_apply]
    have hn : a.symm (b z) ∉ F.P := by
      intro h
      have eq := b.injective ((agree h).symm.trans (a.apply_symm_apply (b z)))
      exact hz (eq ▸ h)
    rw [F.weight_eq_one_off_P hn, F.weight_eq_one_off_P hz]
  have step (y : T) : F.weight (a.symm y) * G.localDegree y ∣ F.weight (a.symm (G.f y)) := by
    obtain ⟨z, rfl⟩ := b.surjective y
    rw [same z, deg, sq, a.symm_apply_apply]
    exact F.weight_mul_localDegree_dvd z
  simpa only [a.symm_apply_apply] using G.weight_minimal (fun y => F.weight (a.symm y)) step (a x)

/-- The postcritical set, weight function and orbifold Euler characteristic
are invariant under a square respecting local degrees and marked points. -/
theorem weights_invariant (agree : Set.EqOn a b F.P)
    (sq : ∀ x, G.f (b x) = a (F.f x))
    (deg : ∀ x, G.localDegree (b x) = F.localDegree x) :
    (a '' F.P = G.P) ∧ (∀ x, G.weight (a x) = F.weight x) ∧ G.orbifoldEuler = F.orbifoldEuler := by
  have dvd := F.weight_dvd_transport G a b agree sq deg
  have inv : EqOn a.symm b.symm G.P := by
    intro y hy
    obtain ⟨x, rfl⟩ := a.surjective y
    have hx : x ∈ F.P := by
      by_contra h
      have hv := dvd x
      rw [F.weight_eq_one_off_P h] at hv
      exact (G.mem_P_iff_weight_ne_one _).mp hy (Nat.eq_one_of_dvd_one hv)
    rw [a.symm_apply_apply, agree hx, b.symm_apply_apply]
  have sq' (y : T) : F.f (b.symm y) = a.symm (G.f y) := by
    obtain ⟨x, rfl⟩ := b.surjective y
    rw [b.symm_apply_apply, sq, a.symm_apply_apply]
  have deg' (y : T) : F.localDegree (b.symm y) = G.localDegree y := by
    obtain ⟨x, rfl⟩ := b.surjective y
    rw [b.symm_apply_apply, deg]
  have hw (x : S) : G.weight (a x) = F.weight x := by
    apply Nat.dvd_antisymm (dvd x)
    simpa only [a.symm_apply_apply] using G.weight_dvd_transport F a.symm b.symm inv sq' deg' (a x)
  have marks : a '' F.P = G.P := by
    ext y
    obtain ⟨x, rfl⟩ := a.surjective y
    rw [a.injective.mem_set_image, F.mem_P_iff_weight_ne_one, G.mem_P_iff_weight_ne_one, hw]
  refine ⟨marks, hw, ?_⟩
  unfold orbifoldEuler
  apply congrArg (fun z : ℝ => 2 - z)
  symm
  apply Finset.sum_bij (fun x _ => a x)
  · intro x hx
    apply G.pcf.mem_toFinset.mpr
    change a x ∈ G.P
    rw [← marks]
    exact mem_image_of_mem a (F.pcf.mem_toFinset.mp hx)
  · exact fun _ _ _ _ h => a.injective h
  · intro y hy
    have h : y ∈ G.P := G.pcf.mem_toFinset.mp hy
    rw [← marks] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨x, F.pcf.mem_toFinset.mpr hx, rfl⟩
  · intro x _
    rw [hw]

end Thurston.ThurstonMap
