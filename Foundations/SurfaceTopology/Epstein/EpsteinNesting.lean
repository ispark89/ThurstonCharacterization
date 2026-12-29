/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinBaer

/-! # Nesting of parallel lifts

If the two adjacent translates lie on one side of a lift, no second
translate can lie strictly on the other side. Otherwise a fixed compact
segment would meet infinitely many distinct lifted traces. -/

@[expose] public section
open Surface.Covering
open Set Function Topology Surface Thurston Filter Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {u : ℝ → ℂ} {r : ℂ ≃ₜ ℂ} {F : ℂ → ℝ}

theorem coordinate_sign {A : Set ℂ} (c : IsPreconnected A) (cf : Continuous F)
    (zero : ∀ z, z ∈ range u ↔ F z = 0) (off : Disjoint A (range u)) :
    (∀ z ∈ A, F z < 0) ∨ (∀ z ∈ A, 0 < F z) :=
  choose_side c (isOpen_lt cf continuous_const) (isOpen_lt continuous_const cf)
    (disjoint_left.mpr (fun _ a b => lt_asymm a b)) fun z h =>
      lt_or_gt_of_ne (fun m => disjoint_left.mp off h ((zero z).mpr m))

theorem oriented_coordinate (hu : IsClosedEmbedding u)
    (same : ∃ K : Set ℂ, IsPreconnected K ∧ Disjoint K (range u) ∧
      range (r ∘ u) ⊆ K ∧ range (r.symm ∘ u) ⊆ K) :
    ∃ F : ℂ → ℝ, Continuous F ∧ IsOpenMap F ∧
      (∀ z, z ∈ range u ↔ F z = 0) ∧
      IsConnected {z | F z < 0} ∧ IsConnected {z | 0 < F z} ∧
      (∀ t, 0 < F (r (u t))) ∧ ∀ t, 0 < F (r.symm (u t)) := by
  obtain ⟨K,c,d,a,b⟩ := same
  obtain ⟨G,cg,og,z,n,p⟩ := proper_line_signed_coordinate hu
  rcases coordinate_sign c cg z d with h|h
  · refine ⟨fun z => - G z,cg.neg,(isOpenMap_neg ℝ).comp og,
      fun x => by simp [z x],by simp [p],by simp [n],?_,?_⟩
    · exact fun t => neg_pos.mpr (h _ (a (mem_range_self t)))
    · exact fun t => neg_pos.mpr (h _ (b (mem_range_self t)))
  exact ⟨G,cg,og,z,n,p,fun t => h _ (a (mem_range_self t)),
    fun t => h _ (b (mem_range_self t))⟩

variable {S : Type} [TopologicalSpace S] [T2Space S] {p : ℂ → S} {f : ℝ → S}

private theorem nest_impossible (cov : IsCoveringMap p) (hf : Simple f)
    (hu : IsClosedEmbedding u) (pu : ∀ t, p (u t) = f t)
    (over : ∀ z, p (r z) = p z) (cf : Continuous F)
    (zero : ∀ z, z ∈ range u ↔ F z = 0)
    (down : ∀ x, F x ≤ 0 → F (r (r x)) < 0) (up : ∀ x, F x ≤ 0 → 0 < F (r x)) :
    False := by
  let q := r.trans r
  have zz (t) : F (u t) = 0 := (zero _).mp (mem_range_self t)
  have overq (z) : p (q z) = p z := (over _).trans (over z)
  have push (k : ℕ) (t) : F ((q^(k+1)) (u t)) < 0 := by
    induction k with
    | zero => rw [zero_add,pow_one]; exact down _ (zz t).le
    | succ k ih =>
      rw [pow_succ',Homeomorph.mul_apply]
      exact down _ ih.le
  let L (k : ℕ) := (q^(k+1)).symm ∘ u
  have diff {m k : ℕ} (mk : m < k) (e : range (L m) = range (L k)) : False := by
    obtain ⟨s,hs⟩ := (show L m 0 ∈ range (L k) from e ▸ mem_range_self (0:ℝ))
    have eq := (q^(k+1)).symm_apply_eq.mp hs
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_lt mk
    have tt : k+1 = (j+1)+(m+1) := by omega
    rw [tt,pow_add,Homeomorph.mul_apply] at eq
    change u s = (q^(j+1)) ((q^(m+1)) ((q^(m+1)).symm (u 0))) at eq
    rw [Homeomorph.apply_symm_apply] at eq
    exact (push j 0).ne ((congrArg F eq).symm.trans (zz s))
  have inj : Injective (fun k => range (L k)) := by
    intro m k e
    exact le_antisymm (le_of_not_gt (fun l => diff l e.symm)) (le_of_not_gt (fun l => diff l e))
  let A := segment ℝ (u 0) (r (u 0))
  have meet (k : ℕ) : (range (L k) ∩ A).Nonempty := by
    have comm : (q^(k+1)) (r (u 0)) = r ((q^(k+1)) (u 0)) := by
      induction k with
      | zero => rw [zero_add,pow_one]; rfl
      | succ k ih => rw [pow_succ',Homeomorph.mul_apply,Homeomorph.mul_apply,ih]; rfl
    obtain ⟨x,hx,eq⟩ := (convex_segment (u 0) (r (u 0))).isPreconnected.intermediate_value
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      (cf.comp (q^(k+1)).continuous).continuousOn
      (show (0:ℝ) ∈ Icc (F ((q^(k+1)) (u 0))) (F ((q^(k+1)) (r (u 0)))) from
        ⟨(push k 0).le,by rw [comm]; exact (up _ (push k 0).le).le⟩)
    obtain ⟨t,ht⟩ := (zero _).mpr eq
    exact ⟨x,⟨t,(q^(k+1)).symm_apply_eq.mpr ht⟩,hx⟩
  have overL (k : ℕ) (t) : p (L k t) = f t := by
    have s := deck_zpow_over q overq ((k+1:ℕ):ℤ) (L k t)
    rw [zpow_natCast] at s
    exact s.symm.trans ((congrArg p ((q^(k+1)).apply_symm_apply (u t))).trans (pu t))
  have compact : IsCompact A := by
    rw [show A = segment ℝ _ _ from rfl,segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have fin := hf.finite_lift_traces cov L
    (fun k => (q^(k+1)).symm.continuous.comp hu.continuous) overL compact
  exact (Set.infinite_range_of_injective inj (fin.subset
    (by rintro _ ⟨k,rfl⟩; exact ⟨mem_range_self _,meet k⟩)))

theorem no_nested_lifts (cov : IsCoveringMap p) (hf : Simple f)
    (hu : IsClosedEmbedding u) (pu : ∀ t, p (u t) = f t)
    (over : ∀ z, p (r z) = p z) (cf : Continuous F) (op : IsOpenMap F)
    (zero : ∀ z, z ∈ range u ↔ F z = 0)
    (neg : IsConnected {z | F z < 0}) (pos : IsConnected {z | 0 < F z})
    (a : ∀ t, 0 < F (r (u t))) (b : ∀ t, 0 < F (r.symm (u t)))
    (dis : Disjoint (range u) (range (r ∘ r ∘ u))) :
    ∀ t, 0 < F (r (r (u t))) := by
  rcases coordinate_sign ((isConnected_range
    (r.continuous.comp (r.continuous.comp hu.continuous))).isPreconnected) cf zero dis.symm
    with h|h
  case inr => exact fun t => h _ (mem_range_self t)
  have n (t) : F (r (r (u t))) < 0 := h _ (mem_range_self t)
  have cn : IsConnected {z | F z ≤ 0} := by
    have e : {z | F z ≤ 0} = closure {z | F z < 0} := by
      change F ⁻¹' Iic 0 = closure (F ⁻¹' Iio 0)
      rw [← op.preimage_closure_eq_closure_preimage cf,closure_Iio]
    rw [e]
    exact neg.closure
  have cp : IsConnected {z | 0 ≤ F z} := by
    have e : {z | 0 ≤ F z} = closure {z | 0 < F z} := by
      change F ⁻¹' Ici 0 = closure (F ⁻¹' Ioi 0)
      rw [← op.preimage_closure_eq_closure_preimage cf,closure_Ioi]
    rw [e]
    exact pos.closure
  have zz (t) : F (u t) = 0 := (zero _).mp (mem_range_self t)
  let q := r.trans r
  have inv (t) : 0 < F (q.symm (u t)) := by
    have off : Disjoint (q.symm '' {z | 0 ≤ F z}) (range u) := by
      refine disjoint_left.mpr ?_
      rintro _ ⟨x,hx,rfl⟩ ⟨s,e⟩
      exact (n s).not_ge ((q.eq_symm_apply.mp e).symm ▸ (show 0 ≤ F x from hx))
    rcases coordinate_sign (cp.isPreconnected.image q.symm q.symm.continuous.continuousOn)
        cf zero off with d|d
    · exact False.elim ((b t).not_ge (d _ ⟨r (u t),(a t).le,
        show r.symm (r.symm (r (u t))) = r.symm (u t) by rw [r.symm_apply_apply]⟩).le)
    exact d _ ⟨u t,(zz t).ge,rfl⟩
  have side (T : ℂ ≃ₜ ℂ) (pos' : ∀ t, 0 < F (T.symm (u t))) :
      (∀ x, F x ≤ 0 → F (T x) < 0) ∨ (∀ x, F x ≤ 0 → 0 < F (T x)) := by
    have off : Disjoint (T '' {z | F z ≤ 0}) (range u) := by
      refine disjoint_left.mpr ?_
      rintro _ ⟨x,hx,rfl⟩ ⟨s,e⟩
      have v := pos' s
      rw [e,T.symm_apply_apply] at v
      exact v.not_ge hx
    exact (coordinate_sign (cn.isPreconnected.image T T.continuous.continuousOn)
      cf zero off).imp (fun y x h => y _ ⟨x,h,rfl⟩) (fun y x h => y _ ⟨x,h,rfl⟩)
  have down := (side q inv).resolve_right (fun e => (n 0).not_ge (e _ (zz 0).le).le)
  have up := (side r b).resolve_left (fun e => (a 0).not_ge (e _ (zz 0).le).le)
  exact False.elim (nest_impossible cov hf hu pu over cf zero down up)

end Surface.Epstein
end

