/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Covering.SurfaceLiftedCurves

@[expose] public section
open Surface.Bigon Surface.Curves
/-! # Free homotopy and common deck monodromy

Lift the homotopy on one period. Its two vertical edges agree after
applying the deck transformation of the lifted initial loop.
-/
open Set Function Topology Filter Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Covering

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
  [SimplyConnectedSpace T] [LocallyPathConnectedSpace T] {p : T → S}

/-- A lift of a periodic path is equivariant under its deck monodromy. -/
theorem periodic_lift_deck (cov : IsCoveringMap p) {f : ℝ → S}
    (per : Periodic f 1) {u : ℝ → T} (cu : Continuous u)
    (pu : ∀ t, p (u t) = f t) :
    ∃ d : T ≃ₜ T, (∀ z, p (d z) = p z) ∧ ∀ t, d (u t) = u (t+1) := by
  have eq : p (u 0) = p (u 1) := by rw [pu,pu,← per 0]; simp
  obtain ⟨d,h,over⟩ := universal_deck_at cov eq
  refine ⟨d,over,congrFun (cov.eq_of_comp_eq (d.continuous.comp cu)
    (cu.comp (continuous_id.add continuous_const)) (funext fun t => ?_) 0 ?_)⟩
  · change p (d (u t)) = p (u (t+1))
    rw [over,pu,pu,per]
  · simpa using h

omit [SimplyConnectedSpace T] [LocallyPathConnectedSpace T] in
/-- Extend the lift of one period of a freely homotopic loop, preserving
the same deck monodromy, and retain the connecting path between the
initial points of the two lifts. -/
theorem _root_.Surface.Curves.Move.common_deck (cov : IsCoveringMap p) {f g : ℝ → S}
    (hf : Continuous f) (pf : Periodic f 1) {v : ℝ → T}
    (cv : Continuous v) (pv : ∀ t, p (v t) = g t)
    (d : T ≃ₜ T) (over : ∀ z, p (d z) = p z)
    (step : ∀ t, d (v t) = v (t+1)) (mv : Move ∅ f g) :
    ∃ (u : C(ℝ,T)) (_ : Path (u 0) (v 0)), (∀ t, p (u t) = f t) ∧
      (∀ t, d (u t) = u (t+1)) := by
  obtain ⟨H,_,loop,start,last⟩ := mv.symm
  let a : C(I,T) := ⟨v ∘ Subtype.val,cv.comp continuous_subtypeVal⟩
  have base (s : I) : H (0,s) = p (a s) := (start s).trans (pv s).symm
  let F := cov.liftHomotopy H a base
  have proj (z : I × I) : p (F z) = H z :=
    congrFun (cov.liftHomotopy_lifts H a base) z
  have zero (s : I) : F (0,s) = a s := cov.liftHomotopy_zero H a base s
  have eq : (fun r : I => d (F (r,0))) = fun r : I => F (r,1) := by
    apply cov.eq_of_comp_eq (d.continuous.comp
      (F.continuous.comp (continuous_id.prodMk continuous_const)))
      (F.continuous.comp (continuous_id.prodMk continuous_const)) _ 0
    · change d (F (0,0)) = F (0,1)
      rw [zero,zero]
      simpa [a] using step 0
    · funext r
      change p (d (F (r,0))) = p (F (r,1))
      rw [over,proj,proj,loop]
  obtain ⟨u,⟨st,pr⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    (⟨f,hf⟩ : C(ℝ,S)) 0 (F (1,0)) ((proj (1,0)).trans (last 0))
  have onI : (fun s : I => u (s:ℝ)) = fun s : I => F (1,s) := by
    refine cov.eq_of_comp_eq (u.continuous.comp continuous_subtypeVal)
      (F.continuous.comp (continuous_const.prodMk continuous_id)) (funext fun s => ?_) 0 st
    exact (congrFun pr s.val).trans ((proj (1,s)).trans (last s)).symm
  have eq1 : d (u 0) = u 1 := by rw [st,congrFun eq 1,show u 1 = F (1,1) from congrFun onI 1]
  have su : ∀ t : ℝ, d (u t) = u (t+1) := congrFun
    (cov.eq_of_comp_eq (d.continuous.comp u.continuous)
      (u.continuous.comp (continuous_id.add continuous_const))
      (funext fun t => by
        change p (d (u t)) = p (u (t+1))
        have pr' (t : ℝ) : p (u t) = f t := congrFun pr t
        rw [over,pr',pr',pf]) 0 (by simpa using eq1))
  let b : Path (v 0) (u 0) := ⟨⟨fun t => F (t,0),
    F.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    by change F (0,0) = v 0; rw [zero]; rfl,st.symm⟩
  exact ⟨u,b.symm,congrFun pr,su⟩

end Surface.Covering
end
