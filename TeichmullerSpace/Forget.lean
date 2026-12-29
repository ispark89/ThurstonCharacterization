/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.MarkedRiemannSurface

@[expose] public section
/-! # Forgetting marked points on the fixed reference surface -/

open Surface
universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P Q R : Set S}

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] in
/-- Restrict the set on which an isotopy is constant. -/
theorem SurfaceIsotopicRel.mono {X : Type u} [TopologicalSpace X] {a b : ContinuousMap S X}
    (h : SurfaceIsotopicRel a b Q) (sub : P ⊆ Q) : SurfaceIsotopicRel a b P := by
  obtain ⟨H, homeo⟩ := h
  exact ⟨{ toHomotopy := H.toHomotopy, prop' := fun t _ hx => H.eq_fst t (sub hx) }, homeo⟩

/-- Only on representatives can one freely replace the marked set. -/
def MarkedRiemannSurface.remark (M : MarkedRiemannSurface S P) (Q : Set S) :
    MarkedRiemannSurface S Q :=
  { X := M.X
    topology := M.topology
    hausdorff := M.hausdorff
    secondCountable := M.secondCountable
    connected := M.connected
    charted := M.charted
    analytic := M.analytic
    f := M.f
    orientation := M.orientation }

theorem TeichEquivalent.forget {M N : MarkedRiemannSurface S Q}
    (h : TeichEquivalent M N) (sub : P ⊆ Q) :
    TeichEquivalent (M.remark P) (N.remark P) := by
  let := N.topology
  obtain ⟨e, de, di, iso⟩ := h
  exact ⟨e, de, di, iso.mono sub⟩

namespace TeichmullerSpace

def forget (sub : P ⊆ Q) : TeichmullerSpace S Q → TeichmullerSpace S P :=
  Quotient.lift (fun M : MarkedRiemannSurface S Q => mk (M.remark P))
    fun _ _ h => mk_eq_mk.mpr (TeichEquivalent.forget h sub)

@[simp] theorem forget_mk (sub : P ⊆ Q) (M : MarkedRiemannSurface S Q) :
    forget sub (mk M) = mk (M.remark P) := rfl

@[simp] theorem forget_refl (τ : TeichmullerSpace S P) :
    forget (Set.Subset.refl P) τ = τ := by
  obtain ⟨M, rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) τ
  rfl

theorem forget_comp (hPQ : P ⊆ Q) (hQR : Q ⊆ R) (τ : TeichmullerSpace S R) :
    forget hPQ (forget hQR τ) = forget (hPQ.trans hQR) τ := by
  obtain ⟨M, rfl⟩ := Quotient.exists_rep (s := TeichSetoid S R) τ
  rfl

theorem forget_surjective (sub : P ⊆ Q) : Function.Surjective (forget sub) := by
  intro τ
  obtain ⟨M, rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) τ
  exact ⟨mk (M.remark Q), rfl⟩

end TeichmullerSpace
