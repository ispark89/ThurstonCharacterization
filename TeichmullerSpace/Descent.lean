/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Forget
public import TeichmullerSpace.ThurstonPullback
public import TeichmullerSpace.ThurstonMap

@[expose] public section

/-!
# Descending Thurston pullback to the quotient

The analytic and topological hypotheses are explicit. No choice of a section
of the quotient needs to be compatible with the markings.
-/

open Surface
open scoped Manifold

namespace Thurston

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {f : S → S} {M N L : MarkedRiemannSurface S P}

/-- Endpoint version of lifting isotopies starting at the identity. -/
def LiftsTo (f : S → S) (P Q : Set S) : Prop :=
  ∀ u : S ≃ₜ S, SurfaceIsotopicRel u.toContinuousMap (Homeomorph.refl S).toContinuousMap P →
    ∃ v : S ≃ₜ S, SurfaceIsotopicRel v.toContinuousMap (Homeomorph.refl S).toContinuousMap Q ∧
      ∀ x, f (v x) = u (f x)

abbrev LiftsIsotopies (f : S → S) (P : Set S) := LiftsTo f P P

/-- Given equivalent targets M and L, lift the isotopy discrepancy on S
and absorb the conformal change of coordinates in the holomorphic map. -/
theorem PullbackPair.changeTargetOver {Q : Set S} {B : MarkedRiemannSurface S Q}
    (p : PullbackPair f (M.remark Q) B) (e : TeichEquivalent L M)
    (lift : LiftsTo f P Q) : PullbackPair f (L.remark Q) B := by
  let := M.topology
  let := B.topology
  let := L.topology
  let := M.charted
  let := B.charted
  let := L.charted
  obtain ⟨b, g, hb, hg, comm⟩ := p
  obtain ⟨k, _, dki, hmark⟩ := e
  let u := (L.f.trans k).trans M.f.symm
  have hu : SurfaceIsotopicRel u.toContinuousMap (Homeomorph.refl S).toContinuousMap P := by
    have h := hmark.postcomp M.f.symm
    have he : M.f.symm.toContinuousMap.comp M.f.toContinuousMap =
        (Homeomorph.refl S).toContinuousMap := by
      ext x
      exact M.f.symm_apply_apply x
    rw [he] at h
    exact h
  obtain ⟨v, hv, hvf⟩ := lift u hu
  refine ⟨v.trans b, k.symm ∘ g, (hv.postcomp b).trans hb, dki.comp hg, ?_⟩
  intro x
  change k.symm (g (b (v x))) = L.f (f x)
  change ∀ x, g (b x) = M.f (f x) at comm
  rw [comm, hvf]
  change k.symm (M.f (M.f.symm (k (L.f (f x))))) = L.f (f x)
  rw [M.f.apply_symm_apply, k.symm_apply_apply]

theorem PullbackPair.changeTarget (p : PullbackPair f M N) (e : TeichEquivalent L M)
    (lift : LiftsIsotopies f P) : PullbackPair f L N :=
  PullbackPair.changeTargetOver (M := M) (L := L) (B := N) p e lift

/-- The geometric inputs. The first is the existence of a pulled-back
structure. The second is a lifting statement for the topological cover.
The third is uniqueness over a fixed target. -/
structure PullbackData (f : S → S) (P : Set S) : Prop where
  existsSource : ∀ M : MarkedRiemannSurface S P, ∃ N, PullbackPair f M N
  lift : LiftsIsotopies f P
  uniqueSource : ∀ {M N L : MarkedRiemannSurface S P},
    PullbackPair f M N → PullbackPair f M L → TeichEquivalent N L

namespace PullbackData

variable (D : PullbackData f P)

include D in
theorem total (τ : TeichmullerSpace S P) : ∃ υ, PullbackRel f τ υ := by
  obtain ⟨M, hM⟩ := Quotient.exists_rep (s := TeichSetoid S P) τ
  obtain ⟨N, p⟩ := D.existsSource M
  exact ⟨TeichmullerSpace.mk N, M, N, hM, rfl, p⟩

include D in
theorem singleValued {τ υ w : TeichmullerSpace S P}
    (h : PullbackRel f τ υ) (k : PullbackRel f τ w) : υ = w := by
  obtain ⟨A, B, hA, hB, p⟩ := h
  obtain ⟨C, E, hC, hE, q⟩ := k
  have eq : TeichEquivalent C A := TeichmullerSpace.mk_eq_mk.mp (hC.trans hA.symm)
  have eq' := D.uniqueSource (p.changeTarget eq D.lift) q
  exact hB.symm.trans ((TeichmullerSpace.mk_eq_mk.mpr eq').trans hE)

noncomputable def pullback (D : PullbackData f P) (τ : TeichmullerSpace S P) :
    TeichmullerSpace S P :=
  Classical.choose (D.total τ)

theorem graph (τ υ : TeichmullerSpace S P) : PullbackRel f τ υ ↔ D.pullback τ = υ := by
  have h : PullbackRel f τ (D.pullback τ) := Classical.choose_spec (D.total τ)
  exact ⟨D.singleValued h, fun e => e ▸ h⟩

theorem fixedPoint_iff :
    (∃ τ, Function.IsFixedPt D.pullback τ) ↔ HasHolomorphicRealization f P :=
  fixedPoint_iff_realization f P D.pullback D.graph

end PullbackData

/-- The analytic uniformization step is isolated from the dynamical step. -/
theorem rational_iff_fixedPoint (F : ThurstonMap S) (D : PullbackData F.f F.P)
    (uniformize : RationalRealization F ↔ HasHolomorphicRealization F.f F.P) :
    RationalRealization F ↔ ∃ τ, Function.IsFixedPt D.pullback τ :=
  uniformize.trans D.fixedPoint_iff.symm

end Thurston
