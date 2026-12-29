/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Topology.UrysohnsLemma
public import Foundations.SurfaceTopology.Curves.SimpleCurves

/-!
# Unicoherence via lifting to the real line

A closed separation of the overlap gives a real phase taking values zero
and one on its two pieces. Its exponential on the first closed set glues
to the constant one on the second. A global lift would have to agree
with two incompatible real phases on the overlap.
-/
@[expose] public section
open Set Function Topology
noncomputable section
namespace Surface.Curves
end Surface.Curves
namespace Surface.Epstein
open Surface.Curves

/-- Simply connected, locally path connected normal spaces are unicoherent.
Preconnectedness of the pieces suffices. -/
theorem unicoherent {E : Type*} [TopologicalSpace E] [NormalSpace E]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {A B : Set E} (ca : IsClosed A) (cb : IsClosed B)
    (pa : IsPreconnected A) (pb : IsPreconnected B) (cov : A ∪ B = univ) :
    IsPreconnected (A ∩ B) := by
  classical
  apply isPreconnected_closed_iff.mpr
  rintro U V cu cv sub ⟨a,ha,au⟩ ⟨b,hb,bv⟩
  by_contra no
  have dis : Disjoint ((A ∩ B) ∩ U) ((A ∩ B) ∩ V) :=
    disjoint_left.mpr fun x hx hy => no ⟨x,hx.1,hx.2,hy.2⟩
  obtain ⟨f,fU,fV,_⟩ := exists_continuous_zero_one_of_isClosed
    ((ca.inter cb).inter cu) ((ca.inter cb).inter cv) dis
  let r := fun x => 2 * Real.pi * f x
  have cr : Continuous r := continuous_const.mul f.continuous
  have zero {x : E} (hx : x ∈ A ∩ B) (hu : x ∈ U) : r x = 0 :=
    by unfold r; rw [show f x = 0 from fU ⟨hx,hu⟩,mul_zero]
  have full {x : E} (hx : x ∈ A ∩ B) (hv : x ∈ V) : r x = 2 * Real.pi :=
    by unfold r; rw [show f x = 1 from fV ⟨hx,hv⟩,mul_one]
  have agree {x : E} (hx : x ∈ A ∩ B) : Circle.exp (r x) = 1 := by
    rcases sub hx with hu|hv
    · rw [zero hx hu,Circle.exp_zero]
    · rw [full hx hv,Circle.exp_two_pi]
  have front : frontier A ⊆ A ∩ B := by
    have cover : Aᶜ ⊆ B := fun x hx =>
      (show x ∈ A ∪ B by rw [cov]; exact mem_univ x).resolve_left hx
    rw [frontier_eq_closure_inter_closure,ca.closure_eq]
    exact inter_subset_inter_right _ (closure_minimal cover cb)
  let g := A.piecewise (Circle.exp ∘ r) (fun _ => (1 : Circle))
  have cg : Continuous g := Continuous.piecewise (fun _ hx => agree (front hx))
    (Circle.exp.continuous.comp cr) continuous_const
  have ga : EqOn g (Circle.exp ∘ r) A := A.piecewise_eqOn _ _
  have gb {x : E} (hx : x ∈ B) : g x = 1 := by
    by_cases h : x ∈ A
    · exact (ga h).trans (agree ⟨h,hx⟩)
    · exact A.piecewise_eq_of_notMem _ _ h
  obtain ⟨L,⟨la,lift⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨g,cg⟩ a 0 (Circle.exp_zero.trans (gb ha.2).symm)
  have left : EqOn L r A := Circle.isCoveringMap_exp.eqOn_of_comp_eqOn pa
    L.continuous.continuousOn cr.continuousOn
    (fun x hx => (congrFun lift x).trans (ga hx)) ha.1 (la.trans (zero ha au).symm)
  have right : EqOn L (fun _ => 0) B := Circle.isCoveringMap_exp.eqOn_of_comp_eqOn pb
    L.continuous.continuousOn continuousOn_const
    (fun x hx => (congrFun lift x).trans ((gb hx).trans Circle.exp_zero.symm)) ha.2 la
  exact Real.two_pi_pos.ne ((right hb.2).symm.trans ((left hb.1).trans (full hb bv)))

end Surface.Epstein
end
open Surface.Epstein
#print axioms unicoherent
