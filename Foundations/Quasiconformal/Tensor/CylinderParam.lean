/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.FiniteType
public import Foundations.Quasiconformal.Tensor.SurfaceBeltrami

@[expose] public section
open Surface Surface.FiniteType
/-! # Univalent restrictions of an embedded cylinder -/
open Set
noncomputable section
namespace Quasiconformal.Tensor

def cylinderParam {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {P : Set X} (A : Cylinder P) (U : Set ℂ) (op : IsOpen U)
    (sub : U ⊆ strip A.h) (inj : InjOn A.g U) : Param X where
  U := U
  op := op
  f := A.g
  hol := A.hol.mono sub
  fin x := Set.Subsingleton.finite
    fun _ h _ l => inj h.1 l.1 ((show A.g _ = x from h.2).trans (show A.g _ = x from l.2).symm)

end Quasiconformal.Tensor
end
