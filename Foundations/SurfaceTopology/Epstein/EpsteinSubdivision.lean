/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinRegion
public import Foundations.SurfaceTopology.Epstein.EpsteinArcPair
public import Foundations.SurfaceTopology.Epstein.EpsteinDiskGlue
public import Foundations.SurfaceTopology.Epstein.EpsteinOpenArc
@[expose] public section
open Set Function Topology Surface Thurston Filter
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {A B C D U V W : Set S}


structure Chord (U T V W : Set S) : Prop where
  left : Region V
  right : Region W
  dis : Disjoint V W
  cover : V ∪ W = U \ T
  seam : frontier V ∩ U = T
  glue : IsDiskRegion V → IsDiskRegion W → IsDiskRegion U


end Surface.Epstein
end

