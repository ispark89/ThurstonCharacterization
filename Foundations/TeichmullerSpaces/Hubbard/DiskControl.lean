/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.DiskBounds
public import Foundations.TeichmullerSpaces.Hubbard.DiskTrack

@[expose] public section
open Set Topology Filter
noncomputable section
namespace Teichmuller.Hubbard

variable {X W : Type} [TopologicalSpace X] [MetricSpace W]

theorem localTrackBound_of_disk (P : Set X) (E : C(↥(Pᶜ : Set X),W))
    (data : DiskTrackData P E) : LocalTrackBound P E :=
  localTrackBound_of_disk_lemma P E (fun rp cp F lip => disk_track rp cp F lip) data

end Teichmuller.Hubbard
