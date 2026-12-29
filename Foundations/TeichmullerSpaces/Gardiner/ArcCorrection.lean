/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.ArcCoordinates
public import Foundations.TeichmullerSpaces.Gardiner.BoxCorrection

@[expose] public section
open Set Filter Metric Topology Function Surface Surface.Disk Thurston
open scoped unitInterval Real
noncomputable section
namespace Teichmuller.Gardiner

/-! # Transplanting the smooth connector to a circular edge -/
open ArcCoordinates

private theorem undo_coordinates (B : OpenPartialHomeomorph ℂ ℂ)
    {x : ℂ} (hx : x ∈ B.source) (pos : ChartPositive B x)
    {F : ℂ → ℂ} (p : ChartPositive (F ∘ B) x) : ChartPositive F (B x) := by
  have inv := pos.localInverse (g := ⇑B.symm)
    ((B.open_source.eventually_mem hx).mono fun _ h => B.left_inv h)
  have h : ChartPositive (F ∘ B) (B.symm (B x)) := by rw [B.left_inv hx]; exact p
  apply (h.comp inv).congr
  filter_upwards [B.open_target.eventually_mem (B.map_source hx)] with y hy
  exact congrArg F (B.right_inv hy).symm

theorem open_arc_of_connector (conn : SmoothConnectorData) : OpenArcSmoothing := by
  intro e z s hs n hn i _ _ h0 h1 U op sub inside
  obtain ⟨B,src,into,pos,l,r,track⟩ := exists_coordinates e z hs hn i h0 h1 op inside
  have domain : box ⊆ (B.trans e).source := fun _ h => ⟨src h,sub (into h)⟩
  have p0 : ChartPositive (B.trans e) 0 := l.comp (pos _ (src (by simp [box])))
  have p1 : ChartPositive (B.trans e) 1 := r.comp (pos _ (src (by simp [box])))
  obtain ⟨h,off,reg⟩ := box_correction conn (B.trans e) domain p0 p1
  have out (w : ℂ) (hw : w ∉ box) : h w = w :=
    (off w (fun m => hw (core_sub m))).self_of_nhds
  obtain ⟨g,act,extg⟩ := transplant B.symm h compact_box src out

  refine ⟨g,?_,?_⟩
  · have cp : IsCompact (B '' box) :=
      compact_box.image_of_continuousOn (B.continuousOn.mono src)
    intro w hw
    have m : w ∉ B '' box := fun h => hw (into.image_subset h)
    filter_upwards [cp.isClosed.isOpen_compl.eventually_mem m] with y hy
    exact extg y hy
  · intro t
    obtain ⟨x,hx,hxt,either⟩ := track t
    rw [← hxt]
    apply undo_coordinates B hx (pos _ hx)
    have p : ChartPositive ((⇑e ∘ ⇑B) ∘ ⇑h) (x:ℂ) := by
      by_cases m : x ∈ Icc (0:ℝ) 1
      · exact reg x m
      · have h' : (x:ℂ) ∉ core := fun hv => m (Ioo_subset_Icc_self hv.1)
        apply ((either.resolve_left m).comp (pos _ hx)).congr
        filter_upwards [off _ h'] with y hy
        exact congrArg (⇑e ∘ ⇑B) hy
    apply p.congr
    filter_upwards [B.open_source.eventually_mem hx] with w hw
    change e (g (B w)) = e (B (h w))
    rw [act _ (B.map_source hw)]
    change e (B (h (B.symm (B w)))) = _
    rw [B.left_inv hw]

end Teichmuller.Gardiner
end
