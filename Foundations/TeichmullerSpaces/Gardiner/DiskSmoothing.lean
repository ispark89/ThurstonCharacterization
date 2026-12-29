/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.CoreSmoothing
public import Foundations.TeichmullerSpaces.Gardiner.PlanarAssembly

@[expose] public section
open Set Filter Topology Metric Surface Surface.Disk Surface.Isotopy Surface.FiniteType Thurston
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Gardiner

/-- A compactly supported change strictly inside a chart disk is
isotopic to the identity on the whole surface. -/
theorem disk_support_isotopic {X : Type} [TopologicalSpace X] [T2Space X]
    (a : OpenPartialHomeomorph X ℂ) {z : ℂ} {r s : ℝ} (rp : 0 < r) (sr : s < r)
    (inc : closedBall z r ⊆ a.target) (h : X ≃ₜ X)
    (off : ∀ x ∉ a.symm '' closedBall z s, h x = x) :
    SurfaceIsotopicRel (Homeomorph.refl X).toContinuousMap h.toContinuousMap ∅ := by
  let t := (Homeomorph.mulRight₀ (r:ℂ) (by exact_mod_cast rp.ne')).trans (Homeomorph.addRight z)
  have dist_t (w : ℂ) : dist (t w) z = ‖w‖ * r := by
    change dist (w * (r:ℂ) + z) z = _
    rw [dist_eq_norm,add_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  have sub : (UnitDisk : Set ℂ) ⊆ (a.transHomeomorph t.symm).target := by
    intro w hw
    apply inc
    change t w ∈ closedBall z r
    rw [mem_closedBall,dist_t]
    exact mul_le_of_le_one_left rp.le (mem_closedBall_zero_iff.mp hw)
  obtain ⟨D,_,act,int⟩ := chart_isotopyCell (a.transHomeomorph t.symm) sub
  have inside : a.symm '' closedBall z s ⊆ interior D.A := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨u,rfl⟩ := t.surjective w
    have hu : ‖u‖ < 1 := by
      have e := (mem_closedBall.mp hw).trans_lt sr
      rw [dist_t] at e
      exact (mul_lt_mul_iff_left₀ rp).mp (by rwa [one_mul])
    let q : UnitDisk := ⟨u,mem_closedBall_zero_iff.mpr hu.le⟩
    exact (show (D.e q).val = a.symm (t u) from act q) ▸ ((int q).mpr hu)
  have out (x : X) (hx : x ∉ interior D.A) := off x (fun h => hx (inside h))
  have ext (x : X) (hx : x ∉ D.A) := out x (fun y => hx (interior_subset y))
  have pres : h '' D.A = D.A := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      by_contra he
      exact he ((h.injective (ext _ he)).symm ▸ hy)
    · intro hx
      refine ⟨h.symm x,?_,h.apply_symm_apply x⟩
      by_contra he
      have eq : x = h.symm x := (h.apply_symm_apply x).symm.trans (ext _ he)
      exact he (eq ▸ hx)
  obtain ⟨v,iso,onD,away⟩ := D.restrict_isotopic h pres (fun x hx => out x hx.2)
    (P := ∅) (by simp) (by simp)
  have eq : v = h := Homeomorph.ext fun x => by
    by_cases m : x ∈ D.A
    · exact onD x m
    · exact (away x m).trans (ext x m).symm
  rwa [eq] at iso


attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {M N : MarkedRiemannSurface S P}

/-- On a preassigned disk, regularity on the entire closed half-disk is
achieved by a correction in the unmarked class. Outside the outer disk
the previous representative is unchanged as a germ. -/
theorem smooth_prescribed_patch {u : M.X ≃ₜ N.X} {x : M.X} (D : RoundPatch u x)
    (v : M.X ≃ₜ N.X) (pos : IsOrientationPreservingMarking (M.f.trans v))
    (pair : MapsTo v D.outer (chartAt ℂ (u x)).source) :
    ∃ k : M.X ≃ₜ N.X,
      SurfaceIsotopicRel (M.f.trans k).toContinuousMap (M.f.trans v).toContinuousMap ∅ ∧
      (∀ y ∉ D.outer, k =ᶠ[𝓝 y] v) ∧ ∀ y ∈ D.core, PositiveC1At k y := by
  let a := chartAt ℂ x
  let b := chartAt ℂ (u x)
  let e := (a.symm.trans v.toOpenPartialHomeomorph).trans b
  let s := (D.r/2 + D.r)/2
  have rs := D.pos
  have ls : D.r/2 < s := by unfold s; linarith
  have sr : s < D.r := by unfold s; linarith
  have ss := closedBall_subset_closedBall (x := a x) sr.le
  have ax := mem_closedBall_self (x := a x) rs.le
  have bx : v (a.symm (a x)) ∈ b.source := pair (mem_image_of_mem _ ax)
  have hz : a x ∈ e.source := ⟨⟨D.inside ax,trivial⟩,bx⟩
  have ori := positive_coordinate_change (M := M) (N := N) v pos x (u x) (D.inside ax) bx
  obtain ⟨f,_,off,reg⟩ := smooth_disk_inside e (half_pos rs) ls hz ori
  obtain ⟨g,on,away⟩ := transplant a f (isCompact_closedBall _ _) (ss.trans D.inside) off
  have iso := disk_support_isotopic a rs sr D.inside g away
  obtain ⟨H,hH⟩ := (iso.precomposeHomeo M.f (P := ∅) (by simp)).postcomp v
  refine ⟨g.trans v,⟨H.symm,fun t => hH (unitInterval.symm t)⟩,?_,?_⟩
  · intro y hy
    filter_upwards [D.compact_outer.isClosed.isOpen_compl.mem_nhds hy] with w hw
    exact congrArg v (away _ fun k => hw (image_mono ss k))
  intro y hy
  obtain ⟨ys,_⟩ := D.chart_outer (D.in_core hy)
  have fw : f (a y) ∈ closedBall (a x) s := by
    by_contra h
    have yw : a y ∈ closedBall (a x) s := closedBall_subset_closedBall ls.le (D.chart_core hy)
    exact h ((f.injective (off _ h)).symm ▸ yw)
  have gy : v (g y) ∈ b.source := by
    rw [on y ys]
    exact pair (mem_image_of_mem _ (ss fw))
  apply ChartPositive.rechart (u := g.trans v) (i := x) (j := u x) (i' := y)
    (j' := (g.trans v) y) _ ys gy (mem_chart_source _ _) (mem_chart_source _ _)
  apply (reg _ (D.chart_core hy)).congr
  filter_upwards [a.open_target.mem_nhds (a.map_source ys)] with w hw
  change b (v (g (a.symm w))) = b (v (a.symm (f w)))
  rw [on _ (a.map_target hw),a.right_inv hw]


/-- Smooth a marking on the prescribed cores of any finite family of
pairwise disjoint chart disks. No smoothing input is needed. -/
theorem smooth_disjoint_patches {ι : Type} {u : M.X ≃ₜ N.X} {x : ι → M.X}
    (D : ∀ i, RoundPatch u (x i)) (F : Finset ι)
    (ori : IsOrientationPreservingMarking (M.f.trans u))
    (sep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (D i).outer (D j).outer) :
    ∃ v : M.X ≃ₜ N.X,
      SurfaceIsotopicRel (M.f.trans v).toContinuousMap (M.f.trans u).toContinuousMap ∅ ∧
      (∀ y, (∀ i ∈ F, y ∉ (D i).outer) → v y = u y) ∧
      ∀ i ∈ F, ∀ y ∈ (D i).core, PositiveC1At v y := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨u,⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => (M.f.trans u).isHomeomorph⟩,
      fun _ _ => rfl,by simp⟩
  | @insert i F ni ih =>
    have old (j : ι) (hj : j ∈ F) : j ∈ insert i F := Finset.mem_insert.mpr (Or.inr hj)
    have new := Finset.mem_insert_self i F
    obtain ⟨v,iso,off,reg⟩ := ih fun j hj k hk => sep j (old j hj) k (old k hk)
    have dis (j : ι) (hj : j ∈ F) := Set.disjoint_left.mp
      (sep i new j (old j hj) (fun eq => ni (eq.symm ▸ hj)))
    have pair : MapsTo v (D i).outer (chartAt ℂ (u (x i))).source := by
      intro y hy
      rw [off y (fun j hj => dis j hj hy)]
      exact (D i).partner hy
    obtain ⟨k,r,away,act⟩ := smooth_prescribed_patch (M := M) (N := N)
      (D i) v (Teichmuller.Hubbard.orientation_of_isotopic iso ori) pair
    refine ⟨k,r.trans iso,fun y hy => (away y (hy i new)).self_of_nhds.trans
      (off y (fun j hj => hy j (old j hj))),?_⟩
    intro j hj y hy
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact act y hy
    · exact (reg j hj y hy).congr (away y (fun m => dis j hj m ((D j).in_core hy)))

/-- Arbitrarily many marked points may be restored after smoothing the
disjoint patches. Smooth postcomposition preserves all the regular cores,
including those crossed by a marked point during transport. -/
theorem relative_smoothing_disjoint [CompactSpace S] (M N : MarkedRiemannSurface S P)
    (fin : P.Finite) (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g)
    {ι : Type} {x : ι → M.X} (D : ∀ i, RoundPatch (M.f.symm.trans N.f) (x i))
    (F : Finset ι) (sep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (D i).outer (D j).outer) :
    ∃ v : M.X ≃ₜ N.X, SurfaceIsotopicRel (M.f.trans v).toContinuousMap N.f.toContinuousMap P ∧
      ∀ i ∈ F, ∀ y ∈ (D i).core, PositiveC1At v y := by
  let u := M.f.symm.trans N.f
  have eq : M.f.trans u = N.f := Homeomorph.ext fun y => congrArg N.f (M.f.symm_apply_apply y)
  have ori : IsOrientationPreservingMarking (M.f.trans u) := by rw [eq]; exact N.orientation
  obtain ⟨v,iso,_,reg⟩ := smooth_disjoint_patches (M := M) (N := N) D F ori sep
  rw [show M.f.trans (M.f.symm.trans N.f) = N.f from eq] at iso
  obtain ⟨g,hg,r⟩ := smooth_marking_correction (M := M) (N := N) fin ft v iso
  refine ⟨v.trans g,r,fun i hi y hy => ?_⟩
  exact chartPositive_trans (u := v) (v := g) (x := y) (i := y) (j := v y) (k := g (v y))
    (mem_chart_source _ _) (mem_chart_source _ _) (reg i hi y hy) (hg (v y))

end Teichmuller.Gardiner
end
