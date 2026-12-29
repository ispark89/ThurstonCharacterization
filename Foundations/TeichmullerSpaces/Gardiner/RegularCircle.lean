/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.InitialRepresentative
public import Foundations.SurfaceTopology.Disk.AngularGrid

@[expose] public section
open Set Filter Topology Metric Surface Surface.Disk Thurston Function
open scoped unitInterval
noncomputable section
namespace Teichmuller.Gardiner

/-! # Regularization on an intermediate circle

First protect every short arc meeting the old compactum. Next regularize
the finitely many endpoints by disk-supported germ corrections. This
leaves only the open arcs whose interiors miss the protected compactum.
All successive changes act on the source. -/

def rimPoint (z : ℂ) (s : ℝ) (w : Circle) := z + (s:ℂ) * w.val

theorem continuous_rimPoint (z : ℂ) (s : ℝ) : Continuous (rimPoint z s) :=
  continuous_const.add (continuous_const.mul continuous_subtypeVal)

theorem rimPoint_injective (z : ℂ) {s : ℝ} (hs : 0 < s) : Injective (rimPoint z s) := by
  intro x y h
  exact Subtype.ext (mul_left_cancel₀ (show (s:ℂ) ≠ 0 by exact_mod_cast hs.ne')
    (add_left_cancel h))

theorem rimPoint_range (z : ℂ) {s : ℝ} (hs : 0 < s) :
    range (rimPoint z s) = sphere z s := by
  have sn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    rw [mem_sphere,dist_eq_norm,rimPoint,add_sub_cancel_left,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,Circle.norm_coe,mul_one]
  · intro h
    have u : (x - z) / (s:ℂ) ∈ sphere (0:ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm,norm_div,← dist_eq_norm,mem_sphere.mp h,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,div_self hs.ne']
    refine ⟨⟨_,u⟩,?_⟩
    change z + (s:ℂ) * ((x-z) / (s:ℂ)) = x
    rw [mul_div_cancel₀ _ sn,add_sub_cancel]

def rimArc (z : ℂ) (s : ℝ) {n : ℕ} (i : Fin n) (t : I) :=
  rimPoint z s (circleGridArc n i t)

theorem rimArc_continuous (z : ℂ) (s : ℝ) {n : ℕ} (i : Fin n) :
    Continuous (rimArc z s i) :=
  (continuous_rimPoint z s).comp (circleGridArc n i).continuous

theorem rimArc_mem (z : ℂ) {s : ℝ} (hs : 0 < s) {n : ℕ} (i : Fin n) (t : I) :
    rimArc z s i t ∈ sphere z s := (rimPoint_range z hs).subset (mem_range_self _)

/-- One open circular edge. The correction may use an arbitrarily thin
open neighborhood of the open edge. At both ends the original map
is already regular. -/
def OpenArcSmoothing : Prop :=
  ∀ (e : OpenPartialHomeomorph ℂ ℂ) (z : ℂ) (s : ℝ), 0 < s →
    ∀ (n : ℕ), 2 < n → ∀ (i : Fin n),
    range (rimArc z s i) ⊆ e.source →
    (∀ t, SameOrientation (rimArc z s i t) id e) →
    ChartPositive e (rimArc z s i 0) → ChartPositive e (rimArc z s i 1) →
    ∀ U : Set ℂ, IsOpen U → U ⊆ e.source →
      (∀ t : I, 0 < t → t < 1 → rimArc z s i t ∈ U) →
      ∃ g : ℂ ≃ₜ ℂ, (∀ x ∉ U, g =ᶠ[𝓝 x] id) ∧
        ∀ t : I, ChartPositive (e ∘ g) (rimArc z s i t)

def Regularize (e : OpenPartialHomeomorph ℂ ℂ) (z : ℂ) (r : ℝ) (K : Set ℂ) : Prop :=
  ∃ g : ℂ ≃ₜ ℂ, (∀ x ∉ closedBall z r, g x = x) ∧ ∀ y ∈ K, ChartPositive (e ∘ g) y

namespace Regularize
variable {e : OpenPartialHomeomorph ℂ ℂ} {z : ℂ} {r s : ℝ} {K : Set ℂ}

theorem of_regular (good : ∀ y ∈ K, ChartPositive e y) : Regularize e z r K :=
  ⟨Homeomorph.refl ℂ,fun _ _ => rfl,good⟩

theorem mono {L : Set ℂ} (h : Regularize e z r K) (sub : L ⊆ K) : Regularize e z r L := by
  obtain ⟨g,off,act⟩ := h
  exact ⟨g,off,fun y hy => act _ (sub hy)⟩

theorem add_points (src : closedBall z r ⊆ e.source)
    (pos : ∀ w ∈ closedBall z r, SameOrientation w id e)
    (cp : IsCompact K) (h : Regularize e z r K) {V : Set ℂ}
    (fin : V.Finite) (sub : V ⊆ ball z r) : Regularize e z r (V ∪ K) := by
  classical
  induction V, fin using Set.Finite.induction_on with
  | empty => simpa using h
  | @insert x V _ vf ih =>
    have xv := sub (mem_insert x V)
    have prev := ih (insert_subset_iff.mp sub).2
    rw [insert_union]
    by_cases old : x ∈ V ∪ K
    · rwa [insert_eq_of_mem old]
    obtain ⟨g,off,act⟩ := prev
    obtain ⟨dom,ori⟩ := positive_precompose src pos g off
    have op : IsOpen (ball z r \ (V ∪ K)) := (isOpen_ball.sdiff (vf.isCompact.union cp).isClosed)
    obtain ⟨δ,hδ,inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (op.mem_nhds (show x ∈ ball z r \ (V ∪ K) from ⟨xv,old⟩))
    obtain ⟨k,_,away,good⟩ := smooth_disk_core_fixed (g.toOpenPartialHomeomorph.trans e)
      hδ (dom (ball_subset_closedBall xv)) (ori x (ball_subset_closedBall xv))
    refine ⟨k.trans g,fun y hy => ?_,fun y hy => ?_⟩
    · rw [Homeomorph.trans_apply,away _ (fun t => hy (ball_subset_closedBall (inc t).1)),off _ hy]
    · rcases hy with rfl|hy
      · exact good _ (mem_closedBall_self (half_pos hδ).le)
      apply (act y hy).congr
      have miss : y ∉ closedBall x δ := fun m => (inc m).2 hy
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds miss] with w hw
      exact congrArg (e ∘ g) (away w hw)


theorem add_arc (arc : OpenArcSmoothing) (src : closedBall z r ⊆ e.source)
    (pos : ∀ w ∈ closedBall z r, SameOrientation w id e)
    (hs : 0 < s) (sr : s < r) {n : ℕ} (hn : 2 < n) (i : Fin n)
    (cp : IsCompact K) (h : Regularize e z r K)
    (left : rimArc z s i 0 ∈ K) (right : rimArc z s i 1 ∈ K)
    (avoid : ∀ t : I, 0 < t → t < 1 → rimArc z s i t ∉ K) :
    Regularize e z r (range (rimArc z s i) ∪ K) := by
  obtain ⟨g,off,act⟩ := h
  obtain ⟨dom,ori⟩ := positive_precompose src pos g off
  have mem (t : I) : rimArc z s i t ∈ ball z r :=
    mem_ball.mpr ((mem_sphere.mp (rimArc_mem z hs i t)).trans_lt sr)
  let U := ball z r \ K
  have sub : U ⊆ (g.toOpenPartialHomeomorph.trans e).source :=
    fun _ m => dom (ball_subset_closedBall m.1)
  obtain ⟨k,away,reg⟩ := arc (g.toOpenPartialHomeomorph.trans e) z s hs n hn i
    (range_subset_iff.mpr fun t => dom (ball_subset_closedBall (mem t)))
    (fun t => ori _ (ball_subset_closedBall (mem t))) (act _ left) (act _ right)
    U (isOpen_ball.sdiff cp.isClosed) sub (fun t ht h => ⟨mem t,avoid t ht h⟩)
  refine ⟨k.trans g,fun y hy => ?_,?_⟩
  · have ky : k y = y := (away _ fun m => hy (ball_subset_closedBall m.1)).self_of_nhds
    rw [Homeomorph.trans_apply,ky,off _ hy]
  · rintro y (⟨t,rfl⟩|hy)
    · exact reg t
    · apply (act y hy).congr
      filter_upwards [away y (fun m => m.2 hy)] with w hw
      exact congrArg (e ∘ g) hw

end Regularize

/-- An angular subdivision fine enough that every closed arc touching C
lies in the regular locus, including at its two ends. -/
theorem fine_regular_arcs (e : OpenPartialHomeomorph ℂ ℂ) (z : ℂ) (s : ℝ)
    {C : Set ℂ} (cp : IsCompact C) (good : ∀ y ∈ C, ChartPositive e y) :
    ∃ n : ℕ, 2 < n ∧ ∀ i : Fin n, (range (rimArc z s i) ∩ C).Nonempty →
      ∀ x ∈ range (rimArc z s i), ChartPositive e x := by
  have op : IsOpen {w | ChartPositive e w} :=
    isOpen_iff_mem_nhds.mpr fun _ h => ChartPositive.eventually h
  obtain ⟨δ,hd,inc⟩ := cp.exists_thickening_subset_open op (fun w h => good w h)
  obtain ⟨ε,he,bound⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (continuous_rimPoint z s)) δ hd
  obtain ⟨n,hn,diam⟩ := arbitrarily_small_angular_grid (ε/2) (half_pos he)
  refine ⟨n,hn,?_⟩
  rintro i ⟨_,⟨a,rfl⟩,ha⟩ _ ⟨b,rfl⟩
  have window (t : I) : circleGridArc n i t ∈
      circleGrid n '' Ioo ((i.val:ℝ)-1/2) ((i.val:ℝ)+3/2) :=
    ⟨(i.val:ℝ)+t.val,⟨by linarith [t.property.1],by linarith [t.property.2]⟩,rfl⟩
  exact inc (mem_thickening_iff.mpr ⟨_,ha,
    bound ((diam i _ (window b) _ (window a)).trans_lt (half_lt_self he))⟩)


/-- All open edges can be treated without disturbing any previous edge
or any germ in C. The compact set C may meet the circle in a Cantor set. -/
theorem regularize_circle_of_open_arc (arc : OpenArcSmoothing)
    (e : OpenPartialHomeomorph ℂ ℂ) {z : ℂ} {r s : ℝ}
    (src : closedBall z r ⊆ e.source)
    (pos : ∀ w ∈ closedBall z r, SameOrientation w id e) (hs : 0 < s) (sr : s < r)
    {C : Set ℂ} (cp : IsCompact C) (good : ∀ y ∈ C, ChartPositive e y) :
    Regularize e z r (sphere z s ∪ C) := by
  classical
  obtain ⟨n,hn,fine⟩ := fine_regular_arcs e z s cp good
  let a (i : Fin n) := rimArc z s i
  let V := (range fun i => a i 0) ∪ (range fun i => a i 1)
  let safe := {i | (range (a i) ∩ C).Nonempty}
  let B := C ∪ ⋃ i ∈ safe, range (a i)
  let A (F : Finset (Fin n)) := (⋃ i ∈ F, range (a i)) ∪ (V ∪ B)
  have vf : V.Finite := (finite_range _).union (finite_range _)
  have vb : V ⊆ ball z r := by
    have mem (i : Fin n) (t : I) : a i t ∈ ball z r :=
      mem_ball.mpr ((mem_sphere.mp (rimArc_mem z hs i t)).trans_lt sr)
    rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact mem i 0
    · exact mem i 1
  have ca (i : Fin n) : IsCompact (range (a i)) := isCompact_range (rimArc_continuous z s i)
  have cb : IsCompact B := cp.union (safe.toFinite.isCompact_biUnion fun i _ => ca i)
  have reg : Regularize e z r B := by
    apply Regularize.of_regular
    rintro y (h|h)
    · exact good y h
    · obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp h
      exact fine i hi y hy
  have build (F : Finset (Fin n)) : Regularize e z r (A F) := by
    induction F using Finset.induction_on with
    | empty => simpa [A] using reg.add_points src pos cb vf vb
    | @insert i F hF ih =>
      rw [show A (insert i F) = range (a i) ∪ A F by
        unfold A; rw [Finset.set_biUnion_insert,union_assoc]]
      by_cases hi : i ∈ safe
      · exact ih.mono (union_subset (fun y hy => Or.inr (Or.inr (Or.inr
          (mem_iUnion₂.mpr ⟨i,hi,hy⟩)))) Subset.rfl)
      have cA : IsCompact (A F) := (F.finite_toSet.isCompact_biUnion
        fun j _ => ca j).union (vf.isCompact.union cb)
      refine ih.add_arc arc src pos hs sr hn i cA
        (Or.inr (Or.inl (Or.inl (mem_range_self i))))
        (Or.inr (Or.inl (Or.inr (mem_range_self i)))) ?_
      intro t ht ht'
      have hit (j : Fin n) (u : I) (q : a j u = a i t) : i = j ∧ t = u :=
        circleGridArc_interior_collision (by omega : 1 < n) ht ht'
          (rimPoint_injective z hs q.symm)
      rintro (old | ((⟨j,q⟩ | ⟨j,q⟩) | (m | m)))
      · obtain ⟨j,hj,u,q⟩ := mem_iUnion₂.mp old
        exact hF ((hit j u q).1.symm ▸ hj)
      · exact ht.ne (hit j 0 q).2.symm
      · exact ht'.ne (hit j 1 q).2
      · exact hi ⟨_,mem_range_self t,m⟩
      · obtain ⟨j,hj,u,q⟩ := mem_iUnion₂.mp m
        exact hi ((hit j u q).1.symm ▸ hj)
  apply (build Finset.univ).mono
  rintro x (h|h)
  · obtain ⟨w,rfl⟩ := (rimPoint_range z hs).symm.subset h
    obtain ⟨i,t,ht⟩ := circleGridArc_cover (by omega : 1 < n) w
    exact Or.inl (mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,t,congrArg (rimPoint z s) ht⟩)
  · exact Or.inr (Or.inr (Or.inl h))

end Teichmuller.Gardiner
end
