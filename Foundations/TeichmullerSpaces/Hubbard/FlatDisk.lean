/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.ChartSlope
public import Foundations.TeichmullerSpaces.Hubbard.DiskBounds

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat Teichmuller.Extremal
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}

/-- Start at the regular end of a radius and approach its centre by closed induction. -/
theorem radial_extension {W : Type} [MetricSpace W] (f : ℂ → W) {R C : ℝ}
    (ct : ContinuousOn f (Metric.ball 0 R))
    (lip : ∀ z : ℂ, ‖z‖ < R → z ≠ 0 → ∀ᶠ w in 𝓝 z, dist (f w) (f z) ≤ C * dist w z)
    (v : ℂ) (hv : ‖v‖ < R) : dist (f v) (f 0) ≤ C * ‖v‖ := by
  by_cases h : v = 0
  · simp [h]
  let z := fun t : ℝ => (1-t) • v
  have cz : Continuous z := by unfold z; fun_prop
  have bd {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖z t‖ < R := by
    rw [show z t = (1-t) • v from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_left (norm_nonneg v) (sub_le_self 1 ht.1)).trans_lt hv
  let S := {t : ℝ | dist (f v) (f (z t)) ≤ C * (t * ‖v‖)}
  have cl : IsClosed (S ∩ Icc 0 1) := by
    have c : ContinuousOn (fun t => C * (t * ‖v‖) - dist (f v) (f (z t))) (Icc 0 1) :=
      (continuousOn_const.mul (continuousOn_id.mul continuousOn_const)).sub
        (continuous_dist.comp_continuousOn (continuousOn_const.prodMk
          (ct.comp cz.continuousOn fun _ ht => by simpa [Metric.mem_ball] using bd ht)))
    rw [inter_comm]
    simpa [S,preimage_ofPred_eq,Ici,sub_nonneg] using
      c.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0:ℝ)))
  have last : (1:ℝ) ∈ S := by
    apply cl.mem_of_ge_of_forall_exists_gt (by simp [S,z]) zero_le_one
    rintro x ⟨hx,xa,xb⟩
    have l := cz.continuousAt.eventually (lip (z x) (bd ⟨xa,xb.le⟩)
      (smul_ne_zero (sub_pos.mpr xb).ne' h))
    obtain ⟨y,xy,yb,m⟩ := ((show ∀ᶠ y in 𝓝[>] x, x < y from self_mem_nhdsWithin).and
      (((eventually_lt_nhds xb).and l).filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨y,?_,xy,yb.le⟩
    rw [dist_comm (z y),dist_eq_norm,show z x - z y = (y-x) • v by
      unfold z; rw [← sub_smul]; ring_nf,norm_smul,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr xy),dist_comm] at m
    change dist (f v) (f (z x)) ≤ C * (x * ‖v‖) at hx
    change dist (f v) (f (z y)) ≤ C * (y * ‖v‖)
    linarith [dist_triangle (f v) (f (z x)) (f (z y))]
  simpa [S,z] using last

def FlatModel.restrict (M : FlatModel q K) : C(↥(Pᶜ), M.space) :=
  ⟨fun x => M.e x.val,M.e.continuous.comp continuous_subtypeVal⟩

theorem FlatModel.diskData [CompactSpace X] [ConnectedSpace X] (M : FlatModel q K)
    (nz : ∃ x, x ∉ q.zeroLocus) : DiskTrackData P M.restrict := by
  classical
  intro x
  let e : Coordinate X := ⟨chartAt ℂ x,chart_mem_atlas _ _⟩
  have xs : x ∈ e.val.source := mem_chart_source _ _
  let a := e.val x
  have atg : a ∈ e.val.target := e.val.map_source xs
  have ax : e.val.symm a = x := e.val.left_inv xs
  let m := decide (x ∈ P)
  have mark : m = true ↔ x ∈ P := decide_eq_true_iff
  obtain ⟨B,bp,coeff⟩ := chart_sqrt_bound q e atg (m := m) (by rwa [ax])
  have near : ∀ᶠ y in 𝓝 x, y ∉ singularSet q \ {x} :=
    ((singularSet_finite nz).sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds
      (show x ∉ singularSet q \ {x} by simp)
  have near' : ∀ᶠ y in 𝓝 (e.val.symm a), y ∉ singularSet q \ {x} := by rwa [ax]
  obtain ⟨R,rp,ball⟩ := Metric.eventually_nhds_iff.mp
    ((show ∀ᶠ z in 𝓝 a, z ∈ e.val.target from e.val.open_target.mem_nhds atg).and
      (((e.val.continuousAt_symm atg).eventually near').and coeff))
  let Y := fun z : ℂ => e.val.symm (z+a)
  have dz {z : ℂ} (hz : ‖z‖ < R) : dist (z+a) a < R := by simpa [dist_eq_norm] using hz
  have chart {z : ℂ} (hz : ‖z‖ < R) : e.val (Y z) = z+a := e.val.right_inv (ball (dz hz)).1
  have reg {z : ℂ} (hz : ‖z‖ < R) (ne : z ≠ 0) : Y z ∉ singularSet q := by
    intro h
    refine (ball (dz hz)).2.1 ⟨h,?_⟩
    intro eq
    have eq' : Y z = x := eq
    have za := chart hz
    rw [eq'] at za
    exact ne (add_right_cancel (show z+a = 0+a by rw [zero_add]; exact za.symm))
  have cy : ContinuousOn Y (Metric.ball 0 R) :=
    e.val.continuousOn_symm.comp (continuous_id.add continuous_const).continuousOn
      (fun z hz => (ball (dz (z := z) (by simpa [Metric.mem_ball] using hz))).1)
  let C := 2 * ‖stretch 1 (1/K)‖ * B
  have localSpeed (z : ℂ) (hz : ‖z‖ < R) (ne : z ≠ 0) :
      ∀ᶠ w in 𝓝 z, dist (M.e (Y w)) (M.e (Y z)) ≤
        (if m then C / Real.sqrt ‖z‖ else C) * dist w z := by
    have sp := M.regular_speed e (e.val.map_target (ball (dz hz)).1) (reg hz ne)
    have inc := Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball 0 R by simpa [Metric.mem_ball])
    have lim : ContinuousAt Y z := cy.continuousAt inc
    filter_upwards [lim.eventually sp,inc] with w hw wb
    have cb := (ball (dz hz)).2.2 (by simpa using ne)
    rw [add_sub_cancel_right] at cb
    rw [chart (z := w) (by simpa [Metric.mem_ball] using wb),chart hz,dist_add_right] at hw
    refine hw.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    refine (mul_le_mul_of_nonneg_left cb (by positivity : 0 ≤ 2 * ‖stretch 1 (1/K)‖)).trans ?_
    simp only [C, mul_ite,← mul_div_assoc,le_refl]
  let U := e.val.source ∩ e.val ⁻¹' Metric.ball a R
  have un : U ∈ 𝓝 x := inter_mem (e.val.open_source.mem_nhds xs)
    (e.val.continuousAt xs (Metric.ball_mem_nhds _ rp))
  let φ : C(↥(U ∩ Pᶜ : Set X), ↥(TrackDisk R m)) := by
    refine ⟨fun p => ⟨e.val p.val - a,?_,?_⟩,?_⟩
    · rw [← dist_eq_norm]; exact p.property.1.2
    · intro hm eq
      apply p.property.2
      have same := e.val.injOn p.property.1.1 xs (sub_eq_zero.mp eq)
      exact same.symm ▸ mark.mp hm
    · exact ((e.val.continuousOn.comp_continuous continuous_subtypeVal
        fun p => p.property.1.1).sub continuous_const).subtype_mk _
  let ψ : C(↥(TrackDisk R m), ↥(Pᶜ : Set X)) := by
    refine ⟨fun p => ⟨Y p.val,?_⟩,?_⟩
    · by_cases h : p.val = 0
      · change Y p.val ∉ P
        rw [h,show Y 0 = x by simp [Y,ax]]
        exact fun i => p.property.2 (mark.mpr i) h
      · exact fun i => reg p.property.1 h (Or.inl i)
    · exact (cy.comp_continuous continuous_subtypeVal fun p => by
        simpa [Metric.mem_ball] using p.property.1).subtype_mk _
  refine ⟨U,un,R,C,m,φ,ψ,rp,by unfold C; positivity,?_,?_⟩
  · intro p
    change e.val.symm (e.val p.val - a + a) = _
    rw [sub_add_cancel,e.val.left_inv p.property.1.1]
  intro z
  by_cases zn : z.val = 0
  · have nm : m ≠ true := fun h => z.property.2 h zn
    have lip := fun u hu hn => (show ∀ᶠ v in 𝓝 u,
      dist (M.e (Y v)) (M.e (Y u)) ≤ C * dist v u by simpa [nm] using localSpeed u hu hn)
    exact Eventually.of_forall fun w => by
      change dist (M.e (Y w.val)) (M.e (Y z.val)) ≤ _ * dist w.val z.val
      rw [zn,dist_zero_right,ite_eq_right nm]
      exact radial_extension _ (M.e.continuous.comp_continuousOn cy) lip w.val w.property.1
  · exact continuous_subtypeVal.continuousAt.eventually (localSpeed z.val z.property.1 zn)

end Teichmuller.Hubbard
