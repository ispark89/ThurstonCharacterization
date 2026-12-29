/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinTransport
@[expose] public section
/-! Build a pair in one oriented chart using a cutoff ratio. Extend along a return path by preconnected induction. Self-intersections cause no obstruction. -/
open Set Function Filter Topology Surface Thurston Metric
open scoped unitInterval ComplexConjugate
noncomputable section
namespace Surface.Epstein.Transport
open Surface.Curves
open Surface.Orientation
variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
local instance : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace Plane S

def ratio (a b z : ℂ) (r : ℝ) := (z-a)/(z-a-(r:ℂ)*(b-a))

theorem local_pair (c : OpenPartialHomeomorph S ℂ) (o : ℂ) {r : ℝ}
    {U : Set S} (op : IsOpen U) (sub : closedBall o r ⊆ c.target)
    (inside : ∀ z ∈ closedBall o r, c.symm z ∈ U)
    {x y : S} (hx : x ∈ c.source) (hy : y ∈ c.source)
    (ax : c x ∈ ball o r) (ay : c y ∈ ball o r) (ne : x ≠ y)
    (tx : test c x) (ty : test c y) :
    ∃ (F : S → ℂ) (ρ : C(S,ℝ)), Pair x y F ∧ (∀ z ∉ U, F z = 1) ∧
      (∀ z ∈ c.source, F z = ratio (c x) (c y) (c z) (ρ z)) ∧
      (∀ z ∉ c.source, F z = 1) ∧ (∀ z ∈ c.source, c z ∈ ball o r → ρ z = 1) ∧ ∀ z, ρ z ∈ Icc (0:ℝ) 1 := by
  classical
  have kc := (isCompact_closedBall o r).image_of_continuousOn (c.continuousOn_symm.mono sub)
  obtain ⟨ρ,one,_,supp,bound⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen kc
    (op.inter c.open_source) (by rintro _ ⟨z,hz,rfl⟩; exact ⟨inside _ hz,c.map_target (sub hz)⟩)
  have plateau (z) (a : z ∈ c.source) (b : c z ∈ ball o r) : ρ z = 1 :=
    one ⟨c z,ball_subset_closedBall b,c.left_inv a⟩
  let D (z) := c z - c x - (ρ z:ℂ)*(c y-c x)
  let F (z) := if z ∈ c.source then (c z - c x)/D z else 1
  have off (z) (h : z ∉ tsupport ρ) : F z = 1 := by
    have n : z ≠ x := by
      rintro rfl
      exact one_ne_zero ((plateau _ hx ax).symm.trans (image_eq_zero_of_notMem_tsupport h))
    by_cases m : z ∈ c.source
    · have a := sub_ne_zero.mpr (show c z ≠ c x from fun e => n (c.injOn m hx e))
      simp [F,m,D,image_eq_zero_of_notMem_tsupport h,div_self a]
    · simp [F,m]
  have dn (z) (h : z ∈ c.source) (n : z ≠ y) : D z ≠ 0 := by
    intro e
    have b := (convex_ball o r) ax ay (sub_nonneg.mpr (bound z).2) (bound z).1 (sub_add_cancel _ _)
    have q : c z = (1-ρ z) • c x + ρ z • c y := by
      unfold D at e
      simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
      linear_combination e
    have t := plateau z h (q.symm ▸ b)
    rw [t,sub_self,zero_smul,one_smul,zero_add] at q
    exact n (c.injOn h hy q)
  have cd (z) (h : z ∈ c.source) : ContinuousAt D z :=
    ((c.continuousAt h).sub continuousAt_const).sub
      (ρ.continuous.continuousAt.ofReal.mul continuousAt_const)
  refine ⟨F,ρ,⟨?_,?_,?_⟩,fun z n => off z (fun h => n (supp h).1),
    fun z h => by simp [F,h,ratio,D],fun z h => by simp [F,h],plateau,bound⟩
  · intro z zx zy
    by_cases h : z ∈ c.source
    · have a := sub_ne_zero.mpr (show c z ≠ c x from fun e => zx (c.injOn h hx e))
      refine ⟨(((c.continuousAt h).sub (continuousAt_const (y:=c x))).div (cd z h) (dn z h zy)).congr ?_,
        by simpa [F,h] using div_ne_zero a (dn z h zy)⟩
      filter_upwards [c.open_source.mem_nhds h] with w hw
      simp [F,hw]
    · have m : z ∉ tsupport ρ := fun k => h (supp k).2
      refine ⟨(continuousAt_const (y:=(1:ℂ))).congr ?_,by rw [off z m]; exact one_ne_zero⟩
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds m] with w hw using (off w hw).symm
  · have a : Root x (fun z => c z - c x) := tx
    apply Root.congr (a.mul (G:=fun z => (D z)⁻¹) ?_)
    · filter_upwards [c.open_source.mem_nhds hx] with z hz
      simp [F,hz,div_eq_mul_inv]
    · filter_upwards [c.open_source.mem_nhds hx,eventually_ne_nhds ne] with z hz nz
      exact Good.inv (F:=D) ⟨cd z hz,dn z hz nz⟩
  · have a : Root y (fun z => c z - c y) := ty
    apply Root.congr (a.mul (G:=fun z => (c z - c x)⁻¹) ?_)
    · filter_upwards [c.open_source.mem_nhds hy,(c.continuousAt hy).preimage_mem_nhds
        (isOpen_ball.mem_nhds ay)] with z hz bz
      have e : D z = c z - c y := by unfold D; rw [plateau z hz bz]; push_cast; ring
      simp [F,hz,e,div_eq_mul_inv]
    · filter_upwards [c.open_source.mem_nhds hy,eventually_ne_nhds ne.symm] with z hz nz
      exact Good.inv (F:=fun z => c z - c x) ⟨(c.continuousAt hz).sub continuousAt_const,
        sub_ne_zero.mpr (fun e => nz (c.injOn hz hx e))⟩

omit [T2Space S] [ChartedSpace Plane S] in
theorem chart_radius (c : OpenPartialHomeomorph S ℂ) {x : S} (hx : x ∈ c.source)
    {U : Set S} (op : IsOpen U) (xu : x ∈ U) : ∃ r : ℝ, 0 < r ∧
    closedBall (c x) r ⊆ c.target ∧ ∀ z ∈ closedBall (c x) r, c.symm z ∈ U := by
  have h := (c.symm.continuousAt (c.map_source hx)).preimage_mem_nhds
    (op.mem_nhds (show c.symm (c x) ∈ U by rwa [c.left_inv hx]))
  obtain ⟨r,hr,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (c.open_target.mem_nhds (c.map_source hx)) h)
  exact ⟨r,hr,fun _ m => (s m).1,fun _ m => (s m).2⟩

variable [SecondCountableTopology S] [OrientedSurface S]
theorem transport {U : Set S} (op : IsOpen U) {x y : S} (path : JoinedIn U x y) :
    Link U x y := by
  obtain ⟨p,m⟩ := path
  have sub : range p ⊆ U := by rintro _ ⟨t,rfl⟩; exact m t
  refine (isPreconnected_range p.continuous).induction₂ (Link U) ?_
    (fun _ _ _ _ hy _ => Link.trans op (sub hy)) ?_ ⟨0,p.source⟩ ⟨1,p.target⟩
  · intro a ha
    let c := (chartAt Plane a).transHomeomorph frame.symm.toHomeomorph
    have h : a ∈ c.source := mem_chart_source _ _
    have t : test c a := by
      refine ⟨fun _ => 0,Eventually.of_forall fun z => ⟨continuousAt_const,?_⟩⟩
      rw [Complex.exp_zero,mul_one]; rfl
    obtain ⟨r,rp,s,u⟩ := chart_radius c h op (sub ha)
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [c.open_source.mem_nhds h,nearby c a h,
      (c.continuousAt h).preimage_mem_nhds (ball_mem_nhds (c a) rp)] with b hb eq k
    by_cases ne : a = b
    · exact Or.inl ne
    obtain ⟨F,_,q,off,_⟩ := local_pair c _ op s u h hb (mem_ball_self rp) k ne t (eq.mp t)
    exact Or.inr ⟨F,q,off⟩
  · rintro a b _ _ (e|⟨F,q,off⟩)
    · exact Or.inl e.symm
    · exact Or.inr ⟨_,q.flip,fun z h => by rw [off z h,inv_one]⟩

end Surface.Epstein.Transport
end
#print axioms Surface.Epstein.Transport.transport
