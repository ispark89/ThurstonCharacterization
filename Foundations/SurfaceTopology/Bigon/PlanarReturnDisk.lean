/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Covering.ProperLine
public import Foundations.SurfaceTopology.Separation.SphereCut
public import Foundations.SurfaceTopology.Bigon.SurfaceReturn
public import Foundations.SurfaceTopology.Covering.SurfaceLiftCrossings

@[expose] public section
open Surface.Covering Surface.Disk Surface.Separation Surface.Curves
/-! # A returning arc cuts off a compact disk on a proper planar line

The arc and an interval of the line cut off the bounded cap, not the
unbounded region on the other side of the crosscut. This is a disk
candidate for the innermost-lift proof of the bigon criterion; it
need not yet be empty of other lifted curves.
-/
open Set Function Topology Metric Surface Thurston Thurston.Sphere
open scoped OnePoint unitInterval
noncomputable section
namespace Surface.Bigon
open Pants

/-- A Jordan domain on the sphere is an embedded closed disk after
taking its closure, with the given domain as its interior. -/
theorem sphere_domain_disk {U : Set Y} (op : IsOpen U) (conn : IsConnected U)
    (circle : Nonempty (frontier U ≃ₜ Circle)) :
    ∃ e : UnitDisk ≃ₜ closure U, ∀ z : UnitDisk, (e z).val ∈ U ↔ ‖z.val‖ < 1 := by
  obtain ⟨p,hp⟩ := conn.nonempty
  have away : U ⊆ (frontier U)ᶜ :=
    fun _ h b => b.2 (op.interior_eq.symm ▸ h)
  have sideEq : side (frontier U) p = U := by
    refine Subset.antisymm ?_ (conn.isPreconnected.subset_connectedComponentIn hp away)
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset op
      ⟨p,mem_connectedComponentIn (away hp),hp⟩ ?_
    rintro z ⟨cl,zs⟩
    by_contra outside
    exact side_sub _ _ zs ⟨cl,fun h => outside (interior_subset h)⟩
  obtain ⟨j,cj,_,ij,ball,sph⟩ := side_disk_chart circle (away hp)
  rw [sideEq] at ball
  have disk : j '' UnitDisk = closure U := by
    refine Subset.antisymm ?_ (closure_minimal (by rw [← ball]; exact image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image cj).isClosed)
    change j '' closedBall (0:ℂ) 1 ⊆ closure U
    rw [← closure_ball (0:ℂ) one_ne_zero]
    exact ball ▸ image_closure_subset_closure_image cj
  let F : UnitDisk → Y := j ∘ Subtype.val
  have cf : Continuous F := cj.comp continuous_subtypeVal
  have fi : Injective F := ij.comp Subtype.val_injective
  have rg : range F = closure U := by rw [range_comp,Subtype.range_coe,disk]
  let e := (cf.isClosedEmbedding fi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr rg)
  refine ⟨e,fun z => ?_⟩
  change j z.val ∈ U ↔ ‖z.val‖ < 1
  rw [← ball,ij.mem_set_image,mem_ball,dist_zero_right]

private theorem finite_line_mem {u : ℝ → ℂ} {z : ℂ} :
    (z:OnePoint ℂ) ∈ range (OnePoint.map u) ↔ z ∈ range u := by
  constructor
  · rintro ⟨t,e⟩
    induction t using OnePoint.rec
    · exact (OnePoint.coe_ne_infty _ e.symm).elim
    · exact ⟨_,OnePoint.coe_injective e⟩
  · rintro ⟨t,rfl⟩; exact ⟨(t:OnePoint ℝ),rfl⟩

/-- A returning simple arc on a proper planar line bounds a compact
disk candidate. Its frontier is contained in the union of the arc
and the line; its entire interior misses both. Other lifted lines
may still enter this disk. -/
theorem proper_line_return_disk {u : ℝ → ℂ} (hu : IsClosedEmbedding u)
    (a : I → ℂ) (ca : Continuous a) (ia : Injective a)
    (l : a 0 ∈ range u) (r : a 1 ∈ range u)
    (inside : ∀ t : I, t ≠ 0 → t ≠ 1 → a t ∉ range u) :
    ∃ (B : Set ℂ), Nonempty (UnitDisk ≃ₜ B) ∧
      range a ⊆ frontier B ∧ frontier B ⊆ range a ∪ range u ∧
      Disjoint (interior B) (range a ∪ range u) := by
  let D := range (OnePoint.map u)
  let A : I → Y := OnePoint.some ∘ a
  have cA : Continuous A := OnePoint.continuous_coe.comp ca
  have iA : Injective A := OnePoint.coe_injective.comp ia
  have hD := proper_line_jordan hu
  let s : I := ⟨1/2,by norm_num,by norm_num⟩
  let p := A s
  have hs0 : s ≠ 0 := by intro h; have := congrArg Subtype.val h; norm_num [s] at this
  have hs1 : s ≠ 1 := by intro h; have := congrArg Subtype.val h; norm_num [s] at this
  have pd : p ∈ Dᶜ := fun h => inside s hs0 hs1 (finite_line_mem.mp h)
  have away (t : I) (t0 : 0 < t.val) (t1 : t.val < 1) :
      A t ∈ Dᶜ := fun h => inside t (fun e => by rw [e] at t0; exact (lt_irrefl _ t0))
        (fun e => by rw [e] at t1; exact (lt_irrefl _ t1)) (finite_line_mem.mp h)
  have sub : A '' Ioo (0:I) 1 ⊆ Dᶜ := by
    rintro _ ⟨t,ht,rfl⟩; exact away t ht.1 ht.2
  have sp : p ∈ A '' Ioo (0:I) 1 := ⟨s,⟨by change (0:ℝ) < 1/2; norm_num,by change (1/2:ℝ) < 1; norm_num⟩,rfl⟩
  have all' := (isPreconnected_Ioo.image A cA.continuousOn).subset_connectedComponentIn sp sub
  obtain ⟨U,V,c⟩ := sphere_crosscut hD pd cA iA (finite_line_mem.mpr l)
    (finite_line_mem.mpr r) (fun t h k => all' (mem_image_of_mem _ ⟨h,k⟩))
  have noA : (∞:Y) ∉ range A := by rintro ⟨t,h⟩; exact OnePoint.coe_ne_infty _ h
  have pick : ∃ U V, SphereCut D p (range A) U V ∧ (∞:Y) ∉ frontier U := by
    by_cases h : (∞:Y) ∈ frontier U
    · refine ⟨V,U,⟨c.open_right,c.open_left,c.connected_right,c.connected_left,
        c.disjoint.symm,(union_comm _ _).trans c.cover,c.circle_right,c.circle_left,
        (inter_comm _ _).trans c.seam,(union_comm _ _).trans c.edges⟩,?_⟩
      intro h'; exact noA (c.seam.subset ⟨h,h'⟩)
    · exact ⟨U,V,c,h⟩
  obtain ⟨U,V,c,inf⟩ := pick
  have subU : U ⊆ side D p \ range A := subset_union_left.trans c.cover.subset
  have infD : (∞:Y) ∈ D := ⟨∞,rfl⟩
  have noInf : (∞:Y) ∉ closure U := by
    rw [closure_eq_self_union_frontier]
    rintro (h|h)
    · exact side_sub _ _ (subU h).1 infD
    · exact inf h
  have subImg : closure U ⊆ range (OnePoint.some : ℂ → Y) := by
    intro z hz
    exact OnePoint.ne_infty_iff_exists.mp (fun e => noInf (e ▸ hz))
  let B : Set ℂ := OnePoint.some ⁻¹' closure U
  have img : OnePoint.some '' B = closure U := image_preimage_eq_of_subset subImg
  let k : B ≃ₜ closure U :=
    (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage B).trans (Homeomorph.setCongr img)
  obtain ⟨E,eu⟩ := sphere_domain_disk c.open_left c.connected_left c.circle_left
  let e := E.trans k.symm
  let : ChartedSpace Plane ℂ := Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding.singletonChartedSpace
  let R := DiskRegion.of_homeomorph e
  have interiorEq : interior B = OnePoint.some ⁻¹' U := by
    ext z
    constructor
    · intro zi
      let w := e.symm ⟨z,interior_subset zi⟩
      have we : (e w).val = z := by simp [w]
      have eE : (E w).val = ((e w).val : Y) := by
        change (E w).val = (k (e w)).val
        rw [show k (e w) = E w from k.apply_symm_apply _]
      change (z:Y) ∈ U
      rw [← we,← eE]
      exact (eu w).mpr ((R.interior_eq w).mp (by change (e w).val ∈ interior B; rwa [we]))
    · intro zu
      have zb : z ∈ B := subset_closure zu
      let w := e.symm ⟨z,zb⟩
      have we : (e w).val = z := by simp [w]
      have eE : (E w).val = ((e w).val : Y) := by
        change (E w).val = (k (e w)).val
        rw [show k (e w) = E w from k.apply_symm_apply _]
      have nn : ‖w.val‖ < 1 := (eu w).mp (by rw [eE,we]; exact zu)
      have hh := (R.interior_eq w).mpr nn
      change (e w).val ∈ interior B at hh
      rwa [we] at hh
  have bc : IsClosed B := isClosed_closure.preimage OnePoint.continuous_coe
  have bd : frontier B = OnePoint.some ⁻¹' frontier U := by
    simp only [frontier,bc.closure_eq,interiorEq,c.open_left.interior_eq]
    rfl
  refine ⟨B,⟨e⟩,?_,?_,?_⟩
  · rw [bd]
    rintro _ ⟨t,rfl⟩
    exact (c.seam.symm.subset (mem_range_self t)).1
  · rw [bd]
    intro z hz
    rcases c.edges.subset (Or.inl hz) with h|⟨t,ht⟩
    · exact Or.inr (finite_line_mem.mp h)
    · exact Or.inl ⟨t,OnePoint.coe_injective ht⟩
  · rw [interiorEq]
    apply disjoint_left.mpr
    intro z hz h
    have m := subU hz
    rcases h with ⟨t,rfl⟩|h
    · exact m.2 (mem_range_self t)
    · exact side_sub _ _ m.1 (finite_line_mem.mpr h)

/-- The complete topological return-to-cap step on a planar cover.
A repeated meeting of one lifted line, together with at least two
distinct projected crossings, produces a compact disk bounded by a
short returning arc and part of a lifted reference line. The sign
changes and signed coordinates are derived, not assumed. -/
theorem planar_lift_return_cap {S ι : Type} [TopologicalSpace S] [T2Space S]
    {π : ℂ → S} (loc : IsLocalHomeomorph π) {f : ℝ → S} (hf : Simple f)
    {D : Set S} (hd : Nonempty (D ≃ₜ Circle)) (cross : CrossesLocally (range f) D)
    {u : ℝ → ℂ} (cu : Continuous u) (proj : ∀ t, π (u t) = f t)
    (v : ι → ℝ → ℂ) (emb : ∀ i, IsClosedEmbedding (v i))
    (apart : ∀ i j, range (v i) = range (v j) ∨ Disjoint (range (v i)) (range (v j)))
    (fiber : π ⁻¹' D = ⋃ i, range (v i))
    (two : (range f ∩ D).Nontrivial)
    (repeatHit : ∃ i a b, a ≠ b ∧ u a ∈ range (v i) ∧ u b ∈ range (v i)) :
    ∃ (i : ι) (a : I → ℂ) (B : Set ℂ),
      Continuous a ∧ Injective (π ∘ a) ∧ range a ⊆ range u ∧
      a 0 ∈ range (v i) ∧ a 1 ∈ range (v i) ∧
      (∀ t : I, t ≠ 0 → t ≠ 1 → π (a t) ∉ D) ∧
      Nonempty (UnitDisk ≃ₜ B) ∧ range a ⊆ frontier B ∧
      frontier B ⊆ range a ∪ range (v i) ∧
      Disjoint (interior B) (range a ∪ range (v i)) := by
  classical
  choose F cf fo zero cn cp using fun i => proper_line_signed_coordinate (emb i)
  have signs (i : ι) (t : ℝ) (hit : u t ∈ range (v i)) :
      (∃ᶠ s in 𝓝 t, F i (u s) < 0) ∧ (∃ᶠ s in 𝓝 t, 0 < F i (u s)) := by
    apply surface_lift_crossing_sign loc hf cross cu proj (cf i) (fo i) _ ((zero i _).mp hit)
    intro z hz
    exact (show z ∈ π ⁻¹' D by rw [fiber]; exact mem_iUnion.mpr ⟨i,(zero i _).mpr hz⟩)
  have co (i : ι) : IsPreconnected (range (v i)) := isPreconnected_range (emb i).continuous
  obtain ⟨i,s,t,st,hs,ht,gap,len,_⟩ := surface_return_gap_of_lines hf hd cross cu proj
    (fun i => range (v i)) F cf zero apart co fiber signs two repeatHit
  let k (z : I) := s + z.val * (t-s)
  have ck : Continuous k := continuous_const.add (continuous_subtypeVal.mul continuous_const)
  have k0 : k 0 = s := by simp [k]
  have k1 : k 1 = t := by simp [k]
  have mono : StrictMono k := fun a b h =>
    add_lt_add_right (mul_lt_mul_of_pos_right (show (a:ℝ) < (b:ℝ) from h) (sub_pos.mpr st)) s
  have bounds (z : I) : k z ∈ Icc s t := by
    rw [← k0,← k1]
    exact ⟨mono.monotone (unitInterval.nonneg _),mono.monotone (unitInterval.le_one _)⟩
  let a := u ∘ k
  have ca : Continuous a := cu.comp ck
  have inj : Injective (π ∘ a) := by
    intro z w e
    have eq : f (k z) = f (k w) := (proj _).symm.trans (e.trans (proj _))
    obtain ⟨n,hn⟩ := hf.inj (k z) (k w) eq
    have lo : (-1:ℤ) < n := by
      have : (-1:ℝ) < n := by linarith [(bounds z).1,(bounds w).2]
      exact_mod_cast this
    have hi : n < 1 := by
      have : (n:ℝ) < 1 := by linarith [(bounds z).2,(bounds w).1]
      exact_mod_cast this
    have n0 : n = 0 := by omega
    exact mono.injective (by simpa [n0] using hn)
  have l : a 0 ∈ range (v i) := by change u (k 0) ∈ _; rwa [k0]
  have r : a 1 ∈ range (v i) := by change u (k 1) ∈ _; rwa [k1]
  have av (z : I) (hz : z ≠ 0) (hw : z ≠ 1) : π (a z) ∉ D := by
    change π (u (k z)) ∉ D
    rw [proj]
    apply gap
    rw [← k0,← k1]
    exact ⟨mono (lt_of_le_of_ne (unitInterval.nonneg z) hz.symm),
      mono (lt_of_le_of_ne (unitInterval.le_one z) hw)⟩
  have inside (z : I) (hz : z ≠ 0) (hw : z ≠ 1) : a z ∉ range (v i) := by
    intro bad
    apply av z hz hw
    change a z ∈ π ⁻¹' D
    rw [fiber]
    exact mem_iUnion.mpr ⟨i,bad⟩
  obtain ⟨B,hB,b₁,b₂,b₃⟩ := proper_line_return_disk (emb i) a ca
    (fun z w h => inj (congrArg π h)) l r inside
  exact ⟨i,a,B,ca,inj,range_comp_subset_range _ _,l,r,av,hB,b₁,b₂,b₃⟩


/-- Covering-map formulation: the collection of proper lines need
not be provided separately. The outstanding inputs are injectivity
of reference lifts and a repeated hit (with two projected crossings). -/
theorem planar_cover_return_cap {S : Type} [TopologicalSpace S] [T2Space S]
    {π : ℂ → S} (cov : IsCoveringMap π) {f g : ℝ → S}
    (hf : Simple f) (hg : Simple g) (cross : CrossesLocally (range f) (range g))
    {u : ℝ → ℂ} (cu : Continuous u) (proj : ∀ t, π (u t) = f t)
    (injective_lifts : ∀ w : ℝ → ℂ, Continuous w → (∀ t, π (w t) = g t) → Injective w)
    (two : (range f ∩ range g).Nontrivial)
    (repeatHit : ∃ (w : ℝ → ℂ), Continuous w ∧ (∀ t, π (w t) = g t) ∧
      ∃ s t, s ≠ t ∧ u s ∈ range w ∧ u t ∈ range w) :
    ∃ (v : ℝ → ℂ) (a : I → ℂ) (B : Set ℂ),
      IsClosedEmbedding v ∧ (∀ t, π (v t) = g t) ∧
      Continuous a ∧ Injective (π ∘ a) ∧ range a ⊆ range u ∧
      a 0 ∈ range v ∧ a 1 ∈ range v ∧
      (∀ t : I, t ≠ 0 → t ≠ 1 → π (a t) ∉ range g) ∧
      Nonempty (UnitDisk ≃ₜ B) ∧ range a ⊆ frontier B ∧
      frontier B ⊆ range a ∪ range v ∧
      Disjoint (interior B) (range a ∪ range v) := by
  obtain ⟨L,start,over,fiber,apart⟩ := hg.preimage_union_lifts cov
  have emb (i : π ⁻¹' {g 0}) : IsClosedEmbedding (L i : ℝ → ℂ) :=
    hg.lift_closed_embedding cov (L i).continuous (over i) (injective_lifts _ (L i).continuous (over i))
  obtain ⟨w,cw,pw,s,t,ne,hs,ht⟩ := repeatHit
  let i : π ⁻¹' {g 0} := ⟨w 0,pw 0⟩
  have eq : (L i : ℝ → ℂ) = w := cov.eq_of_comp_eq (L i).continuous cw
    (funext fun t => (over i t).trans (pw t).symm) 0 (start i)
  have hit : ∃ (i : π ⁻¹' {g 0}) (s t : ℝ), s ≠ t ∧ u s ∈ range (L i) ∧ u t ∈ range (L i) :=
    ⟨i,s,t,ne,eq.symm ▸ hs,eq.symm ▸ ht⟩
  obtain ⟨j,a,B,ha,hi,sub,l,r,av,hB,b₁,b₂,b₃⟩ := planar_lift_return_cap
    cov.isLocalHomeomorph hf hg.circle cross cu proj (fun k => (L k : ℝ → ℂ))
    emb apart fiber two hit
  exact ⟨L j,a,B,emb j,over j,ha,hi,sub,l,r,av,hB,b₁,b₂,b₃⟩


end Surface.Bigon
end
