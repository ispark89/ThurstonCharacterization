/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.ConvexCells
public import Foundations.TeichmullerSpaces.Gardiner.PlaneCoverEquicontinuity

@[expose] public section
open Set Function Metric Topology Filter Surface Thurston
noncomputable section
namespace Surface.Disk

/-- Euclidean bisectors in complex coordinates are affine lines. -/
private theorem dist_halfspace (z a b : ℂ) :
    dist z a ≤ dist z b ↔
      2*(z.re*(b.re-a.re)+z.im*(b.im-a.im)) ≤
        b.re^2+b.im^2-a.re^2-a.im^2 := by
  rw [dist_eq_norm,dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im]
  constructor <;> intro h <;> nlinarith

def voronoi (L : Set ℂ) (a : ℂ) : Set ℂ := {z | ∀ b ∈ L, dist z a ≤ dist z b}

theorem voronoi_closed (L : Set ℂ) (a : ℂ) : IsClosed (voronoi L a) := by
  rw [show voronoi L a = ⋂ b : L, {z | dist z a ≤ dist z b.val} by ext z; simp [voronoi]]
  exact isClosed_iInter fun _ => isClosed_le (continuous_id.dist continuous_const)
    (continuous_id.dist continuous_const)

theorem voronoi_convex (L : Set ℂ) (a : ℂ) : Convex ℝ (voronoi L a) := by
  intro x hx y hy s t hs ht hst b hb
  have l := (dist_halfspace x a b).mp (hx b hb)
  have r := (dist_halfspace y a b).mp (hy b hb)
  apply (dist_halfspace _ a b).mpr
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left l hs,mul_le_mul_of_nonneg_left r ht,
    congrArg (fun q : ℝ => q*(b.re^2+b.im^2-a.re^2-a.im^2)) hst]

/-- Distinct sites cannot tie at an interior point of a cell. -/
theorem voronoi_strict {L : Set ℂ} {a b z : ℂ} (hb : b ∈ L) (ne : a ≠ b)
    (hz : z ∈ interior (voronoi L a)) : dist z a < dist z b := by
  have le := (interior_subset hz) b hb
  by_contra! bad
  have tie := le_antisymm le bad
  let f (t : ℝ) := z + (t:ℂ)*(b-a)
  have cf : Continuous f := by fun_prop
  have ef : f 0 = z := by simp [f]
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ∈ interior (voronoi L a) := by
    apply nhdsWithin_le_nhds
    exact cf.continuousAt.eventually (isOpen_interior.eventually_mem (ef.symm ▸ hz))
  obtain ⟨t,ht,tp⟩ := (ev.and self_mem_nhdsWithin).exists
  have pos : 0 < t := tp
  have a₁ := (dist_halfspace (f t) a b).mp ((interior_subset ht) b hb)
  have a₂ := (dist_halfspace z a b).mp le
  have a₃ := (dist_halfspace z b a).mp bad
  have nz : b-a ≠ 0 := sub_ne_zero.mpr ne.symm
  have sp : 0 < (b.re-a.re)^2 + (b.im-a.im)^2 := by
    have n := norm_pos_iff.mpr nz
    have h := sq_pos_of_pos n
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at h
    nlinarith
  simp only [f,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,zero_mul,sub_zero,add_zero] at a₁
  nlinarith [mul_pos pos sp]

/-- If the sites are locally isolated, each site is interior to its own
cell. The isolation radius need not be uniform in the site. -/
theorem voronoi_center {L : Set ℂ} {a : ℂ} {ε : ℝ} (ep : 0 < ε)
    (sep : ∀ b ∈ L, b ≠ a → ε ≤ dist b a) :
    a ∈ interior (voronoi L a) := by
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (ball_mem_nhds a (half_pos ep))
  intro z hz b hb
  by_cases e : b = a
  · rw [e]
  have h := sep b hb e
  have tr := dist_triangle b z a
  rw [dist_comm b z] at tr
  linarith [mem_ball.mp hz]

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]

omit [T2Space S] [CompactSpace S] in
/-- A compact part of the inverse image of a finite set under a covering
has only finitely many sites. -/
theorem finite_lift_sites {T : ℂ → S} (cov : IsCoveringMap T)
    {C : Set S} (fin : C.Finite) {K : Set ℂ} (cp : IsCompact K) :
    (T ⁻¹' C ∩ K).Finite := by
  classical
  choose W op inside inj using cov.isLocalHomeomorph.isLocallyInjective
  have cover : K ⊆ ⋃ z, W z := fun z _ => mem_iUnion.mpr ⟨z,inside z⟩
  obtain ⟨F,hF⟩ := cp.elim_finite_subcover W op cover
  have each (z : ℂ) : (T ⁻¹' C ∩ W z).Finite :=
    fin.of_injOn (f := T) (fun _ hx => hx.1) ((inj z).mono inter_subset_right)
  apply (F.finite_toSet.biUnion (fun z _ => each z)).subset
  intro z hz
  obtain ⟨w,hw⟩ := mem_iUnion.mp (hF hz.2)
  obtain ⟨m,n⟩ := mem_iUnion.mp hw
  exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨m,hz.1,n⟩⟩

/-- Only finitely many bisectors contribute to the boundary of a small
Voronoi cell. This is the polygonal skeleton statement on the covering
plane, not just finiteness of the number of disks in the quotient. -/
theorem voronoi_finite_boundary {L : Set ℂ} {a : ℂ} {r : ℝ}
    (small : voronoi L a ⊆ ball a r)
    (fin : (L ∩ closedBall a (2*r)).Finite) :
    frontier (voronoi L a) =
      ⋃ b ∈ (L ∩ closedBall a (2*r)) \ {a},
        {z ∈ voronoi L a | dist z a = dist z b} := by
  classical
  let N := (L ∩ closedBall a (2*r)) \ {a}
  have fn : N.Finite := fin.subset sdiff_subset
  have localEq : voronoi L a =
      ball a r ∩ ⋂ b ∈ N, {z | dist z a ≤ dist z b} := by
    ext z
    constructor
    · intro hz
      refine ⟨small hz,mem_iInter.mpr fun b => mem_iInter.mpr fun hb => hz b hb.1.1⟩
    · rintro ⟨hz,ineq⟩ b hb
      by_cases eq : b = a
      · rw [eq]
      by_cases nb : b ∈ closedBall a (2*r)
      · exact mem_iInter.mp (mem_iInter.mp ineq b) ⟨⟨hb,nb⟩,eq⟩
      · have d : 2*r < dist b a := lt_of_not_ge (fun h => nb (mem_closedBall.mpr h))
        have tr := dist_triangle b z a
        rw [dist_comm b z] at tr
        linarith [mem_ball.mp hz]
  ext z
  rw [frontier,(voronoi_closed L a).closure_eq]
  constructor
  · rintro ⟨hz,notint⟩
    by_contra no
    apply notint
    have strict (b : ℂ) (hb : b ∈ N) : dist z a < dist z b := by
      apply lt_of_le_of_ne (hz b hb.1.1)
      intro tie
      exact no (mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,hz,tie⟩⟩)
    rw [localEq,interior_inter, isOpen_ball.interior_eq,fn.interior_biInter]
    refine ⟨small hz,mem_iInter.mpr fun b => mem_iInter.mpr fun hb => ?_⟩
    let U : Set ℂ := {w | dist w a < dist w b}
    have op : IsOpen U := isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
    have sub : U ⊆ {w : ℂ | dist w a ≤ dist w b} := fun w (h : dist w a < dist w b) => h.le
    have mem : z ∈ U := strict b hb
    exact interior_mono sub (op.interior_eq.symm ▸ mem)
  · intro hz
    obtain ⟨b,hb'⟩ := mem_iUnion.mp hz
    obtain ⟨hb,hz,tie⟩ := mem_iUnion.mp hb'
    exact ⟨hz,fun h => (voronoi_strict hb.1.1 (Ne.symm hb.2) h).ne tie⟩

omit [T2Space S] [CompactSpace S] in
/-- A covering invariant under its fiber translations has a uniform
separation of distinct lifts of the same base point. -/
theorem plane_fiber_separation {T : ℂ → S} (cov : IsCoveringMap T)
    (deck : ∀ u v : ℂ, T u = T v → ∀ z, T (z+(v-u)) = T z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u v : ℂ, T u = T v → dist u v < ε → u = v := by
  obtain ⟨W,op,zero,inj⟩ := cov.isLocalHomeomorph.isLocallyInjective (0:ℂ)
  obtain ⟨ε,ep,sub⟩ := Metric.isOpen_iff.mp op 0 zero
  refine ⟨ε,ep,fun u v eq small => ?_⟩
  have d : v-u ∈ ball (0:ℂ) ε := by
    rw [mem_ball_zero_iff,← dist_eq_norm,dist_comm]
    exact small
  have key := inj (sub d) zero (by simpa using deck u v eq 0)
  exact (sub_eq_zero.mp key).symm

omit [T2Space S] in
/-- The finite set of base sites may be chosen to include every mark
and to have lifts within any prescribed radius of each point of the
plane. Deck translations transfer the compactness cover to all lifts. -/
theorem plane_dense_sites {T : ℂ → S} (cov : IsCoveringMap T) (onto : Surjective T)
    (deck : ∀ u v : ℂ, T u = T v → ∀ z, T (z+(v-u)) = T z)
    {P : Set S} (fin : P.Finite) {r : ℝ} (rp : 0 < r) :
    ∃ C : Set S, C.Finite ∧ P ⊆ C ∧ ∀ z : ℂ, ∃ w : ℂ, T w ∈ C ∧ dist z w < r := by
  let U (z : ℂ) := T '' ball z r
  have op (z : ℂ) : IsOpen (U z) := cov.isOpenMap _ isOpen_ball
  have cover : (univ : Set S) ⊆ ⋃ z, U z := by
    intro x _
    obtain ⟨z,rfl⟩ := onto x
    exact mem_iUnion.mpr ⟨z,z,mem_ball_self rp,rfl⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U op cover
  let C := T '' (↑F : Set ℂ) ∪ P
  refine ⟨C,(F.finite_toSet.image T).union fin,subset_union_right,?_⟩
  intro z
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hF (mem_univ (T z)))
  obtain ⟨xf,w,hw,ew⟩ := mem_iUnion.mp hx
  refine ⟨x+(z-w),Or.inl ⟨x,xf,(deck w z ew x).symm⟩,?_⟩
  rw [dist_eq_norm,show z-(x+(z-w)) = w-x by ring,← dist_eq_norm]
  exact mem_ball.mp hw

/-- Marked compact plane quotients have a finite closed disk
decomposition: lift a dense finite set of marked sites, use
Voronoi cells, and project one cell for each base site. -/
theorem plane_marked_cell_decomposition {T : ℂ → S} (cov : IsCoveringMap T)
    (onto : Surjective T)
    (deck : ∀ u v : ℂ, T u = T v → ∀ z, T (z+(v-u)) = T z)
    {P : Set S} (fin : P.Finite) :
    ∃ (ι : Type) (_ : Finite ι) (D : ι → IsotopyCell S),
      (∀ x : S, ∃ i, x ∈ (D i).A) ∧
      (∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A) ∧
      (∀ i (y : (D i).A), y.val ∈ P → (D i).e.symm y = diskCenter) ∧
      ∀ i, ∃ (a : ℂ) (L N : Set ℂ), N.Finite ∧ N ⊆ L \ {a} ∧
        (D i).A = T '' voronoi L a ∧
        frontier (D i).A = ⋃ b ∈ N, T '' {z ∈ voronoi L a | dist z a = dist z b} := by
  classical
  obtain ⟨ε,ep,sep⟩ := plane_fiber_separation cov deck
  let r := ε/4
  have rp : 0 < r := by dsimp [r]; positivity
  obtain ⟨C,fc,pc,dense⟩ := plane_dense_sites cov onto deck fin rp
  let L := T ⁻¹' C
  have clL : IsClosed L := fc.isClosed.preimage cov.continuous
  let := fc.fintype
  choose c hc using fun i : C => onto i.val
  have site (i : C) : c i ∈ L := by change T (c i) ∈ C; rw [hc]; exact i.property
  have cell_small {a : ℂ} {z : ℂ} (hz : z ∈ voronoi L a) : z ∈ ball a r := by
    obtain ⟨w,hw,lt⟩ := dense z
    exact mem_ball.mpr ((hz w hw).trans_lt lt)
  have cell_compact (a : ℂ) : IsCompact (voronoi L a) :=
    (isCompact_closedBall a r).of_isClosed_subset (voronoi_closed _ _)
      (fun _ h => ball_subset_closedBall (cell_small h))
  have ballinj (a : ℂ) : InjOn T (ball a r) := by
    intro z hz w hw e
    apply sep _ _ e
    have h := dist_triangle z a w
    rw [dist_comm a w] at h
    have h₁ := mem_ball.mp hz
    have h₂ := mem_ball.mp hw
    dsimp [r] at h₁ h₂
    linarith
  have inside (a : ℂ) (al : a ∈ L) : a ∈ interior (voronoi L a) := by
    have o : IsOpen ((T ⁻¹' (C \ {T a}))ᶜ) :=
      ((fc.subset sdiff_subset).isClosed.preimage cov.continuous).isOpen_compl
    have ma : a ∈ (T ⁻¹' (C \ {T a}))ᶜ := by simp
    obtain ⟨δ,dp,inc⟩ := Metric.isOpen_iff.mp o a ma
    apply voronoi_center (ε := min δ ε) (lt_min dp ep)
    intro b hb ne
    by_contra! h
    have notout := inc (mem_ball.mpr (h.trans_le (min_le_left _ _)))
    have eq : T b = T a := by
      by_contra hh
      exact notout ⟨hb,hh⟩
    exact ne (sep b a eq (h.trans_le (min_le_right _ _)))
  choose D eqD intD ctr using fun i : C =>
    convex_projected_cell cov.continuous cov.isOpenMap (cell_compact (c i))
      (voronoi_convex L (c i)) isOpen_ball (fun _ h => cell_small h) (ballinj (c i))
      (inside (c i) (site i))
  have move {a z : ℂ} (i : C) (eq : T a = T (c i)) (hz : z ∈ voronoi L a) :
      z+(c i-a) ∈ voronoi L (c i) := by
    intro w hw
    let b := w+(a-c i)
    have bl : b ∈ L := by
      change T b ∈ C
      rw [deck (c i) a eq.symm w]
      exact hw
    have h := hz b bl
    rw [dist_eq_norm,dist_eq_norm] at h ⊢
    rw [show z+(c i-a)-c i = z-a by ring, show z+(c i-a)-w = z-b by dsimp [b]; ring]
    exact h
  have nearest (z : ℂ) : ∃ a ∈ L, z ∈ voronoi L a := by
    obtain ⟨w,hw,lt⟩ := dense z
    let K := L ∩ closedBall z r
    have cp : IsCompact K := (isCompact_closedBall z r).of_isClosed_subset
      (clL.inter isClosed_closedBall) inter_subset_right
    have wk : w ∈ K := ⟨hw,mem_closedBall.mpr (by rw [dist_comm]; exact lt.le)⟩
    have ne : K.Nonempty := ⟨w,wk⟩
    obtain ⟨a,ha,hmin⟩ := cp.exists_isMinOn ne (continuous_const.dist continuous_id').continuousOn
    refine ⟨a,ha.1,fun b hb => ?_⟩
    by_cases bs : b ∈ closedBall z r
    · exact hmin ⟨hb,bs⟩
    · have d : r < dist b z := lt_of_not_ge (fun e => bs (mem_closedBall.mpr e))
      exact (hmin wk : dist z a ≤ dist z w).trans (by
        rw [dist_comm z b]
        exact lt.le.trans d.le)
  refine ⟨C,inferInstance,D,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨z,rfl⟩ := onto x
    obtain ⟨a,al,hz⟩ := nearest z
    let i : C := ⟨T a,al⟩
    have e : T a = T (c i) := (hc i).symm
    refine ⟨i,?_⟩
    rw [eqD]
    exact ⟨_,move i e hz,deck a (c i) e z⟩
  · intro i j ne x hx
    have helper (i j : C) (ne : i ≠ j) (hx : x ∈ (D i).A) (hy : x ∈ (D j).A) :
        x ∈ frontier (D i).A := by
      refine ⟨subset_closure hx,?_⟩
      rw [intD]
      rintro ⟨z,hz,ez⟩
      obtain ⟨w,hw,ew⟩ := (eqD j ▸ hy : x ∈ T '' voronoi L (c j))
      let a := c j + (z-w)
      have ea : T a = T (c j) := deck w z (ew.trans ez.symm) (c j)
      have al : a ∈ L := by change T a ∈ C; rw [ea,hc]; exact j.property
      have neq : c i ≠ a := by
        intro e
        apply ne
        apply Subtype.ext
        rw [← hc i,← hc j,← ea,e]
      have hz' : z ∈ voronoi L a := by
        intro b hb
        let b' := b+(w-z)
        have bl : b' ∈ L := by change T b' ∈ C; rw [deck z w (ez.trans ew.symm) b]; exact hb
        have h := hw b' bl
        rw [dist_eq_norm,dist_eq_norm] at h ⊢
        rw [show z-a = w-c j by dsimp [a]; ring, show z-b = w-b' by dsimp [b']; ring]
        exact h
      exact (voronoi_strict al neq hz).not_ge (hz' (c i) (site i))
    exact ⟨helper i j ne hx.1 hx.2,helper j i ne.symm hx.2 hx.1⟩
  · intro i y hy
    obtain ⟨z,hz,ez⟩ := (eqD i ▸ y.property : y.val ∈ T '' voronoi L (c i))
    have zl : z ∈ L := by change T z ∈ C; rw [ez]; exact pc hy
    have e : z = c i := dist_le_zero.mp (by simpa using hz z zl)
    apply (D i).e.injective
    rw [(D i).e.apply_symm_apply]
    exact Subtype.ext (by rw [ctr i,← e,ez])
  · intro i
    let N := (L ∩ closedBall (c i) (2*r)) \ {c i}
    have fl := finite_lift_sites cov fc (isCompact_closedBall (c i) (2*r))
    refine ⟨c i,L,N,fl.subset sdiff_subset,fun b hb => ⟨hb.1.1,hb.2⟩,eqD i,?_⟩
    have fEq : frontier (D i).A = T '' frontier (voronoi L (c i)) := by
      rw [frontier,(D i).closed.closure_eq,intD,eqD,frontier,(voronoi_closed L _).closure_eq]
      ext x
      constructor
      · rintro ⟨⟨z,hz,rfl⟩,hz'⟩
        exact ⟨z,⟨hz,fun h => hz' (mem_image_of_mem T h)⟩,rfl⟩
      · rintro ⟨z,⟨hz,hn⟩,rfl⟩
        refine ⟨⟨z,hz,rfl⟩,?_⟩
        rintro ⟨w,hw,eq⟩
        have e := ballinj (c i) (cell_small (interior_subset hw)) (cell_small hz) eq
        exact hn (e ▸ hw)
    rw [fEq,voronoi_finite_boundary (fun _ h => cell_small h) fl]
    simp only [image_iUnion,N]


end Surface.Disk

namespace Teichmuller.Gardiner
open Surface.Disk Surface.FiniteType Quasiconformal.Rings
open scoped Manifold ContDiff
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
  UniformizedSurface.topology UniformizedSurface.hausdorff
  UniformizedSurface.charted UniformizedSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}

/-- The marked disk decomposition for any genus-one compactification,
using the existing parabolic uniformization of the unmarked surface. -/
theorem marked_cell_decomposition_of_genus_one (M : MarkedRiemannSurface S P)
    (fin : P.Finite) (genus : HasTopologicalGenus S 1) :
    ∃ (ι : Type) (_ : Finite ι) (D : ι → IsotopyCell S),
      (∀ x : S, ∃ i, x ∈ (D i).A) ∧
      (∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A) ∧
      ∀ i (y : (D i).A), y.val ∈ P → (D i).e.symm y = diskCenter := by
  have par : Parabolic S ∅ := Or.inr ⟨1,genus,Or.inr ⟨rfl,rfl⟩⟩
  obtain ⟨A,hol,p,cov,onto,dp⟩ := External.parabolic_uniformization finite_empty par (M.remark ∅)
  let e : A.X ≃ₜ S := A.mark.trans ((Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ S))
  obtain ⟨ι,fi,D,cv,overlap,marks,_⟩ :=
    plane_marked_cell_decomposition (T := e ∘ p) (cov.homeomorph_comp e)
      (e.surjective.comp onto) (fun u v eq z =>
        congrArg e (plane_cover_translation cov dp (e.injective eq) z)) fin
  exact ⟨ι,fi,D,cv,overlap,marks⟩

end Teichmuller.Gardiner
end
