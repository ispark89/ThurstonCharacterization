/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.PlaneCells

@[expose] public section
open Set Function Metric Topology Filter
noncomputable section
namespace Surface.Disk

variable {E : Type} [MetricSpace E]

/-- The closed metric Voronoi cell of a site. -/
def metricVoronoi (L : Set E) (a : E) : Set E := {z | ∀ b ∈ L, dist z a ≤ dist z b}

theorem metricVoronoi_closed (L : Set E) (a : E) : IsClosed (metricVoronoi L a) := by
  rw [show metricVoronoi L a = ⋂ b : L, {z | dist z a ≤ dist z b.val} by ext z; simp [metricVoronoi]]
  exact isClosed_iInter fun _ => isClosed_le (continuous_id.dist continuous_const)
    (continuous_id.dist continuous_const)

theorem metricVoronoi_center {L : Set E} {a : E} {ε : ℝ} (ep : 0 < ε)
    (sep : ∀ b ∈ L, b ≠ a → ε ≤ dist b a) :
    a ∈ interior (metricVoronoi L a) := by
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (ball_mem_nhds a (half_pos ep))
  intro z hz b hb
  by_cases e : b = a
  · rw [e]
  have h := sep b hb e
  have tr := dist_triangle b z a
  rw [dist_comm b z] at tr
  linarith [mem_ball.mp hz]

/-- A compact part of the lifts of finitely many sites is finite, for an
arbitrary metric covering space. -/
theorem finite_metric_lift_sites {S : Type} [TopologicalSpace S] {T : E → S}
    (cov : IsCoveringMap T) {C : Set S} (fin : C.Finite) {K : Set E} (cp : IsCompact K) :
    (T ⁻¹' C ∩ K).Finite := by
  classical
  choose W op inside inj using cov.isLocalHomeomorph.isLocallyInjective
  have cover : K ⊆ ⋃ z, W z := fun z _ => mem_iUnion.mpr ⟨z,inside z⟩
  obtain ⟨F,hF⟩ := cp.elim_finite_subcover W op cover
  have each (z : E) : (T ⁻¹' C ∩ W z).Finite :=
    fin.of_injOn (f := T) (fun _ hx => hx.1) ((inj z).mono inter_subset_right)
  apply (F.finite_toSet.biUnion (fun z _ => each z)).subset
  intro z hz
  obtain ⟨w,hw⟩ := mem_iUnion.mp (hF hz.2)
  obtain ⟨m,n⟩ := mem_iUnion.mp hw
  exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨m,hz.1,n⟩⟩

/-- Finite bisector formula, separating the metric compactness argument
from the geometric assertion that a tie cannot be interior. -/
theorem metricVoronoi_finite_boundary {L : Set E} {a : E} {r : ℝ}
    (small : metricVoronoi L a ⊆ ball a r)
    (fin : (L ∩ closedBall a (2*r)).Finite)
    (strict : ∀ b ∈ L, a ≠ b → ∀ z ∈ interior (metricVoronoi L a), dist z a < dist z b) :
    frontier (metricVoronoi L a) =
      ⋃ b ∈ (L ∩ closedBall a (2*r)) \ {a},
        {z ∈ metricVoronoi L a | dist z a = dist z b} := by
  classical
  let N := (L ∩ closedBall a (2*r)) \ {a}
  have fn : N.Finite := fin.subset sdiff_subset
  have localEq : metricVoronoi L a =
      ball a r ∩ ⋂ b ∈ N, {z | dist z a ≤ dist z b} := by
    ext z
    constructor
    · intro hz
      exact ⟨small hz,mem_iInter.mpr fun b => mem_iInter.mpr fun hb => hz b hb.1.1⟩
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
  rw [frontier,(metricVoronoi_closed L a).closure_eq]
  constructor
  · rintro ⟨hz,notint⟩
    by_contra no
    apply notint
    have lt (b : E) (hb : b ∈ N) : dist z a < dist z b := by
      apply lt_of_le_of_ne (hz b hb.1.1)
      intro tie
      exact no (mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,hz,tie⟩⟩)
    rw [localEq,interior_inter,isOpen_ball.interior_eq,fn.interior_biInter]
    refine ⟨small hz,mem_iInter.mpr fun b => mem_iInter.mpr fun hb => ?_⟩
    let U : Set E := {w | dist w a < dist w b}
    have op : IsOpen U := isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
    have sub : U ⊆ {w : E | dist w a ≤ dist w b} := fun w (h : dist w a < dist w b) => h.le
    have mem : z ∈ U := lt b hb
    exact interior_mono sub (op.interior_eq.symm ▸ mem)
  · intro hz
    obtain ⟨b,hb'⟩ := mem_iUnion.mp hz
    obtain ⟨hb,hz,tie⟩ := mem_iUnion.mp hb'
    exact ⟨hz,fun h => (strict b hb.1.1 (Ne.symm hb.2) z h).ne tie⟩

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]

/-- The covering is homogeneous under isometric deck homeomorphisms.
Only transitivity on fibers is required. -/
def IsometricDeckTransitive (T : E → S) : Prop :=
  ∀ u v, T u = T v → ∃ k : E ≃ₜ E, Isometry k ∧ k u = v ∧ ∀ z, T (k z) = T z

omit [T2Space S] in
theorem metric_fiber_separation {T : E → S} (cov : IsCoveringMap T)
    (onto : Surjective T) (deck : IsometricDeckTransitive T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u v : E, T u = T v → dist u v < ε → u = v := by
  let B (K : Set S) := ∃ ε : ℝ, 0 < ε ∧ ∀ u v : E, T u ∈ K →
    T u = T v → dist u v < ε → u = v
  have key : B univ := by
    refine isCompact_univ.induction_on (p := B) ⟨1,one_pos,fun _ _ h => h.elim⟩ ?_ ?_ ?_
    · rintro U V sub ⟨ε,ep,bd⟩
      exact ⟨ε,ep,fun u v h => bd u v (sub h)⟩
    · rintro U V ⟨a,ap,ha⟩ ⟨b,bp,hb⟩
      exact ⟨min a b,lt_min ap bp,fun u v hv eq lt => hv.elim
        (fun hu => ha u v hu eq (lt.trans_le (min_le_left _ _)))
        (fun hu => hb u v hu eq (lt.trans_le (min_le_right _ _)))⟩
    · intro p hp
      obtain ⟨z,rfl⟩ := onto p
      obtain ⟨W,op,mem,inj⟩ := cov.isLocalHomeomorph.isLocallyInjective z
      obtain ⟨δ,dp,sub⟩ := Metric.isOpen_iff.mp op z mem
      let r := δ/2
      have rp : 0 < r := half_pos dp
      refine ⟨T '' ball z r,nhdsWithin_le_nhds ((cov.isOpenMap _ isOpen_ball).mem_nhds
        (mem_image_of_mem _ (mem_ball_self rp))),r,rp,?_⟩
      rintro u v ⟨w,hw,eq⟩ same lt
      obtain ⟨k,iso,ku,fix⟩ := deck u w eq.symm
      apply k.injective
      apply inj
      · rw [ku]
        exact sub (mem_ball.mpr ((mem_ball.mp hw).trans (half_lt_self dp)))
      · apply sub
        apply mem_ball.mpr
        have d := dist_triangle (k v) w z
        rw [← ku,iso.dist_eq,dist_comm v u,ku] at d
        have h := mem_ball.mp hw
        dsimp [r] at h lt
        linarith
      · rw [fix,fix,same]
  obtain ⟨ε,ep,bd⟩ := key
  exact ⟨ε,ep,fun u v => bd u v (mem_univ _)⟩

omit [T2Space S] in
theorem metric_dense_sites {T : E → S} (cov : IsCoveringMap T) (onto : Surjective T)
    (deck : IsometricDeckTransitive T)
    {P : Set S} (fin : P.Finite) {r : ℝ} (rp : 0 < r) :
    ∃ C : Set S, C.Finite ∧ P ⊆ C ∧ ∀ z : E, ∃ w : E, T w ∈ C ∧ dist z w < r := by
  let U (z : E) := T '' ball z r
  have op (z : E) : IsOpen (U z) := cov.isOpenMap _ isOpen_ball
  have cover : (univ : Set S) ⊆ ⋃ z, U z := by
    intro x _
    obtain ⟨z,rfl⟩ := onto x
    exact mem_iUnion.mpr ⟨z,z,mem_ball_self rp,rfl⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U op cover
  let C := T '' (↑F : Set E) ∪ P
  refine ⟨C,(F.finite_toSet.image T).union fin,subset_union_right,?_⟩
  intro z
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hF (mem_univ (T z)))
  obtain ⟨xf,w,hw,ew⟩ := mem_iUnion.mp hx
  obtain ⟨k,ki,kw,kfix⟩ := deck w z ew
  refine ⟨k x,Or.inl ⟨x,xf,(kfix x).symm⟩,?_⟩
  rw [← kw,ki.dist_eq]
  exact mem_ball.mp hw

omit [TopologicalSpace S] [T2Space S] [CompactSpace S] in
/-- The deck isometries carry the nearest-site decomposition to itself. -/
theorem metricVoronoi_deck {T : E → S} {C : Set S} {k : E ≃ₜ E}
    (ki : Isometry k) (fix : ∀ z, T (k z) = T z)
    {a z : E} (hz : z ∈ metricVoronoi (T ⁻¹' C) a) :
    k z ∈ metricVoronoi (T ⁻¹' C) (k a) := by
  intro b hb
  obtain ⟨w,rfl⟩ := k.surjective b
  rw [ki.dist_eq,ki.dist_eq]
  apply hz
  change T (k w) ∈ C at hb
  rw [fix] at hb
  exact hb

/-- A finite-cell construction valid for proper metric covers, provided
their compact Voronoi cells admit the asserted exact disk charts and
their distinct-site bisectors have empty relative interior in a cell.
These two geometric inputs will be proved in the Klein disk model. -/
theorem metric_marked_cell_decomposition [ProperSpace E] {T : E → S}
    (cov : IsCoveringMap T) (onto : Surjective T) (deck : IsometricDeckTransitive T)
    (geometry : ∀ (L : Set E) (a : E), ∀ {r : ℝ},
      IsCompact (metricVoronoi L a) → a ∈ interior (metricVoronoi L a) →
      metricVoronoi L a ⊆ ball a r → InjOn T (ball a r) →
      ∃ D : IsotopyCell S, D.A = T '' metricVoronoi L a ∧
        interior D.A = T '' interior (metricVoronoi L a) ∧
        (D.e diskCenter).val = T a)
    (strict : ∀ (L : Set E) (a b z : E), b ∈ L → a ≠ b →
      z ∈ interior (metricVoronoi L a) → dist z a < dist z b)
    {P : Set S} (fin : P.Finite) :
    ∃ (ι : Type) (_ : Finite ι) (D : ι → IsotopyCell S),
      (∀ x : S, ∃ i, x ∈ (D i).A) ∧
      (∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A) ∧
      (∀ i (y : (D i).A), y.val ∈ P → (D i).e.symm y = diskCenter) ∧
      ∃ C : Set S, ∀ i, ∃ (a : E) (N : Set E), a ∈ T ⁻¹' C ∧ N.Finite ∧ N ⊆ (T ⁻¹' C) \ {a} ∧
        (D i).A = T '' metricVoronoi (T ⁻¹' C) a ∧
        IsCompact (metricVoronoi (T ⁻¹' C) a) ∧ InjOn T (metricVoronoi (T ⁻¹' C) a) ∧
        frontier (D i).A = ⋃ b ∈ N, T '' {z ∈ metricVoronoi (T ⁻¹' C) a | dist z a = dist z b} := by
  classical
  obtain ⟨ε,ep,sep⟩ := metric_fiber_separation cov onto deck
  let r := ε/4
  have rp : 0 < r := by dsimp [r]; positivity
  obtain ⟨C,fc,pc,dense⟩ := metric_dense_sites cov onto deck fin rp
  let L := T ⁻¹' C
  have clL : IsClosed L := fc.isClosed.preimage cov.continuous
  let := fc.fintype
  choose c hc using fun i : C => onto i.val
  have site (i : C) : c i ∈ L := by change T (c i) ∈ C; rw [hc]; exact i.property
  have cell_small {a z : E} (hz : z ∈ metricVoronoi L a) : z ∈ ball a r := by
    obtain ⟨w,hw,lt⟩ := dense z
    exact mem_ball.mpr ((hz w hw).trans_lt lt)
  have cell_compact (a : E) : IsCompact (metricVoronoi L a) :=
    (isCompact_closedBall a r).of_isClosed_subset (metricVoronoi_closed _ _)
      (fun _ h => ball_subset_closedBall (cell_small h))
  have ballinj (a : E) : InjOn T (ball a r) := by
    intro z hz w hw e
    apply sep _ _ e
    have h := dist_triangle z a w
    rw [dist_comm a w] at h
    have h₁ := mem_ball.mp hz
    have h₂ := mem_ball.mp hw
    dsimp [r] at h₁ h₂
    linarith
  have inside (a : E) (al : a ∈ L) : a ∈ interior (metricVoronoi L a) := by
    have o : IsOpen ((T ⁻¹' (C \ {T a}))ᶜ) :=
      ((fc.subset sdiff_subset).isClosed.preimage cov.continuous).isOpen_compl
    have ma : a ∈ (T ⁻¹' (C \ {T a}))ᶜ := by simp
    obtain ⟨δ,dp,inc⟩ := Metric.isOpen_iff.mp o a ma
    apply metricVoronoi_center (ε := min δ ε) (lt_min dp ep)
    intro b hb ne
    by_contra! h
    have notout := inc (mem_ball.mpr (h.trans_le (min_le_left _ _)))
    have eq : T b = T a := by
      by_contra hh
      exact notout ⟨hb,hh⟩
    exact ne (sep b a eq (h.trans_le (min_le_right _ _)))
  choose D eqD intD ctr using fun i : C =>
    geometry L (c i) (cell_compact (c i)) (inside (c i) (site i)) (fun _ h => cell_small h) (ballinj (c i))
  have nearest (z : E) : ∃ a ∈ L, z ∈ metricVoronoi L a := by
    obtain ⟨w,hw,lt⟩ := dense z
    let K := L ∩ closedBall z r
    have cp : IsCompact K := (isCompact_closedBall z r).of_isClosed_subset
      (clL.inter isClosed_closedBall) inter_subset_right
    have wk : w ∈ K := ⟨hw,mem_closedBall.mpr (by rw [dist_comm]; exact lt.le)⟩
    obtain ⟨a,ha,hmin⟩ := cp.exists_isMinOn ⟨w,wk⟩ (continuous_const.dist continuous_id').continuousOn
    refine ⟨a,ha.1,fun b hb => ?_⟩
    by_cases bs : b ∈ closedBall z r
    · exact hmin ⟨hb,bs⟩
    · have d : r < dist b z := lt_of_not_ge (fun e => bs (mem_closedBall.mpr e))
      exact (hmin wk : dist z a ≤ dist z w).trans (by rw [dist_comm z b]; exact lt.le.trans d.le)
  refine ⟨C,inferInstance,D,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨z,rfl⟩ := onto x
    obtain ⟨a,al,hz⟩ := nearest z
    let i : C := ⟨T a,al⟩
    obtain ⟨k,ki,ka,kfix⟩ := deck a (c i) (hc i).symm
    have h := metricVoronoi_deck ki kfix hz
    rw [ka] at h
    refine ⟨i,?_⟩
    rw [eqD]
    exact ⟨_,h,kfix z⟩
  · intro i j ne x hx
    have helper (i j : C) (ne : i ≠ j) (hx : x ∈ (D i).A) (hy : x ∈ (D j).A) :
        x ∈ frontier (D i).A := by
      refine ⟨subset_closure hx,?_⟩
      rw [intD]
      rintro ⟨z,hz,ez⟩
      obtain ⟨w,hw,ew⟩ := (eqD j ▸ hy : x ∈ T '' metricVoronoi L (c j))
      obtain ⟨k,ki,kw,kfix⟩ := deck w z (ew.trans ez.symm)
      let a := k (c j)
      have ea : T a = T (c j) := kfix _
      have al : a ∈ L := by change T a ∈ C; rw [ea,hc]; exact j.property
      have neq : c i ≠ a := by
        intro e
        apply ne
        apply Subtype.ext
        rw [← hc i,← hc j,← ea,e]
      have hz' := metricVoronoi_deck ki kfix hw
      rw [kw] at hz'
      exact (strict L (c i) a z al neq hz).not_ge (hz' (c i) (site i))
    exact ⟨helper i j ne hx.1 hx.2,helper j i ne.symm hx.2 hx.1⟩
  · intro i y hy
    obtain ⟨z,hz,ez⟩ := (eqD i ▸ y.property : y.val ∈ T '' metricVoronoi L (c i))
    have zl : z ∈ L := by change T z ∈ C; rw [ez]; exact pc hy
    have e : z = c i := dist_le_zero.mp (by simpa using hz z zl)
    apply (D i).e.injective
    rw [(D i).e.apply_symm_apply]
    exact Subtype.ext (by rw [ctr i,← e,ez])
  · refine ⟨C,?_⟩
    intro i
    let N := (L ∩ closedBall (c i) (2*r)) \ {c i}
    have fl := finite_metric_lift_sites cov fc (isCompact_closedBall (c i) (2*r))
    refine ⟨c i,N,site i,fl.subset sdiff_subset,fun b hb => ⟨hb.1.1,hb.2⟩,eqD i,cell_compact _,
      (ballinj (c i)).mono (fun _ h => cell_small h),?_⟩
    have fEq : frontier (D i).A = T '' frontier (metricVoronoi L (c i)) := by
      rw [frontier,(D i).closed.closure_eq,intD,eqD,frontier,(metricVoronoi_closed L _).closure_eq]
      ext x
      constructor
      · rintro ⟨⟨z,hz,rfl⟩,hz'⟩
        exact ⟨z,⟨hz,fun h => hz' (mem_image_of_mem T h)⟩,rfl⟩
      · rintro ⟨z,⟨hz,hn⟩,rfl⟩
        refine ⟨⟨z,hz,rfl⟩,?_⟩
        rintro ⟨w,hw,eq⟩
        have e := ballinj (c i) (cell_small (interior_subset hw)) (cell_small hz) eq
        exact hn (e ▸ hw)
    rw [fEq,metricVoronoi_finite_boundary (fun _ h => cell_small h) fl
      (fun b hb ne z hz => strict L (c i) b z hb ne hz)]
    simp only [image_iUnion,N,L]

end Surface.Disk
end
