/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.MarkedCellArcs

@[expose] public section
open Set Function Metric Topology Surface
open scoped Convex UpperHalfPlane unitInterval
noncomputable section
namespace Surface.Disk

variable {E S : Type} [MetricSpace E] [TopologicalSpace S] [T2Space S] [CompactSpace S]

/-- A bisector between two sites is their common nearest-site face. -/
def metricBisector (L : Set E) (a b : E) : Set E :=
  {z ∈ metricVoronoi L a | dist z a = dist z b}

theorem metricBisector_eq_inter {L : Set E} {a b : E} (ha : a ∈ L) (hb : b ∈ L) :
    metricBisector L a b = metricVoronoi L a ∩ metricVoronoi L b := by
  ext z
  constructor
  · rintro ⟨hz,e⟩
    exact ⟨hz,fun c hc => e ▸ hz c hc⟩
  · rintro ⟨h,g⟩
    exact ⟨h,le_antisymm (h b hb) (g a ha)⟩

/-- Affine score functions characterize distance comparisons in both
the Euclidean and Klein coordinate systems. -/
structure AffineDistanceCoordinates (E : Type) [MetricSpace E] where
  coord : E → ℂ
  score : E → ℂ → ℝ
  order : ∀ z a b, dist z a ≤ dist z b ↔ score a (coord z) ≤ score b (coord z)
  mix : ∀ a x y (r s : ℝ), r+s=1 →
    score a (r • x+s • y) = r*score a x+s*score a y

/-- At a relative-interior point of a segment in one closed cell,
a tie with another site propagates to the entire segment. -/
theorem AffineDistanceCoordinates.tie_on_segment (F : AffineDistanceCoordinates E)
    {L : Set E} {a b : E} (ha : a ∈ L) (hb : b ∈ L)
    {x y : ℂ} {z : E}
    (ends : x ∈ F.coord '' metricVoronoi L a ∧ y ∈ F.coord '' metricVoronoi L a)
    (hz : F.coord z ∈ openSegment ℝ x y)
    (zb : z ∈ metricVoronoi L b) :
    ∀ w ∈ metricVoronoi L a, F.coord w ∈ segment ℝ x y → w ∈ metricVoronoi L b := by
  obtain ⟨u,hu,rfl⟩ := ends.1
  obtain ⟨v,hv,rfl⟩ := ends.2
  obtain ⟨r,s,hr,hs,hrs,eq⟩ := hz
  have U := (F.order u a b).mp (hu b hb)
  have V := (F.order v a b).mp (hv b hb)
  have Z := (F.order z b a).mp (zb a ha)
  rw [← eq,F.mix b _ _ _ _ hrs,F.mix a _ _ _ _ hrs] at Z
  have ueq : F.score a (F.coord u) = F.score b (F.coord u) := by
    by_contra n
    have h := mul_pos hr (sub_pos.mpr (lt_of_le_of_ne U n))
    have h' := mul_nonneg hs.le (sub_nonneg.mpr V)
    nlinarith
  have veq : F.score a (F.coord v) = F.score b (F.coord v) := by
    by_contra n
    have h := mul_nonneg hr.le (sub_nonneg.mpr U)
    have h' := mul_pos hs (sub_pos.mpr (lt_of_le_of_ne V n))
    nlinarith
  intro w hw hseg c hc
  obtain ⟨p,q,hp,hq,hpq,ew⟩ := hseg
  have weq : F.score a (F.coord w) = F.score b (F.coord w) := by
    rw [← ew,F.mix a _ _ _ _ hpq,F.mix b _ _ _ _ hpq,ueq,veq]
  apply (F.order w b c).mpr
  rw [← weq]
  exact (F.order w a c).mp (hw c hc)

omit [TopologicalSpace S] [T2Space S] [CompactSpace S] in
/-- Deck transformations preserve bisector faces of one common
lifted site set. -/
theorem metricBisector_deck {T : E → S} {K : Set S} {k : E ≃ₜ E}
    (ki : Isometry k) (fix : ∀ z, T (k z) = T z) {a b z : E}
    (hz : z ∈ metricBisector (T ⁻¹' K) a b) :
    k z ∈ metricBisector (T ⁻¹' K) (k a) (k b) := by
  exact ⟨metricVoronoi_deck ki fix hz.1,by simpa only [ki.dist_eq] using hz.2⟩

omit [TopologicalSpace S] [T2Space S] [CompactSpace S] in
/-- If the interior of a projected segment meets another projected
bisector, the whole first segment is contained in the second one.
Projection overlaps are resolved by an isometric deck map. -/
theorem projected_bisector_inclusion (F : AffineDistanceCoordinates E)
    {T : E → S} (deck : IsometricDeckTransitive T) {K : Set S} {a b c d : E}
    (ha : a ∈ T ⁻¹' K) (hc : c ∈ T ⁻¹' K) (hd : d ∈ T ⁻¹' K)
    {x y : ℂ} (eq : F.coord '' metricBisector (T ⁻¹' K) a b = segment ℝ x y)
    {z : E}
    (zi : F.coord z ∈ openSegment ℝ x y)
    (hit : T z ∈ T '' metricBisector (T ⁻¹' K) c d) :
    T '' metricBisector (T ⁻¹' K) a b ⊆ T '' metricBisector (T ⁻¹' K) c d := by
  obtain ⟨v,hv,ev⟩ := hit
  obtain ⟨k,ki,kz,fix⟩ := deck v z ev
  have ck : k c ∈ T ⁻¹' K := by change T (k c) ∈ K; rwa [fix]
  have dk : k d ∈ T ⁻¹' K := by change T (k d) ∈ K; rwa [fix]
  have hz := metricBisector_deck ki fix hv
  rw [kz,metricBisector_eq_inter ck dk] at hz
  have ends : x ∈ F.coord '' metricVoronoi (T ⁻¹' K) a ∧
      y ∈ F.coord '' metricVoronoi (T ⁻¹' K) a := by
    have sub : metricBisector (T ⁻¹' K) a b ⊆ metricVoronoi (T ⁻¹' K) a := fun _ h => h.1
    exact ⟨image_mono sub (eq.symm ▸ left_mem_segment ℝ x y),
      image_mono sub (eq.symm ▸ right_mem_segment ℝ x y)⟩
  rintro _ ⟨w,hw,rfl⟩
  have ws : F.coord w ∈ segment ℝ x y := eq ▸ mem_image_of_mem _ hw
  have wc := F.tie_on_segment ha ck ends zi hz.1 w hw.1 ws
  have wd := F.tie_on_segment ha dk ends zi hz.2 w hw.1 ws
  have wk : w ∈ metricBisector (T ⁻¹' K) (k c) (k d) :=
    (metricBisector_eq_inter ck dk).symm ▸ ⟨wc,wd⟩
  have invfix : ∀ u, T (k.symm u) = T u := by
    intro u
    have h := fix (k.symm u)
    rw [k.apply_symm_apply] at h
    exact h.symm
  have ik : Isometry k.symm := by
    apply Isometry.of_dist_eq
    intro u v
    rw [← ki.dist_eq (k.symm u) (k.symm v), k.apply_symm_apply,k.apply_symm_apply]
  have wi := metricBisector_deck ik invfix wk
  rw [k.symm_apply_apply,k.symm_apply_apply] at wi
  exact ⟨k.symm w,wi,invfix w⟩

omit [TopologicalSpace S] [T2Space S] [CompactSpace S] in
/-- Distinct projected bisector faces have disjoint relative interiors. -/
theorem projected_bisector_interiors_eq (F : AffineDistanceCoordinates E)
    {T : E → S} (deck : IsometricDeckTransitive T) {K : Set S} {a b c d : E}
    (ha : a ∈ T ⁻¹' K) (hb : b ∈ T ⁻¹' K) (hc : c ∈ T ⁻¹' K) (hd : d ∈ T ⁻¹' K)
    {x y u v : ℂ}
    (eq : F.coord '' metricBisector (T ⁻¹' K) a b = segment ℝ x y)
    (eq' : F.coord '' metricBisector (T ⁻¹' K) c d = segment ℝ u v)
    {z w : E} (za : z ∈ metricBisector (T ⁻¹' K) a b)
    (wa : w ∈ metricBisector (T ⁻¹' K) c d)
    (zi : F.coord z ∈ openSegment ℝ x y) (wi : F.coord w ∈ openSegment ℝ u v)
    (hit : T z = T w) :
    T '' metricBisector (T ⁻¹' K) a b = T '' metricBisector (T ⁻¹' K) c d :=
  Subset.antisymm
    (projected_bisector_inclusion F deck ha hc hd eq zi ⟨w,wa,hit.symm⟩)
    (projected_bisector_inclusion F deck hc ha hb eq' wi ⟨z,za,hit⟩)

def kleinDistanceCoordinates : AffineDistanceCoordinates ℍ :=
  ⟨klein,kleinAffine,klein_dist_le,klein_affine_mix⟩

/-- Squared Euclidean distances after removing the common squared norm. -/
def planeScore (a w : ℂ) : ℝ := a.re^2+a.im^2-2*a.re*w.re-2*a.im*w.im

theorem planeScore_order (z a b : ℂ) :
    dist z a ≤ dist z b ↔ planeScore a z ≤ planeScore b z := by
  rw [dist_eq_norm,dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,planeScore]
  constructor <;> intro h <;> nlinarith

def planeDistanceCoordinates : AffineDistanceCoordinates ℂ where
  coord := id
  score := planeScore
  order := planeScore_order
  mix := by
    intro a x y r s h
    simp only [planeScore,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    linear_combination -(a.re^2+a.im^2)*h

omit [CompactSpace S] in
/-- A point in the interior parameter of an embedded subarc cannot
be an endpoint of a containing embedded arc. -/
theorem subarc_interior_not_endpoint {x y u v : S} (p : Path x y) (q : Path u v)
    (ip : Injective p) (iq : Injective q) (sub : range p ⊆ range q)
    {t : I} (ht : 0 < t) (ht' : t < 1) :
    p t ≠ u ∧ p t ≠ v := by
  let e : I ≃ₜ range q := (q.continuous.isClosedEmbedding iq).isEmbedding.toHomeomorph
  let f : I → I := fun s => e.symm ⟨p s,sub (mem_range_self s)⟩
  have cf : Continuous f := e.symm.continuous.comp (p.continuous.subtype_mk _)
  have fi : Injective f := fun a b h => ip (congrArg Subtype.val (e.symm.injective h))
  have eq (s : I) : (e (f s)).val = p s := congrArg Subtype.val (e.apply_symm_apply _)
  have not0 : f t ≠ 0 := by
    rcases cf.strictMono_of_inj_boundedOrder' fi with h|h
    · exact (bot_le.trans_lt (h ht)).ne'
    · exact (bot_le.trans_lt (h ht')).ne'
  have not1 : f t ≠ 1 := by
    rcases cf.strictMono_of_inj_boundedOrder' fi with h|h
    · exact ((h ht').trans_le le_top).ne
    · exact ((h ht).trans_le le_top).ne
  refine ⟨?_,?_⟩
  · intro h
    apply not0
    apply e.injective
    apply Subtype.ext
    exact (eq t).trans (h.trans q.source.symm)
  · intro h
    apply not1
    apply e.injective
    apply Subtype.ext
    exact (eq t).trans (h.trans q.target.symm)

omit [CompactSpace S] in
/-- The relative interior of an arc meets no other arc except when
the two whole arcs coincide, provided mutual interior incidence
forces containment in the other arc. This also excludes endpoint
versus interior intersections. -/
theorem arc_incidence_of_interior_inclusion {x y u v : S}
    (p : Path x y) (q : Path u v) (ip : Injective p) (iq : Injective q)
    (left : ∀ t : I, 0 < t → t < 1 → p t ∈ range q → range p ⊆ range q)
    (right : ∀ t : I, 0 < t → t < 1 → q t ∈ range p → range q ⊆ range p) :
    range p = range q ∨ range p ∩ range q ⊆ {x,y} ∩ {u,v} := by
  by_cases same : range p = range q
  · exact Or.inl same
  right
  have endpoint {x y u v : S} (p : Path x y) (q : Path u v)
      (ip : Injective p) (iq : Injective q)
      (left : ∀ t : I, 0 < t → t < 1 → p t ∈ range q → range p ⊆ range q)
      (right : ∀ t : I, 0 < t → t < 1 → q t ∈ range p → range q ⊆ range p)
      (same : range p ≠ range q) {z : S} (hp : z ∈ range p) (hq : z ∈ range q) :
      z ∈ ({x,y} : Set S) := by
    obtain ⟨t,rfl⟩ := hp
    by_cases h0 : t = 0
    · exact Or.inl ((congrArg p h0).trans p.source)
    by_cases h1 : t = 1
    · exact Or.inr ((congrArg p h1).trans p.target)
    have lt0 : 0 < t := lt_of_le_of_ne bot_le (Ne.symm h0)
    have lt1 : t < 1 := lt_of_le_of_ne le_top h1
    have sub := left t lt0 lt1 hq
    have ne := subarc_interior_not_endpoint p q ip iq sub lt0 lt1
    obtain ⟨s,hs⟩ := hq
    have s0 : s ≠ 0 := fun h => ne.1 (hs.symm.trans ((congrArg q h).trans q.source))
    have s1 : s ≠ 1 := fun h => ne.2 (hs.symm.trans ((congrArg q h).trans q.target))
    exact (same (Subset.antisymm sub
      (right s (lt_of_le_of_ne bot_le s0.symm) (lt_of_le_of_ne le_top s1)
        ⟨t,hs.symm⟩))).elim
  intro z hz
  exact ⟨endpoint p q ip iq left right same hz.1 hz.2,
    endpoint q p iq ip right left (Ne.symm same) hz.2 hz.1⟩

/-- A nondegenerate projected bisector, parametrized by affine
segment coordinates in the cover. -/
structure ProjectedBisectorArc (F : AffineDistanceCoordinates E) (T : E → S)
    (K : Set S) (a b : E) where
  x : ℂ
  y : ℂ
  u : S
  v : S
  path : Path u v
  injective : Injective path
  face : range path = T '' metricBisector (T ⁻¹' K) a b
  segment_eq : F.coord '' metricBisector (T ⁻¹' K) a b = segment ℝ x y
  lift_interior : ∀ t : I, 0 < t → t < 1 →
    ∃ z ∈ metricBisector (T ⁻¹' K) a b, T z = path t ∧ F.coord z ∈ openSegment ℝ x y

omit [T2Space S] [CompactSpace S] in
/-- A genuine coordinate segment in an injectively projected cell
gives the full parametrized incidence data. -/
theorem projected_bisector_arc_of_segment (F : AffineDistanceCoordinates E) {R : Set ℂ}
    (e : E ≃ₜ R) (coord : ∀ z, (e z).val = F.coord z)
    {T : E → S} (ct : Continuous T) {K : Set S} {a b : E}
    (inj : InjOn T (metricVoronoi (T ⁻¹' K) a)) {x y : ℂ} (ne : x ≠ y)
    (eq : F.coord '' metricBisector (T ⁻¹' K) a b = segment ℝ x y) :
    Nonempty (ProjectedBisectorArc F T K a b) := by
  let B := metricBisector (T ⁻¹' K) a b
  have sub : segment ℝ x y ⊆ R := by
    rw [← eq]
    rintro _ ⟨z,hz,rfl⟩
    rw [← coord]
    exact (e z).property
  let p : C(I,R) := ⟨fun t => ⟨Path.segment x y t,sub
    (by rw [← Path.range_segment]; exact mem_range_self _)⟩,
    (Path.segment x y).continuous.subtype_mk _⟩
  let lift : C(I,E) := ⟨e.symm ∘ p,e.symm.continuous.comp p.continuous⟩
  have clift (t : I) : F.coord (lift t) = Path.segment x y t := by
    rw [← coord]
    exact congrArg Subtype.val (e.apply_symm_apply (p t))
  have icoord : Injective F.coord := fun z w h => e.injective (Subtype.ext
    ((coord z).trans (h.trans (coord w).symm)))
  have rl : range lift = B := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      have m : F.coord (lift t) ∈ F.coord '' B := by
        rw [eq,clift,← Path.range_segment]
        exact mem_range_self _
      obtain ⟨w,hw,he⟩ := m
      exact (icoord he) ▸ hw
    · intro hz
      have m : F.coord z ∈ range (Path.segment x y) := by
        rw [Path.range_segment,← eq]
        exact mem_image_of_mem _ hz
      obtain ⟨t,ht⟩ := m
      exact ⟨t,icoord ((clift t).trans ht)⟩
  let f : C(I,S) := ⟨T ∘ lift,ct.comp lift.continuous⟩
  refine ⟨⟨x,y,f 0,f 1,⟨f,rfl,rfl⟩,?_,?_,eq,?_⟩⟩
  · intro t s hs
    have m (r : I) : lift r ∈ metricVoronoi (T ⁻¹' K) a :=
      (show lift r ∈ B from rl ▸ mem_range_self r).1
    have el := inj (m t) (m s) hs
    exact Path.segment_injective_of_ne ne ((clift t).symm.trans
      ((congrArg F.coord el).trans (clift s)))
  · change range (T ∘ lift) = _
    rw [range_comp,rl]
  · intro t ht ht'
    refine ⟨lift t,show lift t ∈ B from rl ▸ mem_range_self t,rfl,?_⟩
    rw [clift]
    exact lineMap_mem_openSegment ℝ x y ⟨ht,ht'⟩

omit [CompactSpace S] in
/-- Any two nondegenerate projected bisector arcs meet only at
common endpoints, unless their images are identical. -/
theorem ProjectedBisectorArc.incidence {F : AffineDistanceCoordinates E}
    {T : E → S} (deck : IsometricDeckTransitive T) {K : Set S} {a b c d : E}
    (ha : a ∈ T ⁻¹' K) (hb : b ∈ T ⁻¹' K) (hc : c ∈ T ⁻¹' K) (hd : d ∈ T ⁻¹' K)
    (p : ProjectedBisectorArc F T K a b) (q : ProjectedBisectorArc F T K c d) :
    range p.path = range q.path ∨ range p.path ∩ range q.path ⊆ {p.u,p.v} ∩ {q.u,q.v} := by
  apply arc_incidence_of_interior_inclusion p.path q.path p.injective q.injective
  · intro t ht ht' hit
    obtain ⟨z,_,ez,zi⟩ := p.lift_interior t ht ht'
    rw [p.face,q.face]
    exact projected_bisector_inclusion F deck ha hc hd p.segment_eq zi
      (ez.symm ▸ (q.face ▸ hit))
  · intro t ht ht' hit
    obtain ⟨z,_,ez,zi⟩ := q.lift_interior t ht ht'
    rw [p.face,q.face]
    exact projected_bisector_inclusion F deck hc ha hb q.segment_eq zi
      (ez.symm ▸ (p.face ▸ hit))

omit [T2Space S] [CompactSpace S] in
/-- An isolated bisector point cannot occur in the interior of a
genuine bisector arc. -/
theorem ProjectedBisectorArc.avoid_singleton_interior {F : AffineDistanceCoordinates E}
    {T : E → S} (deck : IsometricDeckTransitive T) {K : Set S} {a b c d : E}
    (ha : a ∈ T ⁻¹' K) (hc : c ∈ T ⁻¹' K) (hd : d ∈ T ⁻¹' K)
    (p : ProjectedBisectorArc F T K a b) {w : S}
    (one : T '' metricBisector (T ⁻¹' K) c d = {w})
    (t : I) (ht : 0 < t) (ht' : t < 1) : p.path t ≠ w := by
  intro hit
  obtain ⟨z,_,ez,zi⟩ := p.lift_interior t ht ht'
  have sub := projected_bisector_inclusion F deck ha hc hd p.segment_eq zi
    (show T z ∈ T '' metricBisector (T ⁻¹' K) c d from by rw [one,ez,hit]; simp)
  rw [one,← p.face] at sub
  have e0 := mem_singleton_iff.mp (sub (mem_range_self (0:I)))
  have e1 := mem_singleton_iff.mp (sub (mem_range_self (1:I)))
  exact zero_ne_one (p.injective (e0.trans e1.symm))

omit [T2Space S] [CompactSpace S] in
/-- The hyperbolic bisector is either empty, a point, or a genuine
parametrized edge with the affine-interior lift retained. -/
theorem klein_projected_bisector_cases {T : ℍ → S} (ct : Continuous T)
    {K : Set S} {a b : ℍ} (cp : IsCompact (metricVoronoi (T ⁻¹' K) a))
    (inj : InjOn T (metricVoronoi (T ⁻¹' K) a)) (ne : a ≠ b) :
    T '' metricBisector (T ⁻¹' K) a b = ∅ ∨
      (∃ w, T '' metricBisector (T ⁻¹' K) a b = {w}) ∨
      Nonempty (ProjectedBisectorArc kleinDistanceCoordinates T K a b) := by
  rcases klein_bisector_segment cp ne with em|⟨x,hx,y,hy,eq⟩
  · left
    change T '' {z ∈ metricVoronoi (T ⁻¹' K) a | dist z a = dist z b} = _
    rw [em,image_empty]
  by_cases e : x = y
  · subst y
    right
    left
    obtain ⟨z,hz,ez⟩ := hx
    refine ⟨T z,?_⟩
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      have m : klein v ∈ klein '' metricBisector (T ⁻¹' K) a b := mem_image_of_mem _ hv
      change klein '' metricBisector (T ⁻¹' K) a b = _ at eq
      rw [eq,segment_same] at m
      exact mem_singleton_iff.mpr (congrArg T (kleinHomeomorph.injective
        (Subtype.ext ((mem_singleton_iff.mp m).trans ez.symm))))
    · intro hw
      exact ⟨z,hz,(mem_singleton_iff.mp hw).symm⟩
  · exact Or.inr (Or.inr (projected_bisector_arc_of_segment kleinDistanceCoordinates
      kleinHomeomorph (fun _ => rfl) ct inj e eq))

omit [T2Space S] [CompactSpace S] in
/-- The Euclidean analogue, using the identity Euclidean chart. -/
theorem plane_projected_bisector_cases {T : ℂ → S} (ct : Continuous T)
    {K : Set S} {a b : ℂ} (cp : IsCompact (metricVoronoi (T ⁻¹' K) a))
    (inj : InjOn T (metricVoronoi (T ⁻¹' K) a)) (ne : a ≠ b) :
    T '' metricBisector (T ⁻¹' K) a b = ∅ ∨
      (∃ w, T '' metricBisector (T ⁻¹' K) a b = {w}) ∨
      Nonempty (ProjectedBisectorArc planeDistanceCoordinates T K a b) := by
  rcases plane_bisector_segment cp ne with em|⟨x,hx,y,hy,eq⟩
  · left
    change T '' {z ∈ metricVoronoi (T ⁻¹' K) a | dist z a = dist z b} = _
    rw [em,image_empty]
  by_cases e : x = y
  · subst y
    right
    left
    refine ⟨T x,?_⟩
    change T '' {z ∈ metricVoronoi (T ⁻¹' K) a | dist z a = dist z b} = _
    rw [eq,segment_same,image_singleton]
  · have he : planeDistanceCoordinates.coord '' metricBisector (T ⁻¹' K) a b = segment ℝ x y := by
      change id '' metricBisector (T ⁻¹' K) a b = _
      rw [image_id]
      exact eq
    exact Or.inr (Or.inr (projected_bisector_arc_of_segment planeDistanceCoordinates
      (Homeomorph.Set.univ ℂ).symm (fun _ => rfl) ct inj e he))

end Surface.Disk
end
