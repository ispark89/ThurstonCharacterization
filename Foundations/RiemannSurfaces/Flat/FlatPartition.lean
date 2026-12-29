/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.RectangleMesh
public import Foundations.RiemannSurfaces.Flat.CoverReturn

@[expose] public section
/-! # Dissection of regular rectilinear regions on a covering surface

The local natural-coordinate equation is imposed downstairs, so the
integral of the differential over an infinite cover is never required.
-/
open Complex Set Topology Filter Surface Surface.FiniteType
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat.Mesh
variable {X Y : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X} [TopologicalSpace Y] [T2Space Y]
  {q : QuadraticDifferential P} {π : Y → X}

/-- Intrinsic coordinate-axis condition. Each boundary germ is
contained in the union of the two leaves through that point. -/
def Aligned (q : QuadraticDifferential P) (π : Y → X) (K : Set Y) : Prop :=
  ∀ {D : Set ℂ} {f : ℂ → Y}, IsOpen D → ContinuousOn f D →
    NaturalDevelopment q D (π ∘ f) → ∀ z ∈ D, ∀ᶠ w in 𝓝 z,
    f w ∈ K → w.re = z.re ∨ w.im = z.im

structure Patch (q : QuadraticDifferential P) (π : Y → X) where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ab : a < b
  cd : c < d
  f : ℂ → Y
  D : Set ℂ
  op : IsOpen D
  sub : closure (box a b c d) ⊆ D
  ct : ContinuousOn f D
  nat : NaturalDevelopment q D (π ∘ f)
  inj : InjOn (π ∘ f) D
  opened : ∀ U ⊆ D, IsOpen U → IsOpen (f '' U)

namespace Patch

def rect (R : Patch q π) := box R.a R.b R.c R.d
def region (R : Patch q π) := R.f '' R.rect

variable (R : Patch q π)

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] [T2Space Y] in
theorem inside : R.rect ⊆ R.D := subset_closure.trans R.sub

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] [T2Space Y] in
theorem open_rect : IsOpen R.rect := box_open _ _ _ _

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] [T2Space Y] in
theorem open_region : IsOpen R.region := R.opened R.rect R.inside R.open_rect

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem closure_region : closure R.region = R.f '' closure R.rect := by
  refine Subset.antisymm (closure_minimal (image_mono subset_closure) ?_)
    (R.ct.mono R.sub).image_closure
  exact ((box_compact R.ab R.cd).image_of_continuousOn (R.ct.mono R.sub)).isClosed

omit [T2Space X] in
/-- A rectangular patch has an intrinsically rectilinear frontier.
An overlap with another natural chart is a translation or a half-turn. -/
theorem aligned : Aligned q π (frontier R.region) := by
  intro D g op cg ng z hz
  have c := cg.continuousAt (op.mem_nhds hz)
  by_cases e : g z ∈ frontier R.region
  · obtain ⟨u,hu,gu⟩ := R.closure_region ▸ e.1
    obtain ⟨s,ss,eq⟩ := ng.match_germs R.nat op R.op hz (R.sub hu)
      (congrArg π gu.symm)
    let T := fun w : ℂ => u+s*(w-z)
    have ct : Continuous T := continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
    have tz : T z = u := by simp [T]
    have near : ∀ᶠ w in 𝓝 z, T w ∈ R.D := ct.continuousAt
      (R.op.mem_nhds (by rw [tz]; exact R.sub hu))
    have fixed (F : ℂ → ℝ) (co : Continuous F) (a : ℝ) :
        ∀ᶠ w in 𝓝 z, F (T w) = a → F (T w) = F u := by
      by_cases ha : F u = a
      · exact Eventually.of_forall (fun w h => h.trans ha.symm)
      · filter_upwards [(co.comp ct).continuousAt.eventually_ne
          (show (F ∘ T) z ≠ a by simp [tz,ha])] with w hw h
        exact (hw h).elim
    filter_upwards [near,eq,fixed re continuous_re R.a,fixed re continuous_re R.b,
      fixed im continuous_im R.c,fixed im continuous_im R.d] with w hw ew a b c d fw
    obtain ⟨v,hv,vg⟩ := R.closure_region ▸ fw.1
    have vt : T w = v := R.inj hw (R.sub hv) (ew.symm.trans (congrArg π vg.symm))
    have edge : v ∈ frontier R.rect := by
      refine ⟨hv,fun h => fw.2 (R.open_region.interior_eq.symm ▸ ?_)⟩
      exact ⟨v,interior_subset h,vg⟩
    rw [← vt] at edge
    have line : (T w).re = u.re ∨ (T w).im = u.im := by
      rcases box_edge R.ab R.cd edge with h|h|h|h
      · exact Or.inl (a h)
      · exact Or.inl (b h)
      · exact Or.inr (c h)
      · exact Or.inr (d h)
    rcases sq_eq_one_iff.mp ss with h|h <;> rcases line with he|he
    · left; simp [T,h] at he; linarith
    · right; simp [T,h] at he; linarith
    · left; simp [T,h] at he; linarith
    · right; simp [T,h] at he; linarith
  · filter_upwards [c (isClosed_frontier.isOpen_compl.mem_nhds e)] with w hw h
    exact (hw h).elim

end Patch

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] [T2Space Y] in
theorem Aligned.mono {K L : Set Y} (h : Aligned q π K) (sub : L ⊆ K) : Aligned q π L := by
  intro D f o c n z hz
  exact (h o c n z hz).mono (fun w hw p => hw (sub p))

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] [T2Space Y] in
theorem Aligned.union {K L : Set Y} (h : Aligned q π K) (g : Aligned q π L) :
    Aligned q π (K ∪ L) := by
  intro D f o c n z hz
  filter_upwards [h o c n z hz,g o c n z hz] with w a b e
  exact e.elim a b

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] [T2Space Y] in
theorem Aligned.inter_frontier {K L : Set Y} (h : Aligned q π (frontier K))
    (g : Aligned q π (frontier L)) : Aligned q π (frontier (K ∩ L)) := by
  refine Aligned.mono (Aligned.union h g) ?_
  intro z hz
  rcases frontier_inter_subset K L hz with p|p
  · exact Or.inl p.1
  · exact Or.inr p.2

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] [T2Space Y] in
theorem Aligned.minus_frontier {K L : Set Y} (h : Aligned q π (frontier K))
    (g : Aligned q π (frontier L)) : Aligned q π (frontier (K \ closure L)) := by
  change Aligned q π (frontier (K ∩ (closure L)ᶜ))
  apply h.inter_frontier
  rw [frontier_compl]
  exact g.mono frontier_closure_subset

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] [T2Space Y] in
theorem Aligned.finite_lines {K : Set Y} (h : Aligned q π K) (R : Patch q π) :
    ∃ L : Finset ℝ, ∀ z ∈ closure R.rect, R.f z ∈ K → z.re ∈ L ∨ z.im ∈ L := by
  classical
  let U (z : ℂ) := {w : ℂ | R.f w ∈ K → w.re = z.re ∨ w.im = z.im}
  obtain ⟨s,_,cover⟩ := (box_compact R.ab R.cd).elim_nhds_subcover U
    (fun z hz => h R.op R.ct R.nat z (R.sub hz))
  refine ⟨s.image re ∪ s.image im,?_⟩
  intro z hz hk
  obtain ⟨w,hw⟩ := mem_iUnion.mp (cover hz)
  obtain ⟨ws,mem⟩ := mem_iUnion.mp hw
  rcases mem hk with e|e
  · exact Or.inl (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w,ws,e.symm⟩))
  · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w,ws,e.symm⟩))

/-- Open faces are disjoint, and the closed faces cover the region. -/
def Rectangles (q : QuadraticDifferential P) (π : Y → X) (U : Set Y) : Prop :=
  ∃ S : Set (Set Y), S.Finite ∧
    (∀ B ∈ S, B ⊆ U ∧ ∃ R : Patch q π, B = R.region) ∧
    (∀ B ∈ S, ∀ C ∈ S, ∀ z ∈ B, z ∈ C → B = C) ∧ U ⊆ closure (⋃₀ S)

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] [T2Space Y] in
theorem Patch.grid (R : Patch q π) {V : Set Y} (op : IsOpen V)
    (bd : Aligned q π (frontier V)) : Rectangles q π (V ∩ R.region) := by
  classical
  let O := R.rect ∩ R.f ⁻¹' V
  have oO : IsOpen O := (R.ct.mono R.inside).isOpen_inter_preimage R.open_rect op
  obtain ⟨L,cut⟩ := bd.finite_lines R
  let G : Finset ℝ := insert R.a (insert R.b (insert R.c (insert R.d L)))
  have inc : L ⊆ G := fun t ht => by simp [G,ht]
  have cuts (z : ℂ) (hz : z ∈ frontier O) : z.re ∈ G ∨ z.im ∈ G := by
    have zr : z ∈ closure R.rect := closure_mono inter_subset_left hz.1
    by_cases ri : z ∈ R.rect
    · have fr : R.f z ∈ frontier V := by
        have c := (R.ct.mono ((closure_mono (show O ⊆ R.rect from inter_subset_left)).trans R.sub)).image_closure
        refine ⟨closure_mono (show R.f '' O ⊆ V from image_subset_iff.mpr inter_subset_right)
          (c (mem_image_of_mem _ hz.1)),?_⟩
        intro inV
        exact hz.2 (oO.interior_eq.symm ▸ And.intro ri (show R.f z ∈ V from interior_subset inV))
      exact (cut z zr fr).imp (fun h => inc h) (fun h => inc h)
    · have e := box_edge R.ab R.cd (show z ∈ frontier R.rect from
        ⟨zr,fun h => ri (interior_subset h)⟩)
      rcases e with h|h|h|h <;> simp [G,h]
  have cov := cells_cover (L := G) oO (a := R.a) (b := R.b) (c := R.c) (d := R.d)
    (by simp [G]) (by simp [G]) (by simp [G]) (by simp [G]) inter_subset_left cuts
  let S := (fun C => R.f '' C) '' cells G O
  have sub (C) (hC : C ∈ cells G O) : C ⊆ R.rect := hC.1.trans inter_subset_left
  refine ⟨S,(cells_finite G O).image _,?_,?_,?_⟩
  · rintro _ ⟨C,hC,rfl⟩
    refine ⟨?_,?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨(hC.1 hz).2,mem_image_of_mem _ (sub C hC hz)⟩
    · have d := (closure_mono (sub C hC)).trans R.sub
      obtain ⟨_,l,r,b,t,lr,bt,rfl⟩ := hC
      exact ⟨{R with a := l, b := r, c := b, d := t, ab := lr.2.2.1, cd := bt.2.2.1, sub := d},rfl⟩
  · rintro _ ⟨C,hC,rfl⟩ _ ⟨B,hB,rfl⟩ _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    have yx := R.inj (R.inside (sub B hB hy)) (R.inside (sub C hC hx)) (congrArg π e)
    rw [cells_unique hC hB hx (yx ▸ hy)]
  · rintro _ ⟨inV,z,rz,rfl⟩
    have subO : ⋃₀ cells G O ⊆ R.rect := sUnion_subset_iff.mpr sub
    have ct := (R.ct.mono ((closure_mono subO).trans R.sub)).image_closure
    refine closure_mono ?_ (ct (mem_image_of_mem _ (cov ⟨rz,inV⟩)))
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨C,hC,xc⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨_,mem_image_of_mem (fun C => R.f '' C) hC,mem_image_of_mem _ xc⟩

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] [T2Space Y] in
theorem Rectangles.join {U V W : Set Y} (r : Rectangles q π V) (s : Rectangles q π W)
    (vu : V ⊆ U) (wu : W ⊆ U) (dj : Disjoint V W) (cov : U ⊆ closure V ∪ closure W) :
    Rectangles q π U := by
  obtain ⟨S,fs,ps,ds,cs⟩ := r
  obtain ⟨T,ft,pt,dt,ct⟩ := s
  refine ⟨S ∪ T,fs.union ft,?_,?_,?_⟩
  · rintro B (h|h)
    · exact ⟨(ps B h).1.trans vu,(ps B h).2⟩
    · exact ⟨(pt B h).1.trans wu,(pt B h).2⟩
  · rintro B (h|h) C (k|k) x hx hy
    · exact ds B h C k x hx hy
    · exact (Set.disjoint_left.mp dj ((ps B h).1 hx) ((pt C k).1 hy)).elim
    · exact (Set.disjoint_left.mp dj ((ps C k).1 hy) ((pt B h).1 hx)).elim
    · exact dt B h C k x hx hy
  · rw [sUnion_union,closure_union]
    exact cov.trans (union_subset_union (closure_minimal cs isClosed_closure)
      (closure_minimal ct isClosed_closure))

omit [T2Space X] in
theorem rectangles_of_cover (S : Finset (Patch q π)) (U : Set Y) (op : IsOpen U)
    (bd : Aligned q π (frontier U)) (cov : closure U ⊆ ⋃ R ∈ S, R.region) :
    Rectangles q π U := by
  classical
  induction S using Finset.induction_on generalizing U with
  | empty =>
    have e : U = ∅ := Set.eq_empty_of_subset_empty (subset_closure.trans (by simpa using cov))
    subst U
    exact ⟨∅,finite_empty,by simp,by simp,empty_subset _⟩
  | @insert R S _ ih =>
    let V := U ∩ R.region
    let W := U \ closure R.region
    have wo : IsOpen W := op.sdiff isClosed_closure
    have wc : closure W ⊆ ⋃ B ∈ S, B.region := by
      have out : closure W ⊆ R.regionᶜ :=
        closure_minimal (fun x hx h => hx.2 (subset_closure h)) R.open_region.isClosed_compl
      intro x hx
      have e := cov (closure_mono (show W ⊆ U from sdiff_subset) hx)
      simp only [Finset.set_biUnion_insert] at e
      exact e.resolve_left (out hx)
    apply (R.grid op bd).join (ih W wo (bd.minus_frontier R.aligned) wc) inter_subset_left sdiff_subset
    · exact Set.disjoint_left.mpr fun x hx hy => hy.2 (subset_closure hx.2)
    · intro x hx
      by_cases h : x ∈ closure R.region
      · exact Or.inl (op.inter_closure ⟨hx,h⟩)
      · exact Or.inr (subset_closure ⟨hx,h⟩)

omit [T2Space Y] [T2Space X] in
/-- An unmarked regular point in a covering surface has an embedded
closed box of natural coordinates, injective even after projection. -/
theorem exists_patch (loc : IsLocalHomeomorph π) {p : Y} (reg : π p ∉ singularSet q) :
    ∃ R : Patch q π, p ∈ R.region := by
  obtain ⟨e,ep,eq⟩ := loc p
  obtain ⟨U,V,φ,g,uo,vo,pu,v0,fp,g0,mφ,mg,li,ri,ct,nd,_⟩ := regular_local_development reg
  have et : π p ∈ e.target := by rw [eq]; exact e.map_source ep
  let D := V ∩ g ⁻¹' e.target
  have od : IsOpen D := nd.hol.continuousOn.isOpen_inter_preimage vo e.open_target
  have d0 : 0 ∈ D := ⟨v0,show g 0 ∈ e.target from g0.symm ▸ et⟩
  let f := e.symm ∘ g
  have pf : EqOn (π ∘ f) g D := by
    intro z hz
    rw [eq]
    exact e.right_inv hz.2
  have cf : ContinuousOn f D := e.symm.continuousOn.comp
    (nd.hol.continuousOn.mono inter_subset_left) (fun z hz => hz.2)
  have inj : InjOn (π ∘ f) D := by
    intro x hx y hy h
    rw [pf hx,pf hy] at h
    exact (ri hx.1).symm.trans ((congrArg φ h).trans (ri hy.1))
  have opened (S : Set ℂ) (sd : S ⊆ D) (so : IsOpen S) : IsOpen (f '' S) := by
    have oe : g '' S = U ∩ φ ⁻¹' S := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨mg (sd hz).1,show φ (g z) ∈ S from (ri (sd hz).1).symm ▸ hz⟩
      · rintro ⟨hy,hs⟩
        exact ⟨_,hs,li hy⟩
    rw [show f = e.symm ∘ g by rfl,image_comp]
    apply e.symm.isOpen_image_of_subset_source
    · rw [oe]; exact ct.isOpen_inter_preimage uo so
    · rintro _ ⟨z,hz,rfl⟩; exact (sd hz).2
  obtain ⟨ε,hε,b⟩ := Metric.isOpen_iff.mp od 0 d0
  let r := ε/3
  have rp : 0 < r := by dsimp [r]; linarith
  have lr : -r < r := by linarith
  have sub : closure (box (-r) r (-r) r) ⊆ D := by
    rw [box_closure lr lr]
    intro z hz
    apply b
    rw [Metric.mem_ball,dist_zero_right]
    have re' : |z.re| ≤ r := abs_le.mpr hz.1
    have im' : |z.im| ≤ r := abs_le.mpr hz.2
    exact (norm_le_abs_re_add_abs_im z).trans_lt (by dsimp [r] at re' im'; linarith)
  let R : Patch q π := ⟨-r,r,-r,r,lr,lr,f,D,od,sub,cf,
    (nd.mono (show D ⊆ V from inter_subset_left)).congr_open od pf,inj,opened⟩
  refine ⟨R,0,⟨by simp [R,rp],by simp [R,rp],by simp [R,rp],by simp [R,rp]⟩,?_⟩
  change e.symm (g 0) = p
  rw [g0,eq,e.left_inv ep]

omit [T2Space X] in
/-- The regular part of the rectilinear dissection theorem.
No initial finite cover, coordinates or partition are inputs. -/
theorem regular_rectangles (loc : IsLocalHomeomorph π) {U : Set Y}
    (op : IsOpen U) (kc : IsCompact (closure U)) (bd : Aligned q π (frontier U))
    (reg : ∀ x ∈ closure U, π x ∉ singularSet q) : Rectangles q π U := by
  obtain ⟨s,hs⟩ := kc.elim_finite_subcover (fun R : Patch q π => R.region)
    Patch.open_region (fun x hx => mem_iUnion.mpr (exists_patch loc (reg x hx)))
  exact rectangles_of_cover s U op bd hs
end RiemannSurface.Flat.Mesh
