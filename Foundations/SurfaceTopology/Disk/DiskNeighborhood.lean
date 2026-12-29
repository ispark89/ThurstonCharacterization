/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Bigon.LocalBigon
public import Foundations.SurfaceTopology.Isotopy.Tent
public import Mathlib.Analysis.Convex.GaugeRescale

@[expose] public section
open Surface.Isotopy Surface.Separation Surface.Curves
/-! # Neighborhoods of embedded disks in topological surfaces

Local inward homeomorphisms are composed using compactness of the
boundary. Inverting the composition enlarges the embedded disk.
No metric, smooth or conformal structure on the surface is needed.
-/
open Set Function Topology Surface Thurston Metric
noncomputable section
namespace Surface.Disk

/-- A closed disk with its designated interior, regarded as a region
of a Hausdorff surface. -/
structure DiskRegion {S : Type} [TopologicalSpace S] (B : Set S) where
  e : UnitDisk ≃ₜ B
  interior_eq : ∀ z : UnitDisk, (e z).val ∈ interior B ↔ ‖z.val‖ < 1

/-- Finite composition of inward moves on a compact portion of the
boundary. Every boundary point that is not moved inside is fixed. -/
theorem inward_moves_on_compact {S : Type} [TopologicalSpace S]
    {B O K : Set S} (compact : IsCompact K) (kf : K ⊆ frontier B)
    (local' : ∀ x ∈ frontier B, x ∈ K → ∃ h : S ≃ₜ S, MapsTo h B B ∧
      (∀ y ∉ O, h y = y) ∧ h x ∈ interior B ∧
      (∀ y ∈ frontier B, h y = y ∨ h y ∈ interior B)) :
    ∃ h : S ≃ₜ S, MapsTo h B B ∧ (∀ y ∉ O, h y = y) ∧
      MapsTo h K (interior B) ∧ (∀ y ∈ frontier B, h y = y ∨ h y ∈ interior B) := by
  classical
  let T := {h : S ≃ₜ S // MapsTo h B B ∧ (∀ y ∉ O, h y = y) ∧
    ∀ y ∈ frontier B, h y = y ∨ h y ∈ interior B}
  let V (h : T) := h.val ⁻¹' interior B
  have op (h : T) : IsOpen (V h) := isOpen_interior.preimage h.val.continuous
  have cover : K ⊆ ⋃ h : T, V h := by
    intro x hx
    obtain ⟨h,hb,ho,hi,hf⟩ := local' x (kf hx) hx
    exact mem_iUnion.mpr ⟨⟨h,hb,ho,hf⟩,hi⟩
  obtain ⟨F,hF⟩ := compact.elim_finite_subcover V op cover
  have mapsInterior (h : S ≃ₜ S) (hb : MapsTo h B B) : MapsTo h (interior B) (interior B) := by
    intro x hx
    have mem : h x ∈ h '' interior B := mem_image_of_mem _ hx
    rw [h.image_interior] at mem
    exact interior_mono hb.image_subset mem
  have combine (K : Finset T) : ∃ h : S ≃ₜ S, MapsTo h B B ∧
      (∀ y ∉ O, h y = y) ∧
      (∀ y ∈ frontier B, (∃ t ∈ K, y ∈ V t) → h y ∈ interior B) ∧
      ∀ y ∈ frontier B, h y = y ∨ h y ∈ interior B := by
    induction K using Finset.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl S,fun _ h => h,fun _ _ => rfl,
        by simp,fun _ _ => Or.inl rfl⟩
    | @insert t K ht ih =>
      obtain ⟨h,hb,ho,hv,hf⟩ := ih
      refine ⟨h.trans t.val,t.property.1.comp hb,fun y hy => by
        change t.val (h y) = y
        rw [ho y hy,t.property.2.1 y hy],?_,?_⟩
      · intro y hy hmem
        rcases hf y hy with eq|hi
        · obtain ⟨k,hk,hyk⟩ := hmem
          rcases Finset.mem_insert.mp hk with rfl|hk
          · change k.val y ∈ interior B at hyk
            simpa only [Homeomorph.trans_apply,eq] using hyk
          · exact mapsInterior t.val t.property.1 (hv y hy ⟨k,hk,hyk⟩)
        · exact mapsInterior t.val t.property.1 hi
      · intro y hy
        rcases hf y hy with eq|hi
        · simpa only [Homeomorph.trans_apply,eq] using t.property.2.2 y hy
        · exact Or.inr (mapsInterior t.val t.property.1 hi)
  obtain ⟨h,hb,ho,hv,hf⟩ := combine F
  refine ⟨h,hb,ho,?_,hf⟩
  intro y hy
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hF hy)
  obtain ⟨hk',mem⟩ := mem_iUnion.mp hk
  exact hv y (kf hy) ⟨k,hk',mem⟩

/-- Finite composition of inward homeomorphisms. A boundary point
which has not yet entered the interior remains at its initial position. -/
theorem enlarge_disk_of_inward_moves {S : Type} [TopologicalSpace S] [T2Space S]
    {B O : Set S} (e : UnitDisk ≃ₜ B) (bo : B ⊆ O)
    (local' : ∀ x ∈ frontier B, ∃ h : S ≃ₜ S, MapsTo h B B ∧
      (∀ y ∉ O, h y = y) ∧ h x ∈ interior B ∧
      (∀ y ∈ frontier B, h y = y ∨ h y ∈ interior B)) :
    ∃ A : Set S, Nonempty (UnitDisk ≃ₜ A) ∧ B ⊆ interior A ∧ A ⊆ O := by
  classical
  have compact : IsCompact B := isCompact_iff_compactSpace.mpr e.compactSpace
  have cl : IsClosed B := compact.isClosed
  obtain ⟨h,hb,ho,hv,hf⟩ := inward_moves_on_compact
    (compact.of_isClosed_subset isClosed_frontier (fun x hx => by rw [← cl.closure_eq]; exact hx.1))
    (Subset.rfl : frontier B ⊆ frontier B) (fun x hx _ => local' x hx)
  have mapsInterior : MapsTo h (interior B) (interior B) := by
    intro x hx
    have m : h x ∈ h '' interior B := mem_image_of_mem _ hx
    rw [h.image_interior] at m
    exact interior_mono hb.image_subset m
  let A := h ⁻¹' B
  have all : MapsTo h B (interior B) := by
    intro y hy
    by_cases hi : y ∈ interior B
    · exact mapsInterior hi
    · exact hv ⟨subset_closure hy,hi⟩
  have eq : h.symm '' B = A := by rw [h.image_symm]
  refine ⟨A,⟨e.trans ((h.symm.image B).trans (Homeomorph.setCongr eq))⟩,?_,?_⟩
  · rw [← h.preimage_interior]
    exact all
  · intro y hy
    by_contra n
    exact n (bo (by simpa only [A,mem_preimage,ho y n] using hy))

/-- Transfer a homeomorphism supported in a coordinate ball to the
ambient surface by the identity, including the edge of the ball. -/
theorem lift_ball_homeomorphism {S : Type} [TopologicalSpace S] [T2Space S]
    (φ : OpenPartialHomeomorph S ℂ) {p : ℂ} {r : ℝ}
    (sub : closedBall p r ⊆ φ.target) (h : ℂ ≃ₜ ℂ)
    (fix : ∀ z ∉ ball p r, h z = z) :
    ∃ u : S ≃ₜ S, (∀ z ∈ closedBall p r, u (φ.symm z) = φ.symm (h z)) ∧
      ∀ y ∉ φ.symm '' ball p r, u y = y := by
  let K := closedBall p r
  have hs : h '' K = K := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      by_contra no
      have hz : h w = w := h.injective (fix (h w) (fun m => no (ball_subset_closedBall m)))
      exact no (hz.symm ▸ hw)
    · intro hz
      refine ⟨h.symm z,?_,h.apply_symm_apply z⟩
      by_contra no
      have eq := fix (h.symm z) (fun m => no (ball_subset_closedBall m))
      rw [h.apply_symm_apply] at eq
      exact no (eq ▸ hz)
  let A := φ.symm '' K
  let j : K → S := fun z => φ.symm z.val
  have cj : Continuous j := (continuousOn_iff_continuous_domRestrict.mp
    (φ.continuousOn_symm.mono sub))
  have inj : Injective j := fun x y eq => Subtype.ext (φ.symm.injOn (sub x.property) (sub y.property) eq)
  have rg : range j = A := by ext z; simp [j,A,K]
  let e : K ≃ₜ A := (cj.isClosedEmbedding inj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr rg)
  have ev (z : K) : (e z).val = φ.symm z.val := rfl
  let k : K ≃ₜ K := (h.image K).trans (Homeomorph.setCongr hs)
  let g := e.symm.trans (k.trans e)
  have cl : IsClosed A := ((isCompact_closedBall p r).image_of_continuousOn (φ.continuousOn_symm.mono sub)).isClosed
  have edge (y : A) (hy : y.val ∈ frontier A) : g y = y := by
    obtain ⟨z,rfl⟩ := e.surjective y
    have n : z.val ∉ ball p r := by
      intro hz
      have op : IsOpen (φ.symm '' ball p r) := φ.symm.isOpen_image_of_subset_source isOpen_ball
        (ball_subset_closedBall.trans sub)
      exact hy.2 (interior_maximal (image_mono ball_subset_closedBall) op ⟨z.val,hz,(ev z).symm⟩)
    change e (k (e.symm (e z))) = e z
    rw [e.symm_apply_apply]
    congr 1
    exact Subtype.ext (fix z.val n)
  obtain ⟨u,hu,off⟩ := extend_closed_homeomorph cl g edge
  have on' (z : ℂ) (hz : z ∈ K) : u (φ.symm z) = φ.symm (h z) := by
    rw [← ev ⟨z,hz⟩,hu (e ⟨z,hz⟩)]
    change (e (k (e.symm (e ⟨z,hz⟩)))).val = _
    rw [e.symm_apply_apply,ev]
    rfl
  refine ⟨u,on',?_⟩
  intro y ny
  by_cases hy : y ∈ A
  · obtain ⟨z,hz,rfl⟩ := hy
    rw [on' z hz,fix z (fun m => ny ⟨z,m,rfl⟩)]
  · exact off y hy

/-- Plane Jordan–Schönflies in complex coordinates. The underlying
plane is real two-dimensional; no conformal structure is used. -/
theorem round_plane_jordan {C : Set ℂ} (hc : Nonempty (C ≃ₜ Circle)) :
    ∃ e : ℂ ≃ₜ ℂ, e '' C = Metric.sphere (0:ℂ) 1 := by
  let a : ℂ ≃ₜ Schoenflies.Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let B := Metric.sphere (0:ℂ) 1
  let b : B ≃ₜ Circle := Homeomorph.refl _
  let f := ((a.image C).symm.trans hc.some).trans (b.symm.trans (a.image B))
  have sc := plane_jordan (C := a '' C) ⟨(a.image C).symm.trans hc.some⟩
  have sb := plane_jordan (C := a '' B) ⟨(a.image B).symm.trans b⟩
  obtain ⟨u,hu⟩ := Schoenflies.jordan_schoenflies_of_homeomorph sc sb f
  have eq : u '' (a '' C) = a '' B := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨z,hz,rfl⟩
      rw [show u z = _ from hu ⟨z,hz⟩]
      exact (f _).property
    · intro z hz
      let w := f.symm ⟨z,hz⟩
      exact ⟨w,w.property,(hu w).trans (congrArg Subtype.val (f.apply_symm_apply _))⟩
  refine ⟨(a.trans u).trans a.symm,?_⟩
  change (a.symm ∘ (u ∘ a)) '' C = B
  rw [image_comp,image_comp,eq,a.image_symm,preimage_image_eq _ a.injective]

/-- A compact planar region with Jordan boundary is the closed Jordan
disk. The open part is given explicitly so the proof does not invoke
an unformalized invariance-of-domain result. -/
theorem round_planar_region {L U C : Set ℂ} (lc : IsCompact L)
    (uo : IsOpen U) (un : U.Nonempty) (sep : Disjoint U C)
    (parts : L = U ∪ C) (hc : Nonempty (C ≃ₜ Circle)) :
    ∃ h : ℂ ≃ₜ ℂ, h '' L = UnitDisk ∧ h '' U = ball 0 1 ∧ h '' C = sphere 0 1 := by
  obtain ⟨h,hc'⟩ := round_plane_jordan hc
  let M := h '' L
  let V := h '' U
  have comp : IsCompact M := lc.image h.continuous
  have vo : IsOpen V := h.isOpenMap _ uo
  have vn : V.Nonempty := un.image _
  have msplit : M = V ∪ sphere (0:ℂ) 1 := by
    rw [show M = h '' (U ∪ C) from congrArg (fun s : Set ℂ => h '' s) parts,
      image_union,hc']
  have vd : Disjoint V (sphere (0:ℂ) 1) := by
    rw [← hc']
    exact sep.image h.injective.injOn (subset_univ _) (subset_univ _)
  have sub : M ⊆ UnitDisk := by
    obtain ⟨z,hz,hm⟩ := comp.exists_isMaxOn (vn.mono (by rw [msplit]; exact subset_union_left)) continuous_norm.continuousOn
    have le : ‖z‖ ≤ 1 := by
      by_contra! bad
      have vz : z ∈ V := by
        rw [msplit] at hz
        exact hz.resolve_right (fun m => bad.ne' (mem_sphere_zero_iff_norm.mp m))
      obtain ⟨r,hr,rs⟩ := Metric.mem_nhds_iff.mp (vo.mem_nhds vz)
      let t := 1 + r / (2 * ‖z‖)
      have zp : 0 < ‖z‖ := zero_lt_one.trans bad
      have tp : 1 < t := by dsimp [t]; linarith [div_pos hr (mul_pos (by norm_num : (0:ℝ)<2) zp)]
      have near : t • z ∈ ball z r := by
        rw [mem_ball,dist_eq_norm,show t • z - z = (t-1) • z by rw [sub_smul,one_smul],norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr tp.le)]
        dsimp [t]
        have eq : (1 + r / (2 * ‖z‖) - 1) * ‖z‖ = r / 2 := by field_simp; ring
        rw [eq]; linarith
      have mem : t • z ∈ M := by rw [msplit]; exact Or.inl (rs near)
      have lb : ‖t • z‖ ≤ ‖z‖ := hm mem
      rw [norm_smul,Real.norm_of_nonneg (zero_lt_one.trans tp).le] at lb
      nlinarith
    intro w hw
    rw [mem_closedBall,dist_zero_right]
    exact (hm hw).trans le
  have vsub : V ⊆ ball (0:ℂ) 1 := by
    intro z hz
    have m : z ∈ M := by rw [msplit]; exact Or.inl hz
    exact lt_of_le_of_ne (mem_closedBall.mp (sub m)) (fun eq => disjoint_left.mp vd hz eq)
  have all : ball (0:ℂ) 1 ⊆ V := by
    apply (convex_ball (0:ℂ) 1).isPreconnected.subset_left_of_subset_union vo comp.isClosed.isOpen_compl
    · exact disjoint_left.mpr (fun z hz h' => h' (by rw [msplit]; exact Or.inl hz))
    · intro z hz
      by_cases hm : z ∈ M
      · exact Or.inl (by rw [msplit] at hm; exact hm.resolve_right (fun e => (mem_ball.mp hz).ne (mem_sphere.mp e)))
      · exact Or.inr hm
    · obtain ⟨z,hz⟩ := vn
      exact ⟨z,vsub hz,hz⟩
  have ve : V = ball (0:ℂ) 1 := Subset.antisymm vsub all
  refine ⟨h,?_,ve,hc'⟩
  change M = UnitDisk
  rw [msplit,ve]
  exact ball_union_sphere
/-- A local planar chart makes an embedded disk round near any of
its boundary points. A small convex cap in the disk parameters is
entirely contained in the original chart. -/
theorem disk_round_chart {S : Type} [TopologicalSpace S] [T2Space S]
    {B O : Set S} (R : DiskRegion B) (oo : IsOpen O) {x : S} (xo : x ∈ O)
    (xf : x ∈ frontier B) (φ : OpenPartialHomeomorph S ℂ) (xs : x ∈ φ.source) :
    ∃ ψ : OpenPartialHomeomorph S ℂ, ∃ W : Set S, IsOpen W ∧ x ∈ W ∧
      W ⊆ ψ.source ∧ W ⊆ O ∧ ‖ψ x‖ = 1 ∧
      ∀ y ∈ W, y ∈ B ↔ ψ y ∈ UnitDisk := by
  have bc : IsCompact B := isCompact_iff_compactSpace.mpr R.e.compactSpace
  have xb : x ∈ B := by rw [← bc.isClosed.closure_eq]; exact xf.1
  let q : UnitDisk := R.e.symm ⟨x,xb⟩
  have ex : (R.e q).val = x := congrArg Subtype.val (R.e.apply_symm_apply ⟨x,xb⟩)
  have qn : ‖q.val‖ = 1 := by
    have le : ‖q.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using q.property
    apply le_antisymm le
    by_contra! lt
    exact xf.2 (ex ▸ (R.interior_eq q).mpr lt)
  let F₀ : UnitDisk → S := fun z => (R.e z).val
  have cf₀ : Continuous F₀ := continuous_subtypeVal.comp R.e.continuous
  obtain ⟨ρ,hρ,near⟩ := Metric.mem_nhds_iff.mp (cf₀.continuousAt.preimage_mem_nhds
    ((φ.open_source.inter oo).mem_nhds (show F₀ q ∈ φ.source ∩ O by rw [show F₀ q = x from ex]; exact ⟨xs,xo⟩)))
  let r := min (ρ/2) (1/2)
  have rp : 0 < r := lt_min (by positivity) (by norm_num)
  have rρ : r < ρ := (min_le_left _ _).trans_lt (by linarith)
  have r1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let K : Set ℂ := UnitDisk ∩ closedBall q.val r
  have kc : IsCompact K := (isCompact_closedBall _ _).inter_right isClosed_closedBall
  have kv : Convex ℝ K := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have ki : interior K = ball (0:ℂ) 1 ∩ ball q.val r := by
    rw [show K = UnitDisk ∩ closedBall q.val r from rfl,interior_inter,interior_closedBall _ one_ne_zero,
      interior_closedBall _ rp.ne']
  have kn : (interior K).Nonempty := by
    refine ⟨(1-r/2) • q.val,?_⟩
    rw [ki]
    constructor
    · rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (by linarith),qn,mul_one]
      linarith
    · rw [mem_ball,dist_eq_norm,show (1-r/2) • q.val - q.val = ((1-r/2)-1) • q.val by module,norm_smul,Real.norm_eq_abs,qn,mul_one]
      rw [show (1-r/2)-1 = -(r/2) by ring,abs_neg,abs_of_pos (by positivity)]
      linarith
  let f : K → S := fun z => F₀ ⟨z.val,z.property.1⟩
  have cf : Continuous f := cf₀.comp (continuous_subtypeVal.subtype_mk _)
  have fi : Injective f := fun a b h => Subtype.ext (congrArg (fun z : UnitDisk => z.val) (R.e.injective (Subtype.ext h)))
  have fw (z : K) : f z ∈ φ.source ∩ O := by
    apply near
    change dist (⟨z.val,z.property.1⟩ : UnitDisk) q < ρ
    exact (mem_closedBall.mp z.property.2).trans_lt rρ
  let F : K → ℂ := fun z => φ (f z)
  have cF : Continuous F := by
    exact continuousOn_univ.mp (φ.continuousOn.comp cf.continuousOn (fun z _ => (fw z).1))
  have iF : Injective F := fun a b eq => fi (φ.injOn (fw a).1 (fw b).1 eq)
  let L := range F
  let U := F '' {z : K | z.val ∈ interior K}
  let C := F '' {z : K | z.val ∈ frontier K}
  let : CompactSpace K := isCompact_iff_compactSpace.mp kc
  have lc : IsCompact L := isCompact_range cF
  have fp : frontier K = K \ interior K := by rw [frontier,kc.isClosed.closure_eq]
  have split : L = U ∪ C := by
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      by_cases ha : a.val ∈ interior K
      · exact Or.inl (mem_image_of_mem _ ha)
      · exact Or.inr (mem_image_of_mem _ (show a.val ∈ frontier K by rw [fp]; exact ⟨a.property,ha⟩))
    · rintro (⟨a,_,rfl⟩|⟨a,_,rfl⟩) <;> exact mem_range_self _
  have ds : Disjoint U C := by
    apply disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
    exact hb.2 (iF eq ▸ ha)
  let Z : Set B := R.e '' {z : UnitDisk | z.val ∈ ball q.val r}
  have zo : IsOpen Z := R.e.isOpenMap _ (isOpen_ball.preimage continuous_subtypeVal)
  obtain ⟨N,no,neq⟩ := isOpen_induced_iff.mp zo
  have xn : x ∈ N := by
    have m : R.e q ∈ Z := mem_image_of_mem _ (mem_ball_self rp)
    rw [← neq] at m
    exact ex ▸ m
  have inN (z : UnitDisk) : (R.e z).val ∈ N ↔ z.val ∈ ball q.val r := by
    change R.e z ∈ Subtype.val ⁻¹' N ↔ _
    rw [neq,R.e.injective.mem_set_image]
    rfl
  have ui : f '' {z : K | z.val ∈ interior K} = interior B ∩ N := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [ki] at hz
      exact ⟨(R.interior_eq _).mpr (by simpa only [mem_ball,dist_zero_right] using hz.1),
        (inN _).mpr hz.2⟩
    · rintro ⟨yb,yn⟩
      let z := R.e.symm ⟨y,interior_subset yb⟩
      have ez : (R.e z).val = y := congrArg Subtype.val (R.e.apply_symm_apply _)
      have zn := (inN z).mp (ez.symm ▸ yn)
      have zi := (R.interior_eq z).mp (ez.symm ▸ yb)
      let w : K := ⟨z.val,z.property,ball_subset_closedBall zn⟩
      refine ⟨w,?_,ez⟩
      rw [ki]
      exact ⟨by simpa only [mem_ball,dist_zero_right] using zi,zn⟩
  have ps : interior B ∩ N ⊆ φ.source := by
    rw [← ui]
    rintro _ ⟨w,_,rfl⟩
    exact (fw w).1
  have uo : IsOpen U := by
    change IsOpen ((φ ∘ f) '' _)
    rw [image_comp,ui]
    exact φ.isOpen_image_of_subset_source (isOpen_interior.inter no) ps
  have un : U.Nonempty := by
    obtain ⟨z,hz⟩ := kn
    exact ⟨F ⟨z,interior_subset hz⟩,mem_image_of_mem _ hz⟩
  obtain ⟨g,_,_,gb⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    kv kn (isBounded_closedBall.subset inter_subset_left)
  have hc : Nonempty (C ≃ₜ Circle) := by
    have fb : frontier K ⊆ K := by rw [fp]; exact sdiff_subset
    let j : frontier K → ℂ := fun z => F ⟨z.val,fb z.property⟩
    have cj : Continuous j := cF.comp (continuous_subtypeVal.subtype_mk _)
    have ji : Injective j := fun a b eq => Subtype.ext (congrArg (fun z : K => z.val) (iF eq))
    have jr : range j = C := by
      ext z; constructor
      · rintro ⟨w,rfl⟩; exact ⟨⟨w.val,fb w.property⟩,w.property,rfl⟩
      · rintro ⟨w,hw,rfl⟩; exact ⟨⟨w.val,hw⟩,rfl⟩
    let : CompactSpace (frontier K) := isCompact_iff_compactSpace.mp
      (kc.of_isClosed_subset isClosed_frontier (by rw [fp]; exact sdiff_subset))
    let h := (cj.isClosedEmbedding ji).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr jr)
    exact ⟨h.symm.trans ((g.image _).trans (Homeomorph.setCongr gb))⟩
  obtain ⟨h,hl,hu,hc'⟩ := round_planar_region lc uo un ds split hc
  let ψ := φ.transHomeomorph h
  let W := (φ.source ∩ O) ∩ N
  have xo' : x ∈ W := ⟨⟨xs,xo⟩,xn⟩
  have ws : W ⊆ ψ.source := fun y hy => hy.1.1
  have qK : q.val ∈ K := ⟨q.property,mem_closedBall_self rp.le⟩
  have qf : q.val ∈ frontier K := by
    rw [fp,ki]
    exact ⟨qK,fun m => (by simpa only [mem_ball,dist_zero_right,qn,lt_self_iff_false] using m.1)⟩
  have xeq : F ⟨q.val,qK⟩ = φ x := congrArg φ ex
  have xp : ψ x ∈ sphere (0:ℂ) 1 := by
    rw [← hc']
    exact ⟨F ⟨q.val,qK⟩,mem_image_of_mem _ qf,congrArg h xeq⟩
  refine ⟨ψ,W,(φ.open_source.inter oo).inter no,xo',ws,fun _ hy => hy.1.2,
    mem_sphere_zero_iff_norm.mp xp,?_⟩
  intro y hy
  have eq : ψ y ∈ UnitDisk ↔ φ y ∈ L := by
    rw [← hl]
    exact h.injective.mem_set_image
  rw [eq]
  constructor
  · intro yb
    let z := R.e.symm ⟨y,yb⟩
    have ez : (R.e z).val = y := congrArg Subtype.val (R.e.apply_symm_apply _)
    have zn := (inN z).mp (ez.symm ▸ hy.2)
    exact ⟨⟨z.val,z.property,ball_subset_closedBall zn⟩,congrArg φ ez⟩
  · rintro ⟨z,hz⟩
    have e := φ.injOn (fw z).1 hy.1.1 hz
    exact e ▸ (R.e ⟨z.val,z.property.1⟩).property

/-- A small supported shift in the direction of the origin maps every
point of the closed unit disk that it moves strictly into the unit
open disk. -/
theorem plane_inward_bump {p : ℂ} (pn : ‖p‖ = 1) {r : ℝ} (rp : 0 < r) (r1 : r < 1) :
    ∃ h : ℂ ≃ₜ ℂ, (∀ z ∉ ball p r, h z = z) ∧
      (∀ z ∈ ball p r, ‖z‖ ≤ 1 → ‖h z‖ < 1) := by
  let d : Fin 1 → ℂ := fun _ => r • ((-(1/2):ℝ) • p)
  have size : Tent.size d = r / 2 := by
    simp only [Tent.size,Fin.sum_univ_one,d,norm_smul,Real.norm_of_nonneg rp.le,Real.norm_eq_abs,
      pn,mul_one]
    norm_num
    ring
  obtain ⟨h,he⟩ := Tent.invertible (fun _ : Fin 1 => p) (show Tent.size d < r by rw [size]; linarith)
  have hf (z : ℂ) : h z = z - (Tent.tent r p z / 2) • p := by
    rw [he,Tent.plane,Fin.sum_univ_one]
    dsimp only [d]
    rw [inv_smul_smul₀ rp.ne']
    module
  refine ⟨h,?_,?_⟩
  · intro z hz
    rw [hf,Tent.tent,max_eq_right]
    · simp
    · exact sub_nonpos.mpr (not_lt.mp hz)
  · intro z hz zn
    let a := Tent.tent r p z / 2
    have ht : Tent.tent r p z = r - dist z p := max_eq_left (sub_nonneg.mpr (mem_ball.mp hz).le)
    have ap : 0 < a := by dsimp [a]; rw [ht]; linarith [mem_ball.mp hz]
    have a1 : a < 1 := by dsimp [a]; rw [ht]; linarith [dist_nonneg (x := z) (y := p)]
    have vz : ‖z-p‖ < 1 := (dist_eq_norm z p ▸ mem_ball.mp hz).trans r1
    rw [hf,show z - a • p = (1-a) • z + a • (z-p) by module]
    calc
      _ ≤ ‖(1-a) • z‖ + ‖a • (z-p)‖ := norm_add_le _ _
      _ = (1-a) * ‖z‖ + a * ‖z-p‖ := by
        rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr a1.le),Real.norm_of_nonneg ap.le]
      _ < 1 := by
        have le := mul_le_mul_of_nonneg_left zn (sub_nonneg.mpr a1.le)
        have lt := mul_lt_mul_of_pos_left vz ap
        linarith

/-- The local inward move, supported in any prescribed neighborhood
of a disk boundary point. -/
theorem disk_local_inward {S : Type} [TopologicalSpace S] [T2Space S]
    {B O : Set S} (R : DiskRegion B) (oo : IsOpen O) {x : S} (xo : x ∈ O)
    (xf : x ∈ frontier B) (φ : OpenPartialHomeomorph S ℂ) (xs : x ∈ φ.source) :
    ∃ h : S ≃ₜ S, MapsTo h B B ∧ (∀ y ∉ O, h y = y) ∧ h x ∈ interior B ∧
      ∀ y ∈ frontier B, h y = y ∨ h y ∈ interior B := by
  obtain ⟨ψ,W,wo,xw,ws,wO,pn,wb⟩ := disk_round_chart R oo xo xf φ xs
  let p := ψ x
  have pt : p ∈ ψ.target := ψ.map_source (ws xw)
  have px : ψ.symm p = x := ψ.left_inv (ws xw)
  obtain ⟨ρ,hρ,small⟩ := Metric.mem_nhds_iff.mp
    ((ψ.open_target.inter (ψ.isOpen_inter_preimage_symm wo)).mem_nhds
      (show p ∈ ψ.target ∩ (ψ.target ∩ ψ.symm ⁻¹' W) from ⟨pt,pt,by simpa only [mem_preimage,px] using xw⟩))
  let r := min (ρ/2) (1/2)
  have rp : 0 < r := lt_min (by positivity) (by norm_num)
  have rρ : r < ρ := (min_le_left _ _).trans_lt (by linarith)
  have r1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have sc (z : ℂ) (hz : z ∈ closedBall p r) : z ∈ ψ.target ∧ ψ.symm z ∈ W := by
    have m := small (closedBall_subset_ball rρ hz)
    exact ⟨m.1,m.2.2⟩
  obtain ⟨h,hfix,hin⟩ := plane_inward_bump pn rp r1
  obtain ⟨u,on',off⟩ := lift_ball_homeomorphism ψ (fun z hz => (sc z hz).1) h hfix
  have preserve (z : ℂ) (hz : z ∈ closedBall p r) : h z ∈ closedBall p r := by
    by_contra n
    have eq : h z = z := h.injective (hfix (h z) (fun m => n (ball_subset_closedBall m)))
    exact n (eq.symm ▸ hz)
  let V := ψ.symm '' (ball p ρ ∩ ball (0:ℂ) 1)
  have vo : IsOpen V := ψ.symm.isOpen_image_of_subset_source (isOpen_ball.inter isOpen_ball)
    (fun z hz => (small hz.1).1)
  have vb : V ⊆ B := by
    rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
    have m := small hz
    exact (wb _ m.2.2).mpr (by rw [ψ.right_inv m.1]; exact ball_subset_closedBall hz')
  have enter (y : S) (yb : y ∈ B) (ym : y ∈ ψ.symm '' ball p r) : u y ∈ interior B := by
    obtain ⟨z,hz,rfl⟩ := ym
    have zc := ball_subset_closedBall hz
    have normz : ‖z‖ ≤ 1 := by
      have m := (wb _ (sc z zc).2).mp yb
      rw [ψ.right_inv (sc z zc).1,mem_closedBall,dist_zero_right] at m
      exact m
    rw [on' z zc]
    apply interior_maximal vb vo
    exact ⟨h z,⟨closedBall_subset_ball rρ (preserve z zc),
      by simpa only [mem_ball,dist_zero_right] using hin z hz normz⟩,rfl⟩
  have bc : IsCompact B := isCompact_iff_compactSpace.mpr R.e.compactSpace
  have frontierB : frontier B ⊆ B := fun _ hy => by rw [← bc.isClosed.closure_eq]; exact hy.1
  refine ⟨u,?_,?_,enter x (frontierB xf) ⟨p,mem_ball_self rp,px⟩,?_⟩
  · intro y hy
    by_cases m : y ∈ ψ.symm '' ball p r
    · exact interior_subset (enter y hy m)
    · rwa [off y m]
  · intro y hy
    apply off
    rintro ⟨z,hz,rfl⟩
    exact hy (wO (sc z (ball_subset_closedBall hz)).2)
  · intro y hy
    by_cases m : y ∈ ψ.symm '' ball p r
    · exact Or.inr (enter y (frontierB hy) m)
    · exact Or.inl (off y m)

/-- Every embedded disk region in a topological surface admits a
larger embedded closed disk inside any prescribed open neighborhood.
No finite-type or orientability assumption is needed. -/
theorem surface_disk_neighborhood {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {B O : Set S} (R : DiskRegion B) (oo : IsOpen O) (bo : B ⊆ O) :
    ∃ A : Set S, Nonempty (UnitDisk ≃ₜ A) ∧ B ⊆ interior A ∧ A ⊆ O := by
  apply enlarge_disk_of_inward_moves R.e bo
  have bc : IsCompact B := isCompact_iff_compactSpace.mpr R.e.compactSpace
  intro x xf
  have xb : x ∈ B := by rw [← bc.isClosed.closure_eq]; exact xf.1
  let φ := (chartAt Plane x).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph.symm
  exact disk_local_inward R oo (bo xb) xf φ (mem_chart_source Plane x)

/-- Enlarge a disk while controlling its intersection with a protected
set. A prescribed inward homeomorphism handles the points where the
protected set approaches the boundary from the outside. All other
moves are supported off the closed exterior portion of that set. -/
theorem disk_neighborhood_protected {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {B O T : Set S} (R : DiskRegion B) (oo : IsOpen O) (bo : B ⊆ O)
    (h₀ : S ≃ₜ S) (hb₀ : MapsTo h₀ B B) (ho₀ : ∀ y ∉ O, h₀ y = y)
    (safe : ∀ x ∈ frontier B, x ∈ closure (T \ B) → h₀ x ∈ interior B) :
    ∃ (h : S ≃ₜ S) (A : Set S), A = h ⁻¹' B ∧ Nonempty (DiskRegion A) ∧ B ⊆ interior A ∧ A ⊆ O ∧
      (∀ z ∈ T, z ∈ A ↔ h₀ z ∈ B) ∧
      (∀ z ∈ T \ B, z ∈ interior A ↔ h₀ z ∈ interior B) ∧
      (∀ z ∈ T \ B, h z = h₀ z) := by
  let O' := O \ closure (T \ B)
  have op : IsOpen O' := oo.sdiff isClosed_closure
  let K := frontier B \ h₀ ⁻¹' interior B
  have bc : IsCompact B := isCompact_iff_compactSpace.mpr R.e.compactSpace
  have fc : IsCompact (frontier B) := bc.of_isClosed_subset isClosed_frontier
    (fun _ hy => by rw [← bc.isClosed.closure_eq]; exact hy.1)
  have kc : IsCompact K := fc.diff (isOpen_interior.preimage h₀.continuous)
  have ko : K ⊆ O' := by
    intro x hx
    exact ⟨bo (by rw [← bc.isClosed.closure_eq]; exact hx.1.1),fun m => hx.2 (safe x hx.1 m)⟩
  obtain ⟨g,gb,go,gi,gf⟩ := inward_moves_on_compact kc (sdiff_subset : K ⊆ frontier B) (by
    intro x xf xk
    let φ := (chartAt Plane x).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph.symm
    exact disk_local_inward R op (ko xk) xf φ (mem_chart_source Plane x))
  let h := g.trans h₀
  have h₀i : MapsTo h₀ (interior B) (interior B) := by
    intro y hy
    have m : h₀ y ∈ h₀ '' interior B := mem_image_of_mem _ hy
    rw [h₀.image_interior] at m
    exact interior_mono hb₀.image_subset m
  have gI : MapsTo g (interior B) (interior B) := by
    intro y hy
    have m : g y ∈ g '' interior B := mem_image_of_mem _ hy
    rw [g.image_interior] at m
    exact interior_mono gb.image_subset m
  have all : MapsTo h B (interior B) := by
    intro y hy
    by_cases yi : y ∈ interior B
    · exact h₀i (gI yi)
    have yf : y ∈ frontier B := ⟨subset_closure hy,yi⟩
    rcases gf y yf with eq|hi
    · by_cases yk : y ∈ K
      · exact h₀i (gi yk)
      · change h₀ (g y) ∈ interior B
        rw [eq]
        by_contra n
        exact yk ⟨yf,n⟩
    · exact h₀i hi
  let A := h ⁻¹' B
  let e := R.e.trans ((h.symm.image B).trans (Homeomorph.setCongr (by rw [h.image_symm])))
  have ev (z : UnitDisk) : (e z : S) = h.symm (R.e z).val := rfl
  have int (z : UnitDisk) : (e z).val ∈ interior A ↔ ‖z.val‖ < 1 := by
    rw [← h.preimage_interior,mem_preimage,ev,h.apply_symm_apply]
    exact R.interior_eq z
  have outside (z : S) (hz : z ∉ O) : h z = z := by
    change h₀ (g z) = z
    rw [go z (fun m => hz m.1),ho₀ z hz]
  refine ⟨h,A,rfl,⟨⟨e,int⟩⟩,?_,?_,?_,?_,?_⟩
  · rw [← h.preimage_interior]
    exact all
  · intro z hz
    by_contra n
    exact n (bo (by simpa only [A,mem_preimage,outside z n] using hz))
  · intro z zt
    by_cases zb : z ∈ B
    · exact iff_of_true (interior_subset (show z ∈ interior A by rw [← h.preimage_interior]; exact all zb)) (hb₀ zb)
    · have eq : g z = z := go z (fun m => m.2 (subset_closure ⟨zt,zb⟩))
      change h₀ (g z) ∈ B ↔ _
      rw [eq]
  · intro z hz
    rw [← h.preimage_interior,mem_preimage]
    change h₀ (g z) ∈ interior B ↔ _
    rw [go z (fun m => m.2 (subset_closure hz))]
  · intro z hz
    change h₀ (g z) = h₀ z
    rw [go z (fun m => m.2 (subset_closure hz))]

end Surface.Disk
end
