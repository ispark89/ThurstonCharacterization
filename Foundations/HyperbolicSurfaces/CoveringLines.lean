/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.ModelBasics

@[expose] public section
/-! # Unit-speed geodesics under a finite conformal covering

Compose the upstairs universal cover with the given covering. Comparing
the two universal covers by lifts and Schwarz's lemma gives the change
of basepoint and rotation of the upper half-plane. It preserves the
parametrization, so we only need to select the primitive periods. -/

open Set Function Filter Topology
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Surface
open Collar
namespace LiftLines
open Collar.Polar Collar.Holonomy Complex

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Compare a tower of covers to a known universal cover on the same
simply connected space. No general composition theorem is needed. -/
theorem compose {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] {p : E → X} {q : E → Y} {u : Y → X}
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (hu : IsCoveringMap u)
    (z : E) (eq : p z = u (q z)) : IsCoveringMap (u ∘ q) := by
  let c : C(E,X) := ⟨p,hp.continuous⟩
  let d : C(E,X) := ⟨u ∘ q,hu.continuous.comp hq.continuous⟩
  obtain ⟨v,⟨vz,hv⟩,_⟩ := hp.existsUnique_continuousMap_lifts d z z eq
  obtain ⟨w,⟨wz,hw⟩,_⟩ := hu.existsUnique_continuousMap_lifts c z (q z) eq.symm
  obtain ⟨r,⟨rz,hr⟩,_⟩ := hq.existsUnique_continuousMap_lifts w z z wz.symm
  change p ∘ v = u ∘ q at hv
  change u ∘ w = p at hw
  have vr : v ∘ r = id :=
    hp.eq_of_comp_eq (v.continuous.comp r.continuous) continuous_id
      (by rw [← comp_assoc,hv,comp_assoc,hr,hw,comp_id]) z (by simp [rz,vz])
  have wv : w ∘ v = q :=
    hu.eq_of_comp_eq (w.continuous.comp v.continuous) hq.continuous
      (by rw [← comp_assoc,hw,hv]) z (by simp [vz,wz])
  have rv : r ∘ v = id :=
    hq.eq_of_comp_eq (r.continuous.comp v.continuous) continuous_id
      (by rw [← comp_assoc,hr,wv,comp_id]) z (by simp [vz,rz])
  let e : E ≃ₜ E :=
    ⟨⟨v,r,fun x => congrFun rv x,fun x => congrFun vr x⟩,v.continuous,r.continuous⟩
  rw [← hv]
  exact hp.comp_homeomorph e

variable [ChartedSpace ℂ X] [ChartedSpace ℂ Y] {C : Cover X} {D : Cover Y}

theorem centered (C : Cover X) {a : ℂ} (ha : a ∈ halfPlane) :
    IsCoveringMap (disk.domRestrict (C.proj ∘ uncay a)) ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (C.proj ∘ uncay a) disk := by
  have hu : MapsTo (uncay a) disk halfPlane := fun _ h => uncay_upper ha (inside.mp h)
  have hc : MapsTo (cay a) halfPlane disk := fun _ h => inside.mpr (cay_disk ha h)
  have du : DifferentiableOn ℂ (uncay a) disk := by
    have h : ∀ z ∈ disk, 1-z ≠ 0 := fun _ hz => disk_denom (inside.mp hz)
    unfold uncay
    fun_prop (disch := assumption)
  have dc : DifferentiableOn ℂ (cay a) halfPlane := by
    have h : ∀ z ∈ halfPlane, z - conj a ≠ 0 := fun _ hz => away_conj ha hz
    unfold cay
    fun_prop (disch := assumption)
  let e : disk ≃ₜ ↥halfPlane := {
    toFun := fun z => ⟨_,hu z.property⟩
    invFun := fun z => ⟨_,hc z.property⟩
    left_inv := fun z => Subtype.ext (cay_uncay ha (inside.mp z.property))
    right_inv := fun z => Subtype.ext (uncay_cay ha z.property)
    continuous_toFun := du.continuousOn.domRestrict.subtype_mk _
    continuous_invFun := dc.continuousOn.domRestrict.subtype_mk _ }
  exact ⟨C.covering.comp_homeomorph e,C.holomorphic.comp du.mdifferentiableOn hu⟩

variable [IsManifold 𝓘(ℂ) ω X] {u : Y → X}

/-- A covering of hyperbolic surfaces identifies any pair of chosen lifts
of a basepoint by an orientation-preserving isometry. -/
theorem identify (cov : IsCoveringMap u) (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u)
    {a b : ℂ} (ha : a ∈ halfPlane) (hb : b ∈ halfPlane) (eq : C.proj a = u (D.proj b)) :
    ∃ r : ℂ, normSq r = 1 ∧ ∀ z ∈ halfPlane,
      C.proj (changeBase b a r z) = u (D.proj z) := by
  let p := C.proj ∘ uncay a
  let q := D.proj ∘ uncay b
  obtain ⟨cp,hp⟩ := centered C ha
  obtain ⟨cq,hq⟩ := centered D hb
  have h : p 0 = (u ∘ q) 0 := by simpa [p,q,uncay] using eq
  let : ContractibleSpace disk := (convex_ball (0:ℂ) 1).contractibleSpace ⟨0,origin⟩
  let := (show IsOpen disk from Metric.isOpen_ball).locallyPathConnectedSpace
  have cu : IsCoveringMap (disk.domRestrict (u ∘ q)) := compose (q := disk.domRestrict q) (u := u) cp cq cov ⟨0,origin⟩ h
  have d : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (u ∘ q) disk := hol.comp_mdifferentiableOn hq
  obtain ⟨r,v,key⟩ := disk_rotation cp cu hp d h
  refine ⟨r,v,fun z hz => ?_⟩
  have e := key _ (inside.mpr (cay_disk hb hz))
  simp only [q,comp_apply,uncay_cay hb hz] at e
  exact e

def move (l : GeodesicLine) {a b r : ℂ} (ha : a ∈ halfPlane) (hb : b ∈ halfPlane)
    (hr : normSq r = 1) : GeodesicLine where
  point := changeBase a b r ∘ l.point
  continuous := (changeBase_diff ha hr).continuousOn.comp_continuous l.continuous l.upper
  upper := fun t => changeBase_on ha hb hr (l.upper t)
  unitSpeed := fun s t => (changeBase_dist ha hb hr (l.upper s) (l.upper t)).trans (l.unitSpeed s t)

omit [IsManifold 𝓘(ℂ) ω X] in
theorem line_cont (C : Cover X) (l : GeodesicLine) :
    Continuous (C.proj ∘ l.point) :=
  C.covering.continuous.comp (l.continuous.subtype_mk l.upper)

omit [IsManifold 𝓘(ℂ) ω X] in
/-- Local injectivity prevents the positive periods of a line from
tending to zero. The infimum is attained by continuity. -/
theorem close [T2Space X] (C : Cover X) (l : GeodesicLine)
    {a : ℝ} (ha : 0 < a) (pa : Periodic (C.proj ∘ l.point) a) :
    ∃ g : ClosedGeodesic C, g.path = C.proj ∘ l.point := by
  let f := C.proj ∘ l.point
  let L := fun t => (⟨l.point t,l.upper t⟩ : ↥halfPlane)
  have hc : Continuous L := l.continuous.subtype_mk _
  obtain ⟨V,vo,vz,vi⟩ := C.covering.isLocalHomeomorph.isLocallyInjective (L 0)
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp ((vo.preimage hc).mem_nhds (x := 0) vz)
  have bound (r : ℝ) (hr : 0 < r) (pr : Periodic f r) : ε ≤ r := by
    by_contra! lt
    have rv := sub (show r ∈ Metric.ball (0:ℝ) ε by simpa [Real.dist_eq,abs_of_pos hr] using lt)
    have e := vi rv vz (show f r = f 0 from pr.eq)
    exact hr.ne' (l.injective (congrArg Subtype.val e))
  have cf : Continuous f := line_cont C l
  let T := Ici ε ∩ ⋂ x : ℝ, {r : ℝ | f (x+r) = f x}
  have closed : IsClosed T :=
    isClosed_Ici.inter (isClosed_iInter (fun _ => isClosed_eq
      (cf.comp (continuous_const.add continuous_id)) continuous_const))
  have good (r : ℝ) (hr : 0 < r) (pr : Periodic f r) : r ∈ T :=
    ⟨bound r hr pr,mem_iInter.mpr (fun x => pr x)⟩
  have low : BddBelow T := ⟨ε,fun _ h => h.1⟩
  have mem := closed.csInf_mem ⟨a,good a ha pa⟩ low
  have ht : 0 < sInf T := he.trans_le mem.1
  have per : Periodic f (sInf T) := fun x => mem_iInter.mp mem.2 x
  exact ⟨⟨l,sInf T,ht,per,fun r hr pr => csInf_le low (good r hr pr)⟩,rfl⟩

section
omit [ChartedSpace ℂ X] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω X]

theorem translate {v : ℝ → Y} (cov : IsCoveringMap u)
    (cv : Continuous v) {d : ℝ} (per : Periodic (u ∘ v) d)
    {s : ℝ} (eq : v (s+d) = v s) : Periodic v d :=
  congrFun (cov.eq_of_comp_eq (cv.comp (continuous_id.add continuous_const)) cv
    (funext per) s eq)

theorem repeat_lift {v : ℝ → Y} (cov : IsCoveringMap u)
    (cv : Continuous v) (fin : ∀ x, (u ⁻¹' {x}).Finite)
    {a : ℝ} (ha : 0 < a) (per : Periodic (u ∘ v) a) :
    ∃ b : ℝ, 0 < b ∧ Periodic v b := by
  let I := u ⁻¹' {u (v 0)}
  let : Finite ↥I := (fin _).to_subtype
  let F : ℕ → ↥I := fun n => ⟨v (n • a),per.nsmul_eq n⟩
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite F
  wlog lt : i < j generalizing i j
  · exact this j i ne.symm eq.symm (by omega)
  refine ⟨(j-i) • a,smul_pos (Nat.sub_pos_of_lt lt) ha,translate cov cv
    (per.nsmul (j-i)) (s := i • a) ?_⟩
  rw [← add_smul, Nat.add_sub_of_le lt.le]
  exact congrArg Subtype.val eq.symm

omit [TopologicalSpace X] in
theorem shift {f : ℝ → X} {a : ℝ} (ha : 0 < a)
    (pa : Periodic f a) (simple : InjOn f (Ico 0 a)) {s t : ℝ}
    (eq : f s = f t) : Periodic f (s-t) := by
  obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ico ha s 0
  obtain ⟨j,hj,_⟩ := existsUnique_sub_zsmul_mem_Ico ha t 0
  rw [zero_add] at hi hj
  have e := simple hi hj ((pa.sub_zsmul_eq i).trans (eq.trans (pa.sub_zsmul_eq j).symm))
  rw [show s-t = (i-j) • a by rw [sub_smul];linarith]
  exact pa.zsmul _

end

/-- The projection of a closed geodesic is closed at unit speed.
Its primitive period may be shorter. -/
theorem project [T2Space X] (C : Cover X)
    (cov : IsCoveringMap u) (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u)
    (h : ClosedGeodesic D) : ∃ g : ClosedGeodesic C, ∀ t, u (h.path t) = g.path t := by
  let b := h.liftLine.point 0
  obtain ⟨a,ha,eq⟩ := C.onto (u (D.proj b))
  obtain ⟨r,hr,e⟩ := identify cov hol ha (h.liftLine.upper 0) eq
  let l := move h.liftLine (h.liftLine.upper 0) ha hr
  have path : C.proj ∘ l.point = u ∘ h.path := funext (fun t => e _ (h.liftLine.upper t))
  obtain ⟨g,hg⟩ := close C l h.pos (by rw [path]; exact h.periodic.comp u)
  exact ⟨g,congrFun (hg.trans path).symm⟩

/-- A lift of a simple geodesic through any prescribed fiber point
closes by finiteness of the fiber. Any self-intersection would
contradict either simplicity downstairs or uniqueness of the lift. -/
theorem lift [T2Space Y] (D : Cover Y)
    (cov : IsCoveringMap u) (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u)
    (fin : ∀ x, (u ⁻¹' {x}).Finite) (g : ClosedGeodesic C) (sg : g.Simple)
    (y : Y) (hy : u y = g.path 0) :
    ∃ h : ClosedGeodesic D, h.Simple ∧ h.path 0 = y ∧ ∀ t, u (h.path t) = g.path t := by
  let a := g.liftLine.point 0
  have ha : a ∈ halfPlane := g.liftLine.upper 0
  obtain ⟨b,hb,eq⟩ := D.onto y
  have base : C.proj a = u (D.proj b) := by rw [eq,hy]; rfl
  obtain ⟨r,hr,e⟩ := identify cov hol ha hb base
  have hc : normSq (conj r) = 1 := by rw [normSq_conj,hr]
  let l := move g.liftLine ha hb hc
  have start : D.proj (l.point 0) = y := by
    change D.proj (changeBase a b _ a) = y
    simpa [changeBase,cay,uncay] using eq
  have path : u ∘ (D.proj ∘ l.point) = g.path := by
    have inv := changeBase_inv ha hb hc
    rw [starRingEnd_self_apply] at inv
    funext t
    exact (e _ (l.upper t)).symm.trans (congrArg C.proj (inv (g.liftLine.upper t)))
  obtain ⟨d,hd,pd⟩ := repeat_lift cov (line_cont D l) fin g.pos (by rw [path]; exact g.periodic)
  obtain ⟨h,ph⟩ := close D l hd pd
  have proj : u ∘ h.path = g.path := by rw [ph,path]
  refine ⟨h,h.simple_of_noCrossing ?_,by rw [ph];exact start,congrFun proj⟩
  rintro ⟨s,t,he,⟨z,ne⟩,_⟩
  have pt : Periodic (u ∘ h.path) (s-t) := by
    rw [proj]
    apply shift (f := g.path) g.pos g.periodic sg
    rw [← proj,comp_apply,comp_apply,he]
  have pi := translate cov (show Continuous h.path from line_cont _ _) pt
    (s := t) (by rwa [add_sub_cancel])
  exact ne (by simpa only [show t+z+(s-t) = s+z by ring] using pi (t+z))

omit [IsManifold 𝓘(ℂ) ω X] in
/-- Two lifts over the same embedded circle with intersecting traces
differ by a translation in the parameter. -/
theorem coincide (cov : IsCoveringMap u)
    (g : ClosedGeodesic C) (sg : g.Simple) (h k : ClosedGeodesic D)
    (ph : ∀ t, u (h.path t) = g.path t) (pk : ∀ t, u (k.path t) = g.path t)
    {s t : ℝ} (eq : h.path s = k.path t) : h.trace = k.trace := by
  have per : Periodic g.path (s-t) :=
    shift (f := g.path) g.pos g.periodic sg (by rw [← ph,← pk,eq])
  have c : Continuous h.path := line_cont _ _
  have e : h.path ∘ (fun x => x + (s-t)) = k.path := by
    apply cov.eq_of_comp_eq (c.comp (continuous_id.add continuous_const)) (show Continuous k.path from line_cont _ _) _ t
    · simpa [comp_apply] using eq
    · funext z
      exact (ph _).trans ((per z).trans (pk z).symm)
  ext y
  change y ∈ range h.path ↔ y ∈ range k.path
  rw [← e]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x - (s-t), congrArg h.path (sub_add_cancel x _)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩

/-- All lifts are closed, and their distinct traces are disjoint.
One finite fiber thus exhibits each trace as a connected component. -/
theorem component [T2Space Y] {S : Type} [TopologicalSpace S] [T2Space S]
    (cov : IsCoveringMap u) (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u)
    (fin : ∀ x, (u ⁻¹' {x}).Finite) (g : ClosedGeodesic C) (sg : g.Simple)
    (h : ClosedGeodesic D) (ph : ∀ t, u (h.path t) = g.path t)
    (m : Y → S) (cm : Continuous m) (im : Injective m) :
    m '' h.trace = connectedComponentIn (m '' (u ⁻¹' g.trace)) (m (h.path 0)) := by
  let I := ↥(u ⁻¹' {g.path 0})
  let : Finite I := (fin _).to_subtype
  choose K _simple start proj using
    fun i : I => lift D cov hol fin g sg i.val (show u i.val = g.path 0 from i.property)
  let E := m '' (u ⁻¹' g.trace)
  have all : E ⊆ ⋃ i, m '' (K i).trace := by
    rintro _ ⟨y,⟨t,ht⟩,rfl⟩
    let c : C(ℝ,X) := ⟨g.path,line_cont _ _⟩
    obtain ⟨L,⟨st,p⟩,_⟩ := cov.existsUnique_continuousMap_lifts c t y ht.symm
    let i : I := ⟨L 0,congrFun p 0⟩
    have eq : (K i).path = L := cov.eq_of_comp_eq (line_cont _ _) L.continuous
      ((funext (proj i)).trans p.symm) 0 (start i)
    exact mem_iUnion.mpr ⟨i,y,⟨t,by rw [eq];exact st⟩,rfl⟩
  have closed (k : ClosedGeodesic D) : IsClosed (m '' k.trace) := by
    have compact : IsCompact k.trace := by
      change IsCompact (range (D.proj ∘ k.liftLine.point))
      rw [← k.periodic.image_Icc k.pos 0]
      exact isCompact_Icc.image (line_cont _ _)
    exact (compact.image cm).isClosed
  let J := {i : I | (K i).trace ≠ h.trace}
  let V := ⋃ i ∈ J, m '' (K i).trace
  have vc : IsClosed V := (Set.toFinite J).isClosed_biUnion (fun i _ => closed (K i))
  let x := m (h.path 0)
  have sub : connectedComponentIn E x ⊆ m '' h.trace ∪ V := by
    intro y hy
    obtain ⟨i,yi⟩ := mem_iUnion.mp (all (connectedComponentIn_subset E x hy))
    by_cases e : (K i).trace = h.trace
    · exact Or.inl (e ▸ yi)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i,e,yi⟩)
  have pc : IsPreconnected (m '' h.trace) :=
    (isPreconnected_range (show Continuous h.path from line_cont _ _)).image m cm.continuousOn
  have xm : x ∈ m '' h.trace := ⟨_,⟨0,rfl⟩,rfl⟩
  have inside : m '' h.trace ⊆ E := by
    apply Set.image_mono
    rintro _ ⟨t,rfl⟩
    exact ⟨t,(ph t).symm⟩
  refine Set.Subset.antisymm (pc.subset_connectedComponentIn xm inside) ?_
  intro y hy
  by_contra bad
  obtain ⟨z,_,zh,zv⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
    _ _ (closed h) vc sub ⟨x,mem_connectedComponentIn (inside xm),xm⟩ ⟨y,hy,(sub hy).resolve_left bad⟩
  obtain ⟨i,ij,zi⟩ := mem_iUnion₂.mp zv
  obtain ⟨_,⟨s,rfl⟩,rfl⟩ := zi
  obtain ⟨_,⟨t,rfl⟩,eq⟩ := zh
  exact ij (coincide cov g sg (K i) h (proj i) ph (im eq.symm))

end LiftLines

open Surface Thurston

namespace GeodesicModel

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

attribute [local instance] GeodesicModel.topology GeodesicModel.hausdorff
  GeodesicModel.charted GeodesicModel.analytic

/-- The marked square of a holomorphic unbranched finite covering
induces unit-speed lift and projection on complete closed geodesics. -/
theorem compatible_of_cover (f : S → S) {x : TeichmullerSpace S P}
    {y : TeichmullerSpace S (f ⁻¹' P)} (A : GeodesicModel x) (B : GeodesicModel y)
    (u : B.X → A.X) (cov : IsCoveringMapOn f Pᶜ)
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u) (fin : ∀ z, (f ⁻¹' {z}).Finite)
    (comm : ∀ z, A.coord (u z) = f (B.coord z)) : A.Compatible f B := by
  have inj : Injective A.coord := Subtype.val_injective.comp A.mark.injective
  have inj' : Injective B.coord := Subtype.val_injective.comp B.mark.injective
  have cu : IsCoveringMap u := by
    have e : u = A.mark.symm ∘ ((Pᶜ).restrictPreimage f ∘ B.mark) := by
      funext z
      exact A.mark.eq_symm_apply.mpr (Subtype.ext (comm z))
    rw [e]
    exact (cov.isCoveringMap_restrictPreimage.comp_homeomorph B.mark).homeomorph_comp A.mark.symm
  have fu (a : A.X) : (u ⁻¹' {a}).Finite := by
    refine ((fin (A.coord a)).preimage inj'.injOn).subset ?_
    intro z hz
    exact (comm z).symm.trans (congrArg A.coord (show u z = a from hz))
  constructor
  · intro g sg z hz
    have nz : z ∈ (f ⁻¹' P)ᶜ := fun h => (A.mark (g.path 0)).property
      (show A.coord (g.path 0) ∈ P from hz ▸ (show f z ∈ P from h))
    obtain ⟨v,hv⟩ := B.mark.surjective ⟨z,nz⟩
    have ev : B.coord v = z := congrArg Subtype.val hv
    have uv : u v = g.path 0 := inj (by rw [comm,ev,hz])
    obtain ⟨h,sh,st,ph⟩ := LiftLines.lift B.cover cu hol fu g sg v uv
    have pre : B.coord '' (u ⁻¹' g.trace) = f ⁻¹' A.curve g := by
      ext w
      constructor
      · rintro ⟨b,hb,rfl⟩
        exact ⟨_,hb,comm b⟩
      · rintro ⟨a,ha,eq⟩
        have nw : w ∈ (f ⁻¹' P)ᶜ := fun h => (A.mark a).property
          (show A.coord a ∈ P from eq.symm ▸ (show f w ∈ P from h))
        obtain ⟨b,hb⟩ := B.mark.surjective ⟨w,nw⟩
        have eb : B.coord b = w := congrArg Subtype.val hb
        have ub : u b = a := inj (by rw [comm,eb,eq])
        exact ⟨b,show u b ∈ g.trace by rwa [ub],eb⟩
    refine ⟨h,sh,by rw [st,ev],?_,fun t =>
      (comm _).symm.trans (congrArg A.coord (ph t))⟩
    have hc : Continuous B.coord := continuous_subtypeVal.comp B.mark.continuous
    have component := LiftLines.component cu hol fu g sg h ph B.coord hc inj'
    rw [pre,st,ev] at component
    exact component
  · intro h _
    obtain ⟨g,e⟩ := LiftLines.project A.cover cu hol h
    exact ⟨g,fun t => (comm _).symm.trans (congrArg A.coord (e t))⟩

end GeodesicModel
end Surface
end
