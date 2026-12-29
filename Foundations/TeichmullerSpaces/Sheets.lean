/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Periods
public import Foundations.TeichmullerSpaces.Nonexpansion
public import Foundations.HyperbolicSurfaces.Collar.Cylinder

@[expose] public section
/-! # Lifting a finite annulus through a holomorphic covering -/
open Surface Thurston Thurston.Sphere Set Filter Topology
open scoped Thurston.Sphere OnePoint Manifold
noncomputable section
namespace Surface
open SphereQuadratic
namespace Sheets

variable {P Q : Set Y} {f : Y → Y} {A : Cylinder P} {B D : Cylinder Q}

theorem real_in (A : Cylinder P) (x : ℝ) : ↑x ∈ strip A.h := by
  simpa [strip] using half_pos A.hpos

theorem move (A : Cylinder P) {z : ℂ} (hz : z ∈ strip A.h) (k : ℤ) :
    z + k*(A.c:ℂ) ∈ strip A.h := by simpa [strip] using hz

theorem period (A : Cylinder P) {z : ℂ} (hz : z ∈ strip A.h) (k : ℤ) :
    A.g (z+k*(A.c:ℂ)) = A.g z :=
  (A.embedded _ (move A hz k) _ hz).mpr ⟨k,rfl⟩

theorem same_lift (cov : IsCoveringMapOn f Pᶜ)
    {g h : ℂ → Y} (cg : ContinuousOn g (strip A.h)) (ch : ContinuousOn h (strip A.h))
    (eg : ∀ z ∈ strip A.h, f (g z) = A.g z) (eh : ∀ z ∈ strip A.h, f (h z) = A.g z)
    {x : ℂ} (hx : x ∈ strip A.h) (e : g x = h x) :
    ∀ z ∈ strip A.h, g z = h z := by
  let : ContractibleSpace (strip A.h) := (Collar.Strip.convex A.h).contractibleSpace ⟨x,hx⟩
  let : LocallyPathConnectedSpace (strip A.h) := (Collar.Strip.isOpen A.h).locallyPathConnectedSpace
  let u : ContinuousMap (strip A.h) Y := ⟨_,A.hol.continuousOn.domRestrict⟩
  obtain ⟨v,_,uniq⟩ := cov.existsUnique_continuousMap_lifts u
    (a₀ := ⟨x,hx⟩) (e₀ := h x) (eh x hx) (fun z => A.avoids z z.property)
  have h1 := uniq ⟨_,cg.domRestrict⟩ ⟨e,funext fun z => eg z z.property⟩
  have h2 := uniq ⟨_,ch.domRestrict⟩ ⟨rfl,funext fun z => eh z z.property⟩
  exact fun z hz => DFunLike.congr_fun (h1.trans h2.symm) ⟨z,hz⟩

theorem moved_lift (cov : IsCoveringMapOn f Pᶜ)
    {g h : ℂ → Y} (cg : ContinuousOn g (strip A.h)) (ch : ContinuousOn h (strip A.h))
    (eg : ∀ z ∈ strip A.h, f (g z) = A.g z) (eh : ∀ z ∈ strip A.h, f (h z) = A.g z)
    (k : ℤ) (x : ℂ) (hx : x ∈ strip A.h) (e : g (x+k*(A.c:ℂ)) = h x) :
    ∀ z ∈ strip A.h, g (z+k*(A.c:ℂ)) = h z := by
  refine same_lift (A := A) cov (g := fun z => g (z+k*(A.c:ℂ))) ?_ ch ?_ eh hx e
  · exact cg.comp (continuous_id.add continuous_const).continuousOn (fun _ hz => move A hz k)
  · intro z hz
    rw [eg _ (move A hz k),period A hz]

def Above (f : Y → Y) (A : Cylinder P) (B : Cylinder Q) : Prop :=
  B.h = A.h ∧ ∀ z ∈ strip A.h, f (B.g z) = A.g z

theorem Above.cont (h : Above f A B) : ContinuousOn B.g (strip A.h) := by
  rw [← h.1]
  exact B.hol.continuousOn

theorem Above.sub (h : Above f A B) : B.core ⊆ f ⁻¹' A.core := by
  rintro _ ⟨s,rfl⟩
  exact ⟨s,(h.2 s (real_in A s)).symm⟩

theorem Above.eq (cov : IsCoveringMapOn f Pᶜ) (u : Above f A B) (v : Above f A D)
    (ne : (B.region ∩ D.region).Nonempty) : B.core = D.core := by
  suffices ∀ E F : Cylinder Q, Above f A E → Above f A F →
      (E.region ∩ F.region).Nonempty → F.core ⊆ E.core by
    exact Subset.antisymm (this _ _ v u (by rwa [inter_comm])) (this _ _ u v ne)
  rintro E F ue uf ⟨_,⟨z,hz,rfl⟩,⟨w,hw,e⟩⟩
  rw [ue.1] at hz
  rw [uf.1] at hw
  have same : A.g z = A.g w := by rw [← ue.2 z hz,← uf.2 w hw,e]
  obtain ⟨k,rfl⟩ := (A.embedded z hz w hw).mp same
  have he := moved_lift cov ue.cont uf.cont ue.2 uf.2 k w hw e.symm
  rintro _ ⟨t,rfl⟩
  exact ⟨t+(k:ℝ)*A.c, by simpa only [Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_intCast] using he _ (real_in A t)⟩

theorem core_in (A : Cylinder P) : A.core ⊆ A.region := by
  rintro _ ⟨s,rfl⟩
  exact ⟨s,real_in A s,rfl⟩

theorem path_cont (A : Cylinder P) : Continuous (fun s : ℝ => A.g s) :=
  A.hol.continuousOn.comp_continuous Complex.continuous_ofReal (real_in A)

theorem path_period (A : Cylinder P) (s : ℝ) :
    Function.Periodic (fun t : ℝ => A.g (t+s:ℝ)) A.c := by
  intro t
  dsimp only
  rw [add_right_comm]
  simpa using period A (real_in A (t+s)) 1

theorem path_simple (A : Cylinder P) (s : ℝ) :
    InjOn (fun t : ℝ => A.g (t+s:ℝ)) (Ico 0 A.c) := by
  intro x hx y hy e
  obtain ⟨k,hk⟩ := (A.embedded _ (real_in A (x+s)) _ (real_in A (y+s))).mp e
  have eq : x = y + k • A.c := by
    rw [zsmul_eq_mul]
    have h := congrArg Complex.re hk
    simp at h
    linarith
  obtain ⟨m,_,uniq⟩ := existsUnique_sub_zsmul_mem_Ico A.cpos x 0
  have hm : k = m := uniq _ (by simpa [eq] using hy)
  have h0 : 0 = m := uniq _ (by simpa using hx)
  simpa [hm.trans h0.symm] using eq

theorem shift_range (A : Cylinder P) (s : ℝ) :
    Set.range (fun t : ℝ => A.g (t+s:ℝ)) = A.core := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t+s,rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t-s,by simp⟩

theorem Above.count (h : Above f A B) (y : Y) (hy : y ∈ A.core) :
    B.c = ((B.core ∩ f ⁻¹' {y}).ncard : ℝ) * A.c := by
  obtain ⟨s,rfl⟩ := hy
  have b := period_by_fiber f A.cpos B.cpos (path_period A s) (path_period B s)
    (path_simple A s) (path_simple B s) (fun t => h.2 _ (real_in A (t+s)))
  rwa [shift_range,zero_add] at b

theorem closed (A : Cylinder P) : IsClosed A.core := by
  have eq : A.core = (fun t : ℝ => A.g t) '' Icc 0 A.c := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t,rfl⟩
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico A.cpos t 0
    rw [zero_add] at hk
    exact ⟨_,Ico_subset_Icc_self hk,by simpa using (path_period A 0).sub_zsmul_eq k (x := t)⟩
  rw [eq]
  exact (isCompact_Icc.image (path_cont A)).isClosed

/-- Every continuous lift of a conformal cylinder through an unbranched
holomorphic cover is holomorphic. Local injectivity of the covering in
charts gives the nonvanishing derivative needed for a local inverse. -/
theorem lift_hol {P : Set Y} {A : Cylinder P} {f : Y → Y}
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (cov : IsCoveringMapOn f Pᶜ) {g : ℂ → Y}
    (cg : ContinuousOn g (strip A.h)) (eq : ∀ z ∈ strip A.h, f (g z) = A.g z) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (strip A.h) := by
  intro z hz
  have op : IsOpen (strip A.h) := isOpen_lt Complex.continuous_im.abs continuous_const
  have nz := op.mem_nhds hz
  have c := cg.continuousAt nz
  let a := chartAt ℂ (g z)
  let b := chartAt ℂ (f (g z))
  have az : g z ∈ a.source := mem_chart_source _ _
  have bz : f (g z) ∈ b.source := mem_chart_source _ _
  have reg : g z ∈ f ⁻¹' Pᶜ := by
    rw [mem_preimage,eq _ hz]
    exact A.avoids _ hz
  obtain ⟨e,he,ef⟩ := cov.isLocalHomeomorphOn _ reg
  have localInj : InjOn f e.source := by rw [ef]; exact e.injOn
  let F := b ∘ f ∘ a.symm
  have an : AnalyticAt ℂ F (a (g z)) := analyticInCharts
    (p := g z) (q := f (g z)) hol az bz
  have t : Tendsto a.symm (𝓝 (a (g z))) (𝓝 (g z)) := by
    simpa only [a.left_inv az] using (a.continuousAt_symm (a.map_source az)).tendsto
  have df : deriv F (a (g z)) ≠ 0 := by
    apply SphereQuadratic.derivative_of_injective an (inter_mem
      (a.open_target.mem_nhds (a.map_source az))
      (inter_mem (t (e.open_source.mem_nhds he))
        (((hol _).continuousAt.tendsto.comp t) (b.open_source.mem_nhds bz))))
    rintro x ⟨hx,ux,vx⟩ y ⟨hy,uy,vy⟩ h
    exact a.symm.injOn hx hy (localInj ux uy (b.injOn vx vy h))
  let d := an.hasStrictDerivAt
  let L := HasStrictDerivAt.localInverse _ _ _ d df
  have dl : DifferentiableAt ℂ L (b (A.g z)) := by
    have dl' : DifferentiableAt ℂ L (F (a (g z))) :=
      (d.to_localInverse df).hasDerivAt.differentiableAt
    simpa only [F,Function.comp_apply,a.left_inv az,eq _ hz] using dl'
  have inv : ∀ᶠ w in 𝓝 (a (g z)), L (F w) = w := d.eventually_left_inverse df
  have nice : DifferentiableAt ℂ (a ∘ g) z := by
    have ag := Collar.analytic_at_chart op A.hol hz (f (g z)) (by rw [← eq z hz]; exact bz)
    apply (dl.comp z ag.differentiableAt).congr_of_eventuallyEq
    filter_upwards [nz,c.eventually (a.open_source.mem_nhds az),
      ((a.continuousAt az).comp c).eventually inv] with w hw ha hi
    simpa only [F,Function.comp_apply,a.left_inv ha,eq _ hw] using hi.symm
  exact ((inCharts (f := g) (p := z) (q := g z)
    (mem_chart_source _ _) az).mpr ⟨c,nice⟩).mdifferentiableWithinAt


/-- The periods of any lift through a finite map form a nonzero subgroup
of the period group of the original cylinder. -/
theorem periods {P : Set Y} (A : Cylinder P) (f : Y → Y) (finite : ∀ y, (f ⁻¹' {y}).Finite)
    (g : ℂ → Y) (eq : ∀ z ∈ strip A.h, f (g z) = A.g z)
    (propagate : ∀ (k : ℤ) (w : ℂ), w ∈ strip A.h → g (w + k*(A.c:ℂ)) = g w →
      ∀ z ∈ strip A.h, g (z + k*(A.c:ℂ)) = g z) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ strip A.h, ∀ w ∈ strip A.h,
      g z = g w ↔ ∃ k : ℤ, z = w + (k:ℂ) * (d:ℂ) := by
  have shift (k : ℤ) {z : ℂ} (hz : z ∈ strip A.h) :
      z + k*(A.c:ℂ) ∈ strip A.h := by
    simpa [strip] using hz
  let L : AddSubgroup ℤ := {
    carrier := {k | ∀ z ∈ strip A.h, g (z + (k:ℂ)*(A.c:ℂ)) = g z}
    zero_mem' := by intro z _; simp
    add_mem' := by
      intro i j hi hj z hz
      rw [Int.cast_add,add_mul,← add_assoc,hj _ (shift i hz),hi _ hz]
    neg_mem' := by
      intro i hi z hz
      have h := hi _ (shift (-i) hz)
      rw [Int.cast_neg,neg_mul,add_assoc,neg_add_cancel,add_zero] at h
      simpa using h.symm }
  have h0 : (0:ℂ) ∈ strip A.h := by simpa [strip] using half_pos A.hpos
  let := (finite (A.g 0)).to_subtype
  let F : ℤ → ↥(f ⁻¹' {A.g 0}) := fun k =>
    ⟨g (0 + k*(A.c:ℂ)), by
      change f (g _) = A.g 0
      rw [eq _ (shift k h0)]
      exact (A.embedded _ (shift k h0) _ h0).mpr ⟨k,rfl⟩⟩
  obtain ⟨i,j,ne,h⟩ := Finite.exists_ne_map_eq_of_infinite F
  have step : i-j ∈ L := by
    refine propagate _ _ (shift j h0) ?_
    rw [show 0 + j*(A.c:ℂ) + ((i-j:ℤ):ℂ)*A.c = 0 + i*(A.c:ℂ) by
      rw [Int.cast_sub]; ring]
    exact congrArg Subtype.val h
  obtain ⟨l,hl⟩ := (L.isAddCyclic_iff_exists_zmultiples_eq).mp inferInstance
  have ll := (Int.zmultiples_natAbs l).trans hl
  have lp : 0 < l.natAbs := by
    apply Int.natAbs_pos.mpr
    intro zl
    rw [← hl,Int.mem_zmultiples_iff,zl,zero_dvd_iff] at step
    exact ne (sub_eq_zero.mp step)
  refine ⟨l.natAbs * A.c, mul_pos (by exact_mod_cast lp) A.cpos, ?_⟩
  intro z hz w hw
  constructor
  · intro e
    obtain ⟨k,hk⟩ := (A.embedded z hz w hw).mp
      ((eq z hz).symm.trans ((congrArg f e).trans (eq _ hw)))
    have kL : k ∈ L := propagate k w hw (hk ▸ e)
    rw [← ll,Int.mem_zmultiples_iff] at kL
    obtain ⟨r,rfl⟩ := kL
    exact ⟨r,by rw [hk]; rw [Int.cast_mul, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]; ring⟩
  · rintro ⟨k,e⟩
    have h : (l.natAbs:ℤ) * k ∈ L := by
      rw [← ll,Int.mem_zmultiples_iff]
      exact dvd_mul_right _ _
    rw [show z = w + (((l.natAbs:ℤ)*k:ℤ):ℂ)*A.c by rw [e]; rw [Int.cast_mul, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]; ring]
    exact h w hw


/-- Lift the strip through a specified point of the inverse image of
the core. Its real period is selected by the subgroup of returning lifts. -/
theorem cylinder_through (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (finite : ∀ y, (f ⁻¹' {y}).Finite) (cov : IsCoveringMapOn f Pᶜ)
    (marks : MapsTo f Q P) {x : Y} (hx : x ∈ f ⁻¹' A.core) :
    ∃ B : Cylinder Q, Above f A B ∧ x ∈ B.core := by
  classical
  obtain ⟨t,he⟩ := hx
  let : ContractibleSpace (strip A.h) :=
    (Collar.Strip.convex A.h).contractibleSpace ⟨_,real_in A t⟩
  let : LocallyPathConnectedSpace (strip A.h) := (Collar.Strip.isOpen A.h).locallyPathConnectedSpace
  let u : ContinuousMap (strip A.h) Y := ⟨_,A.hol.continuousOn.domRestrict⟩
  obtain ⟨v,⟨st,hv⟩,_⟩ := cov.existsUnique_continuousMap_lifts u
    (a₀ := ⟨_,real_in A t⟩) (e₀ := x) he.symm (fun z => A.avoids z z.property)
  let g := fun z : ℂ => if hz : z ∈ strip A.h then v ⟨z,hz⟩ else x
  have val (z) (hz : z ∈ strip A.h) : g z = v ⟨z,hz⟩ := dite_eq_left hz
  have cg : ContinuousOn g (strip A.h) := by
    exact continuousOn_iff_continuous_domRestrict.mpr (v.continuous.congr fun z =>
      (val z z.property).symm)
  have eq (z) (hz : z ∈ strip A.h) : f (g z) = A.g z := by
    rw [val z hz]
    exact congrFun hv _
  obtain ⟨d,hd,emb⟩ := periods A f finite g eq (moved_lift cov cg cg eq eq)
  let B : Cylinder Q := {
    g := g
    h := A.h
    c := d
    hpos := A.hpos
    cpos := hd
    hol := lift_hol hol cov cg eq
    avoids := by
      intro z hz h
      have bad := marks h
      rw [eq z hz] at bad
      exact A.avoids _ hz bad
    embedded := emb }
  exact ⟨B,⟨rfl,eq⟩,t,(val _ (real_in A t)).trans st⟩

/-- Every core meets the finite fiber over the initial point. Two lifted
cores that meet agree, so all but one form a closed union. -/
theorem component (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (finite : ∀ y, (f ⁻¹' {y}).Finite) (cov : IsCoveringMapOn f Pᶜ)
    (marks : MapsTo f Q P) {x : Y} (hx : x ∈ f ⁻¹' A.core) :
    ∃ B : Cylinder Q, Above f A B ∧ B.core = connectedComponentIn (f ⁻¹' A.core) x := by
  classical
  obtain ⟨B,b,xb⟩ := cylinder_through hol finite cov marks hx
  let I := ↥(f ⁻¹' {A.g 0})
  let : Finite I := (finite _).to_subtype
  have hit (i : I) : i.val ∈ f ⁻¹' A.core :=
    ⟨0,by simpa using (show f i.val = A.g 0 from i.property).symm⟩
  choose L data mem using (fun i : I => cylinder_through hol finite cov marks (hit i))
  have all : f ⁻¹' A.core ⊆ ⋃ i, (L i).core := by
    intro y hy
    obtain ⟨D,d,yd⟩ := cylinder_through hol finite cov marks hy
    let i : I := ⟨D.g (0:ℝ),by simpa using d.2 _ (real_in A 0)⟩
    have id : i.val ∈ D.core := ⟨0,rfl⟩
    have same := Above.eq cov (data i) d ⟨i.val,core_in _ (mem i),core_in _ id⟩
    exact mem_iUnion.mpr ⟨i,same.symm ▸ yd⟩
  let J := {i : I | (L i).core ≠ B.core}
  let V := ⋃ i ∈ J, (L i).core
  have vc : IsClosed V := (Set.toFinite J).isClosed_biUnion (fun i _ => closed _)
  have sub : connectedComponentIn (f ⁻¹' A.core) x ⊆ B.core ∪ V := by
    intro y hy
    obtain ⟨i,yi⟩ := mem_iUnion.mp (all (connectedComponentIn_subset _ _ hy))
    by_cases h : (L i).core = B.core
    · exact Or.inl (h ▸ yi)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i,h,yi⟩)
  refine ⟨B,b,Subset.antisymm ((isPreconnected_range (path_cont B)).subset_connectedComponentIn
    xb b.sub) ?_⟩
  intro y hy
  by_contra bad
  obtain ⟨z,_,zb,zv⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
    _ _ (closed B) vc sub ⟨x,mem_connectedComponentIn hx,xb⟩ ⟨y,hy,(sub hy).resolve_left bad⟩
  obtain ⟨i,ij,zi⟩ := mem_iUnion₂.mp zv
  exact ij (Above.eq cov (data i) b ⟨z,core_in _ zi,core_in _ zb⟩)

end Sheets

open Sheets in
/-- The annulus covering theorem. An inverse image of the central circle
picks out one component of the preimage of the annulus. Distinct components
over the same central circle give disjoint open cylinders. Use translation
by the sheet number times the original period in the lifted strip. -/
theorem External.annulus_sheets_between {P Q : Set Y} (f : Y → Y)
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (finite : ∀ y, (f ⁻¹' {y}).Finite)
    (cov : IsCoveringMapOn f Pᶜ) (marks : MapsTo f Q P) (sur : Function.Surjective f) (A : Cylinder P) :
    let component := fun D : Set Y => ∃ x ∈ f ⁻¹' A.core, connectedComponentIn (f ⁻¹' A.core) x = D
    ∃ L : Set Y → Cylinder Q,
      (∀ D, component D →
        (L D).core = D ∧ (L D).h = A.h ∧
        (∀ y ∈ A.core, (L D).c = ((D ∩ f ⁻¹' {y}).ncard : ℝ) * A.c) ∧
        ∀ z ∈ strip (L D).h, f ((L D).g z) = A.g z) ∧
      ∀ D E, component D → component E → D ≠ E → Disjoint (L D).region (L E).region := by
  classical
  intro comp
  obtain ⟨x,hx⟩ := sur (A.g (0:ℝ))
  have xcore : x ∈ f ⁻¹' A.core := ⟨0, by simpa using hx.symm⟩
  obtain ⟨fallback,_,_⟩ := Sheets.cylinder_through hol finite cov marks xcore
  have all (D : Set Y) : ∃ B : Cylinder Q, comp D → Above f A B ∧ B.core = D := by
    by_cases h : comp D
    · obtain ⟨x,hx,rfl⟩ := h
      obtain ⟨B,b,e⟩ := Sheets.component hol finite cov marks hx
      exact ⟨B,fun _ => ⟨b,e⟩⟩
    · exact ⟨fallback,fun e => (h e).elim⟩
  choose L h using all
  refine ⟨L,?_,?_⟩
  · intro D hd
    obtain ⟨b,e⟩ := h D hd
    refine ⟨e,b.1,?_,?_⟩
    · have count := b.count
      rw [e] at count
      exact count
    · rw [b.1]
      exact b.2
  intro D E hd he ne
  by_contra both
  obtain ⟨z,hz,hz'⟩ := Set.not_disjoint_iff.mp both
  exact ne ((h D hd).2.symm.trans ((Above.eq cov (h D hd).1 (h E he).1
    ⟨z,hz,hz'⟩).trans (h E he).2))


open Sheets in
/-- The annulus covering theorem. An inverse image of the central circle
picks out one component of the preimage of the annulus. Distinct components
over the same central circle give disjoint open cylinders. Use translation
by the sheet number times the original period in the lifted strip. -/
theorem External.annulus_sheets {P : Set Y} (f : Y → Y)
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (finite : ∀ y, (f ⁻¹' {y}).Finite)
    (cov : IsCoveringMapOn f Pᶜ) (marks : MapsTo f P P) (A : Cylinder P) :
    let component := fun D : Set Y => ∃ x ∈ f ⁻¹' A.core, connectedComponentIn (f ⁻¹' A.core) x = D
    ∃ L : Set Y → Cylinder P,
      (∀ D, component D →
        (L D).core = D ∧ (L D).h = A.h ∧
        (∀ y ∈ A.core, (L D).c = ((D ∩ f ⁻¹' {y}).ncard : ℝ) * A.c) ∧
        ∀ z ∈ strip (L D).h, f ((L D).g z) = A.g z) ∧
      ∀ D E, component D → component E → D ≠ E → Disjoint (L D).region (L E).region := by
  classical
  intro comp
  have all (D : Set Y) : ∃ B : Cylinder P, comp D → Above f A B ∧ B.core = D := by
    by_cases h : comp D
    · obtain ⟨x,hx,rfl⟩ := h
      obtain ⟨B,b,e⟩ := Sheets.component hol finite cov marks hx
      exact ⟨B,fun _ => ⟨b,e⟩⟩
    · exact ⟨A,fun e => (h e).elim⟩
  choose L h using all
  refine ⟨L,?_,?_⟩
  · intro D hd
    obtain ⟨b,e⟩ := h D hd
    refine ⟨e,b.1,?_,?_⟩
    · have count := b.count
      rw [e] at count
      exact count
    · rw [b.1]
      exact b.2
  intro D E hd he ne
  by_contra both
  obtain ⟨z,hz,hz'⟩ := Set.not_disjoint_iff.mp both
  exact ne ((h D hd).2.symm.trans ((Above.eq cov (h D hd).1 (h E he).1
    ⟨z,hz,hz'⟩).trans (h E he).2))

end Surface
end
