/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.Defs
public import Foundations.TeichmullerSpaces.Hubbard.Equality
public import Foundations.RiemannSurfaces.Flat.ReturnGeometry
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FiniteZeros19
public import Foundations.RiemannSurfaces.Cylinders.StripInverse

@[expose] public section
/-! # A Teichmüller map in its natural coordinates

With the signed tensor convention the initial horizontal differential is
the opposite of the one in the definition. On its regular locus we
transport the natural parameters by the real diagonal stretch. The
planar Weyl lemma gives genuine holomorphic target parameters. Their
transition germs are translations and half-turns.
-/
open Surface Surface.FiniteType Thurston Set Filter Topology MeasureTheory Complex
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Hubbard
open Quasiconformal.Tensor RiemannSurface.Flat RiemannSurface.Cylinders
open Surface.Beltrami Surface.Weyl Extremal

variable {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] {P : Set X} {q : QuadraticDifferential P}
  {μ : Ball X} {h : X ≃ₜ Z} {D : Set ℂ} {f : ℂ → X} {K : ℝ}

/-- Negating the differential leaves the exceptional set unchanged. -/
theorem singularSet_opposite (q : QuadraticDifferential P) :
    singularSet (opposite q) = singularSet q := by
  ext x
  simp [singularSet,unmarkedZeros,opposite]

theorem opposite_area (q : QuadraticDifferential P) (U : Set X) :
    (opposite q).area U = q.area U := by
  simp [QuadraticDifferential.area,opposite]

/-- A natural parameter of the opposite differential reads q as −dz². -/
theorem opposite_unit (nat : NaturalDevelopment (opposite q) D f)
    {z : ℂ} (hz : z ∈ D) {e : Coordinate X} (he : f z ∈ e.val.source) :
    q.coeff e (e.val (f z)) * deriv (e.val ∘ f) z ^ 2 = -1 := by
  have eq := nat.unit z hz e he
  change -q.coeff e (e.val (f z)) * _ = _ at eq
  rw [neg_mul] at eq
  exact neg_eq_iff_eq_neg.mp eq

private def parameter (op : IsOpen D) (nat : NaturalDevelopment (opposite q) D f)
    (inj : InjOn f D) : Param X where
  U := D
  op := op
  f := f
  hol := nat.hol
  fin x := by
    apply Set.Subsingleton.finite
    rintro u ⟨hu,eu⟩ v ⟨hv,ev⟩
    exact inj hu hv ((show f u = x from eu).trans (show f v = x from ev).symm)

private theorem read_tensor {k : ℝ} (ten : TensorOf q k μ) (op : IsOpen D)
    (nat : NaturalDevelopment (opposite q) D f) (inj : InjOn f D) :
    ∀ᵐ z : ℂ, z ∈ D → μ.val (parameter op nat inj) z = (k : ℂ) := by
  filter_upwards [ten.2 (parameter op nat inj)] with z eq hz
  let e : Coordinate X := ⟨chartAt ℂ (f z),chart_mem_atlas _ _⟩
  have he : f z ∈ e.val.source := mem_chart_source _ _
  have val := eq hz e he
  change μ.val _ z = -(k:ℂ) * conj (q.coeff e (e.val (f z)) * deriv (e.val ∘ f) z ^ 2) /
    (‖q.coeff e (e.val (f z)) * deriv (e.val ∘ f) z ^ 2‖ : ℂ) at val
  simpa [opposite_unit nat hz he] using val

/-- The target parameter uses the same horizontal scale and vertical
scale divided by K. -/
def transported (pos : 0 < K) (h : X ≃ₜ Z) (f : ℂ → X) : ℂ → Z :=
  h ∘ f ∘ (stretchHomeo pos).symm

omit [ChartedSpace ℂ X] [ChartedSpace ℂ Z] in
@[simp] theorem transported_apply (pos : 0 < K) (h : X ≃ₜ Z) (f : ℂ → X) (z : ℂ) :
    transported pos h f (stretchHomeo pos z) = h (f z) := by
  simp [transported]

omit [ChartedSpace ℂ X] [ChartedSpace ℂ Z] in
theorem transported_injective (pos : 0 < K) (h : X ≃ₜ Z) (inj : InjOn f D) :
    InjOn (transported pos h f) (stretchHomeo pos '' D) := by
  rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ e
  rw [transported_apply,transported_apply] at e
  exact congrArg _ (inj hz hw (h.injective e))

omit [ChartedSpace ℂ X] [ChartedSpace ℂ Z] in
theorem transported_image (pos : 0 < K) (h : X ≃ₜ Z) (f : ℂ → X) (D : Set ℂ) :
    transported pos h f '' (stretchHomeo pos '' D) = h '' (f '' D) := by
  rw [image_image,image_image]
  congr 1
  ext z
  simp

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [T2Space Z] [IsManifold 𝓘(ℂ) ω Z]

/-- In every univalent natural parameter the solution becomes holomorphic
after undoing the stretch. Local Sobolev regularity comes from ring QC. -/
theorem transported_holomorphic (pos : 0 < K)
    (ten : TensorOf q ((K-1)/(K+1)) μ) (sol : Solves μ h)
    (op : IsOpen D) (nat : NaturalDevelopment (opposite q) D f) (inj : InjOn f D) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (transported pos h f) (stretchHomeo pos '' D) := by
  let s := stretchHomeo pos
  let g := h ∘ f
  have cg : ContinuousOn g D := h.continuous.comp_continuousOn nat.hol.continuousOn
  obtain ⟨L,qc⟩ := sol.1
  rintro _ ⟨z,hz,rfl⟩
  let y := g z
  let d := chartAt ℂ y
  let U := D ∩ g ⁻¹' d.source
  have opU : IsOpen U := cg.isOpen_inter_preimage op d.open_source
  have hzU : z ∈ U := ⟨hz,mem_chart_source _ _⟩
  have sub : U ⊆ D := inter_subset_left
  obtain ⟨r,c,i⟩ := qc.patch (nat.hol.mono sub) (inj.mono sub) y (fun _ hu => hu.2)
  have adm : Admissible U (d ∘ g) := r.admissible opU c i
  have hol := beltrami_stretch_factor pos opU adm (by
    filter_upwards [sol.2 (parameter op nat inj) y,read_tensor ten op nat inj] with w eq val hw
    have b := (eq hw.1 hw.2).2
    rw [val hw.1] at b
    exact b)
  have ht : transported pos h f (s z) ∈ d.source := by
    rw [transported_apply]
    exact hzU.2
  have ct : ContinuousAt (transported pos h f) (s z) :=
    (cg.continuousAt (op.mem_nhds hz)).comp_of_eq s.symm.continuous.continuousAt
      (s.symm_apply_apply z)
  exact ((inCharts (f := transported pos h f) (p := s z) (q := y)
    (mem_chart_source _ _) ht).mpr ⟨ct,
      hol.differentiableAt ((s.isOpenMap U opU).mem_nhds (mem_image_of_mem s hzU))⟩
      ).mdifferentiableWithinAt

/-- Noninjective developments (in particular cylinder covers) use the
same formula. Only the restricted parameters need be one-to-one. -/
theorem transported_development (pos : 0 < K)
    (ten : TensorOf q ((K-1)/(K+1)) μ) (sol : Solves μ h)
    (op : IsOpen D) (nat : NaturalDevelopment (opposite q) D f) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (transported pos h f) (stretchHomeo pos '' D) := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨U,ou,zu,sub,inj⟩ := NaturalDevelopment.locally_injective (opposite q) nat op hz
  have d := transported_holomorphic pos ten sol ou (nat.mono sub) inj
  exact (d.mdifferentiableAt (((stretchHomeo pos).isOpenMap U ou).mem_nhds
    (mem_image_of_mem (stretchHomeo pos) zu))).mdifferentiableWithinAt

omit [T2Space Z] [IsManifold 𝓘(ℂ) ω Z] [ChartedSpace ℂ Z] [T2Space X] in
/-- Transport preserves the half-translation atlas. -/
theorem transported_transition (pos : 0 < K) (h : X ≃ₜ Z) {E : Set ℂ} {g : ℂ → X}
    (nf : NaturalDevelopment q D f) (ng : NaturalDevelopment q E g)
    (od : IsOpen D) (oe : IsOpen E) {u v : ℂ}
    (hu : u ∈ stretchHomeo pos '' D) (hv : v ∈ stretchHomeo pos '' E)
    (meet : transported pos h f u = transported pos h g v) :
    ∃ a : ℂ, a^2 = 1 ∧ transported pos h f =ᶠ[𝓝 u]
      (transported pos h g ∘ fun z => v + a*(z-u)) := by
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨y,hy,rfl⟩ := hv
  rw [transported_apply,transported_apply] at meet
  obtain ⟨a,ha,agree⟩ := nf.match_germs ng od oe hx hy (h.injective meet)
  let s := stretchHomeo pos
  refine ⟨a,ha,?_⟩
  have near : ∀ᶠ z in 𝓝 (s x), f (s.symm z) = g (y + a * (s.symm z - x)) :=
    (s.symm.continuous.continuousAt.tendsto.mono_right
      (show 𝓝 (s.symm (s x)) ≤ 𝓝 x by simp)).eventually agree
  filter_upwards [near] with z hz
  have commute : s.symm (s y + a * (z-s x)) = y + a * (s.symm z - x) := by
    have add (p q : ℂ) : s.symm (p+q) = s.symm p + s.symm q :=
      map_add (stretch 1 K) p q
    have sub (p q : ℂ) : s.symm (p-q) = s.symm p - s.symm q :=
      map_sub (stretch 1 K) p q
    rcases sq_eq_one_iff.mp ha with rfl|rfl <;> simp [add,sub]
  change h (f (s.symm z)) = h (g (s.symm (s y + a * (z-s x))))
  rw [hz,commute]

/-- At any regular source point there is a centered univalent pair of
holomorphic parameters. Their images are open neighborhoods and in
these parameters the map is exactly the prescribed stretch. -/
theorem regular_stretch (pos : 0 < K)
    (ten : TensorOf q ((K-1)/(K+1)) μ) (sol : Solves μ h)
    {x : X} (reg : x ∉ singularSet q) :
    ∃ (D : Set ℂ) (f : ℂ → X) (g : ℂ → Z), IsOpen D ∧ 0 ∈ D ∧ f 0 = x ∧
      NaturalDevelopment (opposite q) D f ∧ InjOn f D ∧ IsOpen (f '' D) ∧
      g 0 = h x ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (stretchHomeo pos '' D) ∧
      InjOn g (stretchHomeo pos '' D) ∧ IsOpen (g '' (stretchHomeo pos '' D)) ∧
      ∀ z : ℂ, h (f z) = g (stretch 1 (1/K) z) := by
  have rx : x ∉ singularSet (opposite q) := by rwa [singularSet_opposite]
  obtain ⟨U,D,φ,f,ou,od,_,z0,_,fx,φm,fm,li,ri,_,nat,_⟩ := regular_local_development rx
  have inj : InjOn f D := ri.injOn
  have im : f '' D = U :=
    Subset.antisymm fm.image_subset (fun y hy => ⟨φ y,φm hy,li hy⟩)
  refine ⟨D,f,transported pos h f,od,z0,fx,nat,inj,im.symm ▸ ou,?_,
    transported_holomorphic pos ten sol od nat inj,transported_injective pos h inj,?_,
    fun z => (transported_apply pos h f z).symm⟩
  · change h (f (stretch 1 K 0)) = _
    rw [map_zero,fx]
  · rw [transported_image,im]
    exact h.isOpenMap _ ou

variable [SecondCountableTopology X]

omit [SecondCountableTopology X] [IsManifold 𝓘(ℂ) ω X] in
theorem finite_singular_of_area [CompactSpace X] [ConnectedSpace X]
    (area : q.area univ = 1) : (singularSet q).Finite := by
  have nz : ∃ x, x ∉ q.zeroLocus := by
    by_contra! bad
    have vanish (e : Coordinate X) (z : ℂ) : q.coeff e z = 0 := by
      by_cases hz : z ∈ e.val.target
      · simpa [e.val.right_inv hz] using bad (e.val.symm z) e (e.val.map_target hz)
      exact q.zero_off e z (.inl hz)
    have zero : q.area univ ≤ 0 := by
      unfold QuadraticDifferential.area
      apply csSup_le
      · exact ⟨0,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,by simp⟩
      · rintro a ⟨n,e,s,_,_,rfl⟩
        simp [vanish]
    linarith
  apply (q.finite_zeros nz).subset
  rintro x (hx|hx) e he
  · exact q.zero_off e _ (.inr (by rwa [e.val.left_inv he]))
  · exact unmarkedZeros_coeff_zero q hx e he

/-- The regular coordinate pairs give the existing affine-stretch
predicate. No solution of any additional Beltrami equation is needed. -/
theorem affine_of_tensor [CompactSpace X] [ConnectedSpace X]
    (pos : 0 < K) (area : q.area univ = 1)
    (ten : TensorOf q ((K-1)/(K+1)) μ) (sol : Solves μ h) :
    AffineStretch 1 (1/K) h := by
  apply AffineStretch.of_charts (finite_singular_of_area area)
  intro x hx
  obtain ⟨D,f,g,op,z0,fx,nat,inj,_,gx,dg,_,_,eq⟩ := regular_stretch pos ten sol hx
  obtain ⟨u,uz,cu,inv⟩ := local_strip_inverse op z0 nat.hol inj
  rw [fx] at uz cu inv
  let a := chartAt ℂ x
  let b := chartAt ℂ (h x)
  have ua : AnalyticAt ℂ u (a x) :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr (inv.mono fun _ hu => hu.1)
  have mem : stretch 1 (1/K) (u (a x)) ∈ stretchHomeo pos '' D :=
    mem_image_of_mem (stretchHomeo pos) (show u (a x) ∈ D by rw [uz]; exact z0)
  have hg : g (stretch 1 (1/K) (u (a x))) ∈ b.source := by
    rw [uz,map_zero,gx]
    exact mem_chart_source _ _
  let e : Coordinate Z := ⟨b,chart_mem_atlas _ _⟩
  have an := analyticAt_chart_comp ((stretchHomeo pos).isOpenMap D op) dg mem e hg
  refine ⟨u,b ∘ g,ua,an,?_⟩
  have ax : x ∈ a.source := mem_chart_source _ _
  have ux : f (u (a x)) = x := by rw [uz,fx]
  have cf : ContinuousAt (f ∘ u) (a x) :=
    (nat.hol.continuousOn.continuousAt (op.mem_nhds z0)).comp_of_eq cu uz
  have atx : (f ∘ u) (a x) ∈ a.source := by rw [Function.comp_apply,ux]; exact ax
  filter_upwards [inv,cf.eventually (a.open_source.eventually_mem atx)] with t ht st
  have ft : a.symm t = f (u t) := by
    calc
      a.symm t = a.symm (a (f (u t))) := congrArg a.symm ht.2.symm
      _ = _ := a.left_inv st
  change b (h (a.symm t)) = b (g (stretch 1 (1/K) (u t)))
  rw [ft,eq]

section Marked

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.analytic
  MarkedRiemannSurface.connected MarkedRiemannSurface.secondCountable

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {A : Set S}
  {M N : MarkedRiemannSurface S A} {u : M.X ≃ₜ N.X}

/-- A nonconformal Teichmüller map has the horizontal normal form
on every univalent regular chart of its initial differential. -/
theorem natural_stretch_of_teichmuller (tm : TeichmullerMap M N K u) (gt : 1 < K) :
    ∃ q : QuadraticDifferential (M.f '' A), q.area univ = 1 ∧
      ∀ (D : Set ℂ) (f : ℂ → M.X), IsOpen D → NaturalDevelopment q D f → InjOn f D →
        ∃ g : ℂ → N.X, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (stretch 1 (1/K) '' D) ∧
          InjOn g (stretch 1 (1/K) '' D) ∧ ∀ z : ℂ, u (f z) = g (stretch 1 (1/K) z) := by
  obtain ⟨_,q,μ,area,ten,sol⟩ := tm.2.2.2.2.resolve_left (fun e => gt.ne e.1.symm)
  have pos : 0 < K := by linarith
  refine ⟨opposite q,(opposite_area q univ).trans area,fun D f od nat inj => ?_⟩
  exact ⟨transported pos u f,transported_holomorphic pos ten sol od nat inj,
    transported_injective pos u inj,fun z => (transported_apply pos u f z).symm⟩

/-- The unit-area horizontal differential provides a covering by natural
parameters outside finitely many exceptional points. Their transports
are holomorphic, including for developments with self-overlap. -/
theorem natural_atlas_of_teichmuller [CompactSpace S]
    (tm : TeichmullerMap M N K u) (gt : 1 < K) :
    ∃ q : QuadraticDifferential (M.f '' A), q.area univ = 1 ∧ (singularSet q).Finite ∧
      (∀ x ∉ singularSet q, ∃ (D : Set ℂ) (f : ℂ → M.X), IsOpen D ∧ 0 ∈ D ∧ f 0 = x ∧
        NaturalDevelopment q D f ∧ InjOn f D ∧ IsOpen (f '' D)) ∧
      ∀ (D : Set ℂ) (f : ℂ → M.X), IsOpen D → NaturalDevelopment q D f →
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (transported (zero_lt_one.trans gt) u f)
          (stretchHomeo (zero_lt_one.trans gt) '' D) := by
  let : CompactSpace M.X := M.f.compactSpace
  obtain ⟨_,q,μ,area,ten,sol⟩ := tm.2.2.2.2.resolve_left (fun e => gt.ne e.1.symm)
  have pos := zero_lt_one.trans gt
  have area' := (opposite_area q univ).trans area
  refine ⟨opposite q,area',finite_singular_of_area area',?_,
    fun D f od nat => transported_development pos ten sol od nat⟩
  intro x hx
  rw [singularSet_opposite] at hx
  obtain ⟨D,f,g,op,z0,fx,nat,inj,im,_⟩ := regular_stretch pos ten sol hx
  exact ⟨D,f,op,z0,fx,nat,inj,im⟩

theorem affine_stretch_of_teichmuller [CompactSpace S]
    (tm : TeichmullerMap M N K u) (gt : 1 < K) :
    AffineStretch 1 (1/K) u := by
  let : CompactSpace M.X := M.f.compactSpace
  obtain ⟨_,q,μ,area,ten,sol⟩ := tm.2.2.2.2.resolve_left (fun e => gt.ne e.1.symm)
  exact affine_of_tensor (by linarith) area ten sol

end Marked
end Teichmuller.Hubbard
end
