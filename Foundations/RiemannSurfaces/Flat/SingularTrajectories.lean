/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.EscapeArea
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
/-! # Terminal trajectories at cone points

The squared local development along a unit vertical ray satisfies
(h')² = -4 h. A terminal value zero forces h(t) = -(t-T)².
At any fixed remaining time, the normalized cone coordinate therefore
belongs to a finite set of roots. Countably many such sections suffice
to count trajectories ending at countably many isolated cone points.
-/
open Complex Surface Surface.FiniteType Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat

/-- Solve the squared developing coordinate of a unit vertical
trajectory arriving at a cone apex. The identity uses ordinary
real-parameter derivatives, valued in ℂ, and does not select a branch
of the square root. -/
theorem terminal_squared_coordinate {a b : ℝ} (ab : a < b) {h : ℝ → ℂ}
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ h t)
    (hdd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (deriv h) t)
    (hn : ∀ t ∈ Ioo a b, h t ≠ 0)
    (ode : ∀ t ∈ Ioo a b, (deriv h t)^2 = -4 * h t)
    (lim : Tendsto h (𝓝[<] b) (𝓝 0)) :
    ∀ t ∈ Ioo a b, h t = -(((b-t:ℝ):ℂ)^2) := by
  have second (t : ℝ) (ht : t ∈ Ioo a b) : deriv (deriv h) t = -2 := by
    have ne : deriv h t ≠ 0 := by
      intro e
      have he := ode t ht
      rw [e,zero_pow (by decide : (2:ℕ) ≠ 0)] at he
      exact hn t ht ((mul_eq_zero.mp he.symm).resolve_left (by norm_num))
    have ev : (fun u => (deriv h u)^2) =ᶠ[𝓝 t] (fun u => (-4:ℂ)*h u) :=
      (show ∀ᶠ u in 𝓝 t, u ∈ Ioo a b from isOpen_Ioo.mem_nhds ht).mono (fun u hu => ode u hu)
    have d₁ := ((hdd t ht).hasDerivAt.fun_pow 2).deriv
    have d₂ := ((hd t ht).hasDerivAt.const_mul (-4:ℂ)).deriv
    have he := ev.deriv_eq
    rw [d₁,d₂] at he
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at he
    apply mul_left_cancel₀ ne
    linear_combination he / 2
  let k : ℝ → ℂ := fun t => deriv h t + 2*(t:ℂ)
  have dk (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt k 0 t := by
    have step : HasDerivAt (fun u : ℝ => (2:ℂ)*(u:ℂ)) 2 t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.const_mul (2:ℂ) :
        HasDerivAt (fun u : ℝ => (2:ℂ)*(u:ℂ)) (2*Complex.ofRealCLM 1) t)
    convert ((hdd t ht).hasDerivAt.add step) using 1
    rw [second t ht]
    norm_num
  let m := (a+b)/2
  have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩
  have same (t : ℝ) (ht : t ∈ Ioo a b) : k t = k m :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
      (fun u hu => (dk u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (dk u hu).deriv) ht hm
  have formula (t : ℝ) (ht : t ∈ Ioo a b) : (deriv h t) = k m - 2*(t:ℂ) := by
    have e := same t ht
    dsimp [k] at e ⊢
    linear_combination e
  have ev : (fun u : ℝ => (k m - 2*(u:ℂ))^2) =ᶠ[𝓝[<] b] (fun u => (-4:ℂ)*h u) := by
    filter_upwards [Ioo_mem_nhdsLT ab] with u hu
    rw [← formula u hu,ode u hu]
  have ct : Continuous (fun u : ℝ => (k m - 2*(u:ℂ))^2) :=
    (continuous_const.sub (continuous_const.mul continuous_ofReal)).pow _
  have l1 : Tendsto (fun u : ℝ => (k m - 2*(u:ℂ))^2) (𝓝[<] b) (𝓝 ((k m - 2*(b:ℂ))^2)) := ct.continuousAt.continuousWithinAt
  have l2 : Tendsto (fun u => (-4:ℂ)*h u) (𝓝[<] b) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (-4:ℂ))).mul lim
  have eq : (k m - 2*(b:ℂ))^2 = 0 :=
    tendsto_nhds_unique_of_eventuallyEq l1 l2 ev
  have km : k m = 2*(b:ℂ) := sub_eq_zero.mp (sq_eq_zero_iff.mp eq)
  intro t ht
  have e := ode t ht
  rw [formula t ht,km] at e
  push_cast
  linear_combination e / 4

/-- The finite section at a fixed remaining time in the local
normal coordinate, including the simple pole (n=1) case. -/
theorem terminal_section_finite (n : ℕ) (hn : 0 < n) (r : ℝ) :
    Set.Finite {z : ℂ | z^n = -((r:ℂ)^2)} := by
  let p : Polynomial ℂ := Polynomial.X^n + Polynomial.C ((r:ℂ)^2)
  have nz : p ≠ 0 := by
    intro e
    have h := congrArg (fun p : Polynomial ℂ => p.coeff n) e
    have hn0 : n ≠ 0 := hn.ne'
    rw [show p.coeff n = 1 by
      change (Polynomial.X^n + Polynomial.C ((r:ℂ)^2)).coeff n = 1
      rw [Polynomial.coeff_add,Polynomial.coeff_X_pow_self,Polynomial.coeff_C]
      simp [hn0],Polynomial.coeff_zero] at h
    exact one_ne_zero h
  apply (Polynomial.finite_setOfPred_isRoot nz).subset
  intro z hz
  change z^n = -((r:ℂ)^2) at hz
  change Polynomial.eval z p = 0
  simp [p,hz]

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X}

/-- A cone coordinate whose squared developing function is ζ^n.
The unified identity includes removable marked points, ordinary zeros,
regular points and genuine simple poles (n=1). -/
structure ConeCoordinate (q : QuadraticDifferential P) (p : X) where
  e : Coordinate X
  source : p ∈ e.val.source
  V : Set ℂ
  op : IsOpen V
  center : e.val p ∈ V
  target : V ⊆ e.val.target
  ζ : ℂ → ℂ
  an : AnalyticOnNhd ℂ ζ V
  inj : InjOn ζ V
  zero : ζ (e.val p) = 0
  n : ℕ
  pos : 0 < n
  normal : ∀ z ∈ V, z ≠ e.val p →
    4 * ζ z * q.coeff e z = (n:ℂ)^2 * (ζ z)^(n-1) * (deriv ζ z)^2

namespace ConeCoordinate

variable {q : QuadraticDifferential P} {p : X}

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
/-- Restrict the chart in which the analytic normal form has been
constructed to a ball on which the coordinate is injective. -/
theorem of_germ (e : Coordinate X) (src : p ∈ e.val.source)
    {ζ : ℂ → ℂ} (an : AnalyticAt ℂ ζ (e.val p)) (z0 : ζ (e.val p) = 0)
    (dn : deriv ζ (e.val p) ≠ 0) (n : ℕ) (np : 0 < n)
    (norm : ∀ᶠ z in 𝓝[≠] (e.val p),
      4 * ζ z * q.coeff e z = (n:ℂ)^2 * (ζ z)^(n-1) * (deriv ζ z)^2) :
    Nonempty (ConeCoordinate q p) := by
  have ev := an.hasStrictDerivAt.eventually_left_inverse dn
  have near := ev.and (an.eventually_analyticAt.and
    ((show ∀ᶠ z in 𝓝 (e.val p), z ∈ e.val.target from e.val.open_target.mem_nhds (e.val.map_source src)).and
      (eventually_nhdsWithin_iff.mp norm)))
  obtain ⟨r,hr,ball⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨{ e := e
            source := src
            V := Metric.ball (e.val p) r
            op := Metric.isOpen_ball
            center := Metric.mem_ball_self hr
            target := fun z hz => (ball hz).2.2.1
            ζ := ζ
            an := fun z hz => (ball hz).2.1
            inj := ?_
            zero := z0
            n := n
            pos := np
            normal := ?_ }⟩
  · intro x hx y hy eq
    exact (ball hx).1.symm.trans ((congrArg _ eq).trans (ball hy).1)
  · intro z hz hne
    exact (ball hz).2.2.2 hne

end ConeCoordinate

private theorem zero_cone_identity (m : ℕ) {ζ q : ℂ → ℂ} {a : ℂ}
    (h : ∀ᶠ z in 𝓝[≠] a, q z =
      (((m+2:ℕ):ℂ)/2)^2 * (ζ z)^m * (deriv ζ z)^2) :
    ∀ᶠ z in 𝓝[≠] a,
      4 * ζ z * q z = ((m+2:ℕ):ℂ)^2 * (ζ z)^(m+2-1) * (deriv ζ z)^2 := by
  filter_upwards [h] with z hz
  rw [hz,show m+2-1=m+1 by omega,pow_succ]
  ring

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- The normal form constructed in SingularChart gives a genuine local
cone coordinate at every point of a closed-leaf differential. Marked
points are handled using the removable/genuine-simple-pole dichotomy. -/
theorem coneCoordinate_of_nonzero_germs (q : QuadraticDifferential P)
    (nonzero : ∀ (e : Coordinate X) (a : ℂ), a ∈ e.val.target →
      ¬∀ᶠ z in 𝓝 a, q.coeff e z = 0) (p : X) :
    Nonempty (ConeCoordinate q p) := by
  let e : Coordinate X := ⟨chartAt ℂ p,chart_mem_atlas _ _⟩
  have src : p ∈ e.val.source := mem_chart_source _ _
  have tgt := e.val.map_source src
  let a := e.val p
  by_cases hp : p ∈ P
  · rcases marked_coefficient_germ q e a tgt (by simpa [a,e.val.left_inv src] using hp) with
      ⟨v,av,eq⟩ | ⟨u,au,u0,eq⟩
    · have nv : ¬∀ᶠ z in 𝓝 a, v z = 0 := by
        intro ev
        apply nonzero e a tgt
        filter_upwards [eventually_nhdsWithin_iff.mp eq,ev] with z hz hv
        by_cases h : z = a
        · rw [h]
          exact q.zero_off e a (.inr (by simpa [a,e.val.left_inv src] using hp))
        · rw [hz h,hv]
      obtain ⟨m,u,au,u0,form⟩ := av.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr nv
      obtain ⟨ζ,an,z0,dn,norm⟩ := zero_normal_coordinate m au u0
        (by simpa only [smul_eq_mul] using form)
      have nn : ∀ᶠ z in 𝓝[≠] a,
          q.coeff e z = (((m+2:ℕ):ℂ)/2)^2 * (ζ z)^m * (deriv ζ z)^2 :=
        by
          filter_upwards [eq,norm] with z hz hn
          exact hz.trans hn
      exact ConeCoordinate.of_germ e src an z0 dn (m+2) (by omega) (zero_cone_identity m nn)
    · obtain ⟨ζ,an,z0,dn,norm⟩ := simple_pole_normal_coordinate au u0 eq
      exact ConeCoordinate.of_germ e src an z0 dn 1 (by decide)
        (by simpa using norm)
  · obtain ⟨m,ζ,an,z0,dn,norm⟩ := unmarked_normal_coordinate_of_nonzero_germ q e a tgt
      (by simpa [a,e.val.left_inv src] using hp) (nonzero e a tgt)
    exact ConeCoordinate.of_germ e src an z0 dn (m+2) (by omega) (zero_cone_identity m norm)

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem coneCoordinate_nonempty (q : QuadraticDifferential P)
    (closed : (Presentation.charts X).ClosedLeaves q) (p : X) :
    Nonempty (ConeCoordinate q p) :=
  coneCoordinate_of_nonzero_germs q (nonzero_germ_of_closed_leaves q closed) p

/-- The square of the normalized local cone development along a regular
vertical segment satisfies the scalar terminal equation. -/
theorem terminal_cone_power {n : ℕ} (np : 0 < n) {a b x : ℝ} (ab : a < b)
    {w : ℂ → ℂ}
    (an : ∀ t ∈ Ioo a b, AnalyticAt ℂ w ((x:ℂ)+(t:ℂ)*I))
    (ne : ∀ t ∈ Ioo a b, w ((x:ℂ)+(t:ℂ)*I) ≠ 0)
    (unit : ∀ t ∈ Ioo a b,
      (n:ℂ)^2 * (w ((x:ℂ)+(t:ℂ)*I))^(n-1) *
        (deriv w ((x:ℂ)+(t:ℂ)*I))^2 = 4*w ((x:ℂ)+(t:ℂ)*I))
    (lim : Tendsto (fun t : ℝ => w ((x:ℂ)+(t:ℂ)*I)) (𝓝[<] b) (𝓝 0)) :
    ∀ t ∈ Ioo a b, w ((x:ℂ)+(t:ℂ)*I)^n = -(((b-t:ℝ):ℂ)^2) := by
  let h := fun t : ℝ => w ((x:ℂ)+(t:ℂ)*I)^n
  have ar (t : ℝ) (ht : t ∈ Ioo a b) : AnalyticAt ℝ h t := by
    have line : AnalyticAt ℝ (fun u : ℝ => (x:ℂ)+(u:ℂ)*I) t :=
      analyticAt_const.add ((Complex.ofRealCLM.analyticAt t).mul analyticAt_const)
    have arw : AnalyticAt ℝ w ((x:ℂ)+(t:ℂ)*I) := (an t ht).restrictScalars
    have cp : AnalyticAt ℝ (w ∘ (fun u : ℝ => (x:ℂ)+(u:ℂ)*I)) t := arw.comp (f := fun u : ℝ => (x:ℂ)+(u:ℂ)*I) (g := w) line
    exact cp.fun_pow n
  apply terminal_squared_coordinate ab (fun t ht => (ar t ht).differentiableAt)
    (fun t ht => (ar t ht).deriv.differentiableAt)
    (fun t ht => pow_ne_zero _ (ne t ht)) _ _
  · intro t ht
    let z : ℂ := (x:ℂ)+(t:ℂ)*I
    have d : HasDerivAt (fun u : ℝ => w ((x:ℂ)+(u:ℂ)*I)) (deriv w z * I) t := by
      have dd := (an t ht).differentiableAt.hasDerivAt.comp (t:ℂ)
        (((hasDerivAt_id' (t:ℂ)).mul_const I).const_add (x:ℂ))
      simpa [z,Function.comp_def] using dd.comp_ofReal
    have tder := (d.fun_pow n).deriv
    change (deriv h t)^2 = -4*h t
    rw [show deriv h t = n * w z^(n-1)*(deriv w z*I) from tder]
    have u := unit t ht
    change (n:ℂ)^2 * w z^(n-1) * (deriv w z)^2 = 4*w z at u
    change ((n:ℂ)*w z^(n-1)*(deriv w z*I))^2 = -4*w z^n
    calc
      _ = -((n:ℂ)^2 * w z^(n-1) * (deriv w z)^2) * w z^(n-1) := by
        rw [mul_pow,mul_pow,mul_pow,I_sq]
        ring
      _ = -4*w z^n := by
        rw [u,show n = n-1+1 by omega, pow_succ]
        simp only [show n - 1 + 1 - 1 = n-1 by omega]
        ring
  · simpa only [zero_pow np.ne'] using lim.pow n

namespace ConeCoordinate

variable {q : QuadraticDifferential P} {p : X}

def surfaceDomain (C : ConeCoordinate q p) : Set X :=
  C.e.val.source ∩ C.e.val ⁻¹' C.V

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem surfaceDomain_open (C : ConeCoordinate q p) : IsOpen C.surfaceDomain :=
  C.e.val.continuousOn.isOpen_inter_preimage C.e.val.open_source C.op

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem surfaceDomain_mem (C : ConeCoordinate q p) : p ∈ C.surfaceDomain :=
  ⟨C.source,C.center⟩

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem surfaceCoord_inj (C : ConeCoordinate q p) :
    InjOn (C.ζ ∘ C.e.val) C.surfaceDomain :=
  C.inj.comp (C.e.val.injOn.mono inter_subset_left) (fun _ hz => hz.2)

omit [T2Space X] in
/-- Arriving at p along a developed regular vertical ray forces the
cone coordinate at time t to be one of the n roots of -(b-t)^2. -/
theorem terminal_power (C : ConeCoordinate q p)
    {D : Set ℂ} {f : ℂ → X} (op : IsOpen D) (nd : NaturalDevelopment q D f)
    {a b x : ℝ} (ab : a < b)
    (seg : ∀ t ∈ Ioo a b, (x:ℂ)+(t:ℂ)*I ∈ D ∧
      f ((x:ℂ)+(t:ℂ)*I) ∈ C.surfaceDomain ∧ f ((x:ℂ)+(t:ℂ)*I) ≠ p)
    (lim : Tendsto (fun t : ℝ => f ((x:ℂ)+(t:ℂ)*I)) (𝓝[<] b) (𝓝 p)) :
    ∀ t ∈ Ioo a b, C.ζ (C.e.val (f ((x:ℂ)+(t:ℂ)*I)))^C.n = -(((b-t:ℝ):ℂ)^2) := by
  let w := C.ζ ∘ C.e.val ∘ f
  have ca (t : ℝ) (ht : t ∈ Ioo a b) :
      AnalyticAt ℂ (C.e.val ∘ f) ((x:ℂ)+(t:ℂ)*I) :=
    analyticAt_chart_comp op nd.hol (seg t ht).1 C.e (seg t ht).2.1.1
  have zz (t : ℝ) (ht : t ∈ Ioo a b) :
      C.e.val (f ((x:ℂ)+(t:ℂ)*I)) ≠ C.e.val p :=
    fun eq => (seg t ht).2.2 (C.e.val.injOn (seg t ht).2.1.1 C.source eq)
  have an (t : ℝ) (ht : t ∈ Ioo a b) : AnalyticAt ℂ w ((x:ℂ)+(t:ℂ)*I) := by
    have h : AnalyticAt ℂ (C.ζ ∘ (C.e.val ∘ f)) ((x:ℂ)+(t:ℂ)*I) :=
      (C.an _ (seg t ht).2.1.2).comp (f := C.e.val ∘ f) (g := C.ζ) (ca t ht)
    exact h
  have ne (t : ℝ) (ht : t ∈ Ioo a b) : w ((x:ℂ)+(t:ℂ)*I) ≠ 0 := by
    intro h
    exact zz t ht (C.inj (seg t ht).2.1.2 C.center (h.trans C.zero.symm))
  apply terminal_cone_power C.pos ab an ne _ _
  · intro t ht
    let z : ℂ := (x:ℂ)+(t:ℂ)*I
    have chain : deriv w z = deriv C.ζ (C.e.val (f z)) * deriv (C.e.val ∘ f) z :=
      ((C.an _ (seg t ht).2.1.2).differentiableAt.hasDerivAt.comp z
        (ca t ht).differentiableAt.hasDerivAt).deriv
    have eq := C.normal _ (seg t ht).2.1.2 (zz t ht)
    have un := nd.unit z (seg t ht).1 C.e (seg t ht).2.1.1
    change (C.n:ℂ)^2*(C.ζ (C.e.val (f z)))^(C.n-1)*(deriv w z)^2 =
      4*C.ζ (C.e.val (f z))
    rw [chain,mul_pow,← mul_assoc,← eq,mul_assoc,un,mul_one]
  · have ct : ContinuousAt (C.ζ ∘ C.e.val) p :=
      (C.an _ C.center).continuousAt.comp (C.e.val.continuousAt C.source)
    simpa only [w,Function.comp_def,C.zero] using ct.tendsto.comp lim

end ConeCoordinate

/-- Zeros away from marked points, using any chart at the point.
The overlap law makes this independent of the choice of atlas chart. -/
def unmarkedZeros (q : QuadraticDifferential P) : Set X :=
  {p | p ∉ P ∧ q.coeff ⟨chartAt ℂ p,chart_mem_atlas _ _⟩ (chartAt ℂ p p) = 0}

/-- All deleted points and zeros at which regular development can end. -/
def singularSet (q : QuadraticDifferential P) : Set X := P ∪ unmarkedZeros q

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem unmarkedZeros_coeff_zero (q : QuadraticDifferential P) {p : X}
    (hp : p ∈ unmarkedZeros q) (e : Coordinate X) (he : p ∈ e.val.source) :
    q.coeff e (e.val p) = 0 := by
  rw [q.overlap e ⟨chartAt ℂ p,chart_mem_atlas _ _⟩ p he (mem_chart_source _ _) hp.1,
    hp.2,zero_mul]

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem unmarkedZeros_discrete (q : QuadraticDifferential P)
    (closed : (Presentation.charts X).ClosedLeaves q) :
    IsDiscrete (unmarkedZeros q) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hp
  let e : Coordinate X := ⟨chartAt ℂ p,chart_mem_atlas _ _⟩
  have src : p ∈ e.val.source := mem_chart_source _ _
  have tgt : e.val p ∈ e.val.target := e.val.map_source src
  have an := q.analytic e _ tgt (by rw [e.val.left_inv src]; exact hp.1)
  have nonzero := nonzero_germ_of_closed_leaves q closed e (e.val p) tgt
  have ev := an.eventually_eq_zero_or_eventually_ne_zero.resolve_left nonzero
  obtain ⟨r,hr,ball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ev)
  let U := e.val.source ∩ e.val ⁻¹' Metric.ball (e.val p) r
  have op : IsOpen U := e.val.continuousOn.isOpen_inter_preimage e.val.open_source Metric.isOpen_ball
  refine ⟨U,op,?_⟩
  ext y
  constructor
  · intro hy
    by_contra ne
    have ey : e.val y ≠ e.val p := fun eq => ne (e.val.injOn hy.1.1 src eq)
    exact (ball hy.1.2 ey) (unmarkedZeros_coeff_zero q hy.2 e hy.1.1)
  · intro hy
    have eq : y = p := hy
    subst y
    exact ⟨⟨src,Metric.mem_ball_self hr⟩,hp⟩

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem singularSet_countable [SecondCountableTopology X] (q : QuadraticDifferential P)
    (closed : (Presentation.charts X).ClosedLeaves q) (pc : P.Countable) :
    (singularSet q).Countable :=
  pc.union ((HereditarilyLindelofSpace.isLindelof (unmarkedZeros q)).countable_of_isDiscrete
    (unmarkedZeros_discrete q closed))

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem NaturalDevelopment.avoids_singularSet {q : QuadraticDifferential P}
    {D : Set ℂ} {f : ℂ → X} (nd : NaturalDevelopment q D f) {z : ℂ} (hz : z ∈ D) :
    f z ∉ singularSet q := by
  rintro (hp|hz0)
  · exact nd.avoids z hz hp
  · have eq := nd.unit z hz ⟨chartAt ℂ (f z),chart_mem_atlas _ _⟩ (mem_chart_source _ _)
    rw [hz0.2,zero_mul] at eq
    exact zero_ne_one eq

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- The finite local cone section in the target, pulled back through the
injective normalized coordinate. Countability suffices for the global
argument. -/
theorem ConeCoordinate.section_countable {q : QuadraticDifferential P} {p : X}
    (C : ConeCoordinate q p) (r : ℝ) :
    {y ∈ C.surfaceDomain | C.ζ (C.e.val y)^C.n = -((r:ℂ)^2)}.Countable := by
  let S : Set X := {y ∈ C.surfaceDomain | C.ζ (C.e.val y)^C.n = -((r:ℂ)^2)}
  have map : MapsTo (C.ζ ∘ C.e.val) S {z : ℂ | z^C.n = -((r:ℂ)^2)} :=
    fun _ hy => hy.2
  exact map.countable_of_injOn (C.surfaceCoord_inj.mono (fun _ h => h.1))
    (terminal_section_finite C.n C.pos r).countable

/-- The set of transverse starting coordinates of finite-time
trajectories which remain in W and limit on a point of S. -/
def endpointBases (f : ℂ → X) (W : Set ℂ) (S : Set X) : Set ℝ :=
  {x | ∃ (T : ℝ), 0 < T ∧ ∃ p ∈ S,
    (∀ t ∈ Ioo 0 T, (x:ℂ)+(t:ℂ)*I ∈ W) ∧
      Tendsto (fun t : ℝ => f ((x:ℂ)+(t:ℂ)*I)) (𝓝[<] T) (𝓝 p)}

omit [T2Space X] in
/-- The initial coordinates of finite-time singular terminal rays are
countable, as long as the developing map is injective on the union of
all the relevant pre-exit trajectories. We use countably many prong
sections with remaining times 1/(k+1), and do not assume that the
terminal set itself is measurable. -/
theorem endpointBases_countable {q : QuadraticDifferential P}
    (closed : (Presentation.charts X).ClosedLeaves q)
    {D W : Set ℂ} {f : ℂ → X} (op : IsOpen D)
    (nd : NaturalDevelopment q D f) (wd : W ⊆ D) (inj : InjOn f W)
    {S : Set X} (sc : S.Countable) (sing : S ⊆ singularSet q) :
    (endpointBases f W S).Countable := by
  classical
  let c (p : S) : ConeCoordinate q p := Classical.choice (coneCoordinate_nonempty q closed p)
  let Q : Set X := ⋃ (p : S) (k : ℕ), {y ∈ (c p).surfaceDomain |
    (c p).ζ ((c p).e.val y)^(c p).n = -(((1/((k:ℝ)+1):ℝ):ℂ)^2)}
  let : Countable S := sc.to_subtype
  have qc : Q.Countable := countable_iUnion (fun p => countable_iUnion
    (fun k => (c p).section_countable (1/((k:ℝ)+1))))
  have wc : (W ∩ f ⁻¹' Q).Countable :=
    (show MapsTo f (W ∩ f ⁻¹' Q) Q from fun _ h => h.2).countable_of_injOn
      (inj.mono inter_subset_left) qc
  apply (wc.image Complex.re).mono
  intro x hx
  obtain ⟨T,ht,p,ps,seg,lim⟩ := hx
  let cp := c ⟨p,ps⟩
  have ev : ∀ᶠ (t : ℝ) in 𝓝[<] T, f ((x:ℂ)+(t:ℂ)*I) ∈ cp.surfaceDomain :=
    lim (cp.surfaceDomain_open.mem_nhds cp.surfaceDomain_mem)
  obtain ⟨δ,hδ,ball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ev)
  let a := max 0 (T-δ/2)
  have ab : a < T := max_lt ht (by linarith)
  have seg' (t : ℝ) (h : t ∈ Ioo a T) : (x:ℂ)+(t:ℂ)*I ∈ W ∧
      f ((x:ℂ)+(t:ℂ)*I) ∈ cp.surfaceDomain := by
    have ta : 0 < t := (le_max_left _ _).trans_lt h.1
    have tδ : dist t T < δ := by
      rw [Real.dist_eq,abs_of_neg (sub_neg.mpr h.2)]
      have := (le_max_right (0:ℝ) (T-δ/2)).trans_lt h.1
      linarith
    exact ⟨seg t ⟨ta,h.2⟩,ball tδ h.2⟩
  have eq := cp.terminal_power op nd ab
    (fun t h => ⟨wd (seg' t h).1,(seg' t h).2,
      fun e => nd.avoids_singularSet (wd (seg' t h).1) (e.symm ▸ sing ps)⟩) lim
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr ab)
  let r : ℝ := 1/((k:ℝ)+1)
  let t := T-r
  have rp : 0 < r := by positivity
  have ti : t ∈ Ioo a T := ⟨by dsimp [t,r]; linarith,by dsimp [t]; linarith⟩
  let z : ℂ := (x:ℂ)+(t:ℂ)*I
  have qr : f z ∈ Q := by
    refine mem_iUnion.mpr ⟨⟨p,ps⟩,mem_iUnion.mpr ⟨k,?_⟩⟩
    exact ⟨(seg' t ti).2,by simpa [z,cp,t,r] using eq t ti⟩
  exact ⟨z,⟨(seg' t ti).1,qr⟩,by simp [z]⟩

/-- The finite endpoint exceptional set is null. The only global
geometric hypothesis here is injectivity of the developed pre-exit
domain; the counting and local cone analysis are proved above. -/
theorem singular_endpointBases_null [SecondCountableTopology X]
    (q : QuadraticDifferential P) (closed : (Presentation.charts X).ClosedLeaves q)
    (pc : P.Countable) (A : Cylinder P) (U : Set X)
    (inj : InjOn (transverseDevelopment q A) (trappedDomain q A U)) :
    volume (endpointBases (transverseDevelopment q A) (trappedDomain q A U) (singularSet q)) = 0 :=
  (endpointBases_countable closed (transverseDomain_open q A) (transverseDevelopment_natural q A)
    (verticalPreExit_subset.trans inter_subset_left) inj (singularSet_countable q closed pc)
    Subset.rfl).measure_zero volume

/-- The union of the two exceptional sets occurring in the transverse
argument: rays with a finite singular endpoint and regular rays that
remain in a relatively compact trapping region for all positive time.
Both are null under the no-return injectivity hypothesis, and the
singular endpoint set is in fact countable. This theorem does not assert
that every failed crossing belongs to one of these sets. -/
theorem exceptionalBases_null [SecondCountableTopology X]
    (q : QuadraticDifferential P) (closed : (Presentation.charts X).ClosedLeaves q)
    (pc : P.Countable) (A : Cylinder P) {U K : Set X}
    (op : IsOpen U) (kc : IsCompact K) (uk : U ⊆ K)
    (inj : InjOn (transverseDevelopment q A) (trappedDomain q A U)) :
    volume (endpointBases (transverseDevelopment q A) (trappedDomain q A U) (singularSet q) ∪
      eternalBases q A U) = 0 :=
  measure_union_null (singular_endpointBases_null q closed pc A U inj)
    (eternalBases_null q A op kc uk inj)

end RiemannSurface.Flat
