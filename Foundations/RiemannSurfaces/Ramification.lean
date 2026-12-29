/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Orientation
public import Foundations.TeichmullerSpaces.Geometry
public import Foundations.RiemannSurfaces.ComplexInverse

@[expose] public section
/-! # Uniformization and ramification on a marked topological sphere

Normalize an ordinary fiber so that one of its points and its image
are at infinity. In affine coordinates all ramification is recorded by
the polynomial p' q - p q'. -/
open Surface Thurston Thurston.Sphere Set Filter Topology
open scoped OnePoint Manifold Thurston.Sphere

namespace Surface
noncomputable section
section
variable {S T : Type}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
  [ConnectedSpace T] [ChartedSpace Plane T] [OrientedSurface T] [CompactSpace T]

omit [CompactSpace S] in
/-- The marked-sphere consequence of genus-zero uniformization. -/
theorem External.genusZeroUniformization (F : ThurstonMap S)
    (M : MarkedRiemannSurface S F.P) : Uniformizable M :=
  uniformizable_of_sphere F.sphere M

omit [CompactSpace S] in
theorem teich_nonempty (F : ThurstonMap S) : Nonempty (TeichmullerSpace S F.P) := by
  obtain ⟨a, ha⟩ := External.positive_marking inferInstance F.sphere
  exact ⟨TeichmullerSpace.mk (ha.marked F.P)⟩

omit [CompactSpace S] in
/-- The second description of a point of Teichmüller space on p. 267. -/
theorem sphere_representative (F : ThurstonMap S) (τ : TeichmullerSpace S F.P) :
    ∃ (a : S ≃ₜ Y) (ha : PositiveMarking a), τ = TeichmullerSpace.mk (ha.marked F.P) := by
  obtain ⟨M, rfl⟩ := Quotient.exists_rep (s := TeichSetoid S F.P) τ
  exact (uniformizable_iff M).mp (External.genusZeroUniformization F M)

/-- Proposition 2.2, p. 267. The rational commuting square realizes the
point σ(τ), with the given target marking held fixed. -/
theorem proposition_2_2 (F : ThurstonMap S) {a : S ≃ₜ Y} (ha : PositiveMarking a) :
    ∃ (b : S ≃ₜ Y) (hb : PositiveMarking b) (R : Y → Y),
      F.sigma (TeichmullerSpace.mk (ha.marked F.P)) = TeichmullerSpace.mk (hb.marked F.P) ∧
      RationalOnSphere R ∧ ∀ x, R (b x) = a (F.f x) := by
  obtain ⟨c, hc, h⟩ := sphere_representative F (F.sigma (TeichmullerSpace.mk (ha.marked F.P)))
  obtain ⟨b, R, hb, hr, hi, comm⟩ := (F.sigma_sphere_iff ha hc).mp h
  exact ⟨b, hb, R, (F.sigma_sphere_iff ha hb).mpr
    ⟨b, R, hb, hr, ⟨ContinuousMap.HomotopyRel.refl _ _, fun _ => b.isHomeomorph⟩, comm⟩,
    hr, comm⟩

end

namespace Ramification
open Polynomial

theorem poly_analytic (p : ℂ[X]) (z : ℂ) : AnalyticAt ℂ (fun w => p.eval w) z :=
  analyticAt_of_eventually_diff (Eventually.of_forall fun w => p.differentiable w)

/-- A nonvanishing analytic factor does not change the multiplicity. -/
theorem mult {p : ℂ[X]} (hp : p ≠ 0) {z : ℂ} {u g : ℂ → ℂ}
    (au : AnalyticAt ℂ u z) (uz : u z = 0) (du : deriv u z ≠ 0)
    (ag : AnalyticAt ℂ g z) (gz : g z ≠ 0) (n : ℕ)
    (eq : ∀ᶠ w in 𝓝 z, p.eval w = u w ^ n * g w) : rootMultiplicity z p = n := by
  obtain ⟨q,e,hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp z
  have nq : q.eval z ≠ 0 := fun h => hq (dvd_iff_isRoot.mpr h)
  apply AnalyticAt.unique_eventuallyEq_pow_smul_ne_zero (f := fun w => p.eval w) (z₀ := z)
  · refine ⟨fun w => q.eval w,poly_analytic q z,nq,Eventually.of_forall fun w => ?_⟩
    conv => lhs; rw [e]
    simp
  · refine ⟨fun w => dslope u z w ^ n * g w, ((au.dslope z).fun_pow n).mul ag,
      mul_ne_zero (pow_ne_zero _ (by rwa [dslope_same])) gz, ?_⟩
    filter_upwards [eq] with w hw
    have d := sub_smul_dslope u z w
    rw [uz, sub_zero, smul_eq_mul] at d
    rw [hw, smul_eq_mul, ← mul_assoc, ← mul_pow, d]

theorem wr_degree {p q : ℂ[X]} {d : ℕ} (hd : 2 ≤ d)
    (a : p.natDegree = d) (b : q.natDegree = d-1) :
    (wr p q).natDegree = 2*(d-1) := by
  have pn : p ≠ 0 := fun e => by rw [e,natDegree_zero] at a; omega
  have qn : q ≠ 0 := fun e => by rw [e,natDegree_zero] at b; omega
  have h : (derivative p).natDegree + q.natDegree = 2*(d-1) := by
    rw [natDegree_derivative,a,b]; omega
  have h' : p.natDegree + (derivative q).natDegree = 2*(d-1) := by
    rw [natDegree_derivative,a,b]; omega
  refine natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_sub_le_of_le (natDegree_mul_le.trans h.le) (natDegree_mul_le.trans h'.le)).trans (max_le le_rfl le_rfl)) ?_
  have r := coeff_mul_degree_add_degree (derivative p) q
  have s := coeff_mul_degree_add_degree p (derivative q)
  rw [h,leadingCoeff_derivative] at r
  rw [h',leadingCoeff_derivative] at s
  rw [wr,coeff_sub,r,s,show p.leadingCoeff * ↑p.natDegree * q.leadingCoeff -
    p.leadingCoeff * (q.leadingCoeff * ↑q.natDegree) =
    p.leadingCoeff * q.leadingCoeff * (↑p.natDegree - (↑q.natDegree : ℂ)) by ring]
  exact mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr pn) (leadingCoeff_ne_zero.mpr qn))
    (sub_ne_zero.mpr (by exact_mod_cast (show p.natDegree ≠ q.natDegree by omega)))

theorem wr_germ {p q : ℂ[X]} (hw : wr p q ≠ 0) {z c : ℂ} (hq : q.eval z ≠ 0)
    {u : ℂ → ℂ} (au : AnalyticAt ℂ u z) (uz : u z = 0) (du : deriv u z ≠ 0)
    {n : ℕ} (hn : 0 < n)
    (eq : ∀ᶠ w in 𝓝 z, p.eval w / q.eval w - c = u w ^ n) :
    rootMultiplicity z (wr p q) = n-1 := by
  have ag : AnalyticAt ℂ (fun w => (n : ℂ) * deriv u w * q.eval w ^ 2) z :=
    (analyticAt_const.mul au.deriv).mul ((poly_analytic q z).fun_pow 2)
  refine mult hw au uz du ag
    (mul_ne_zero (mul_ne_zero (by exact_mod_cast hn.ne') du) (pow_ne_zero _ hq)) _ ?_
  filter_upwards [au.eventually_analyticAt, (poly_analytic q z).continuousAt.eventually_ne hq,
    eventually_eventually_nhds.mpr eq] with w aw qw ew
  have der := ((((p.hasDerivAt w).div (q.hasDerivAt w) qw).sub_const c).congr_of_eventuallyEq
    (show (fun y => u y ^ n) =ᶠ[𝓝 w] _ from EventuallyEq.symm ew)).unique
    (aw.differentiableAt.hasDerivAt.fun_pow n)
  rw [wr,eval_sub,eval_mul,eval_mul]
  rw [(div_eq_iff (pow_ne_zero 2 qw)).mp der]
  ring


variable {S : Type} [TopologicalSpace S]

/-- Count a finite divisor in an affine coordinate. No point at
infinity contributes to the right hand side. -/
theorem degree_sum {p : ℂ[X]} (B : S ≃ₜ Y) (s : Finset S)
    (m : S → ℕ) (supp : ∀ x, m x ≠ 0 → x ∈ s) (inf : m (B.symm ∞) = 0)
    (order : ∀ z : ℂ, rootMultiplicity z p = m (B.symm z)) :
    p.natDegree = ∑ x ∈ s, m x := by
  classical
  let l := fun z : ℂ => B.symm (z : Y)
  have nz (z : ℂ) : z ∈ p.roots.toFinset ↔ m (l z) ≠ 0 := by
    rw [Multiset.mem_toFinset, ← Multiset.count_pos, count_roots, order, Nat.pos_iff_ne_zero]
  rw [(IsAlgClosed.splits p).natDegree_eq_card_roots, ← Multiset.toFinset_sum_count_eq]
  have drop : ∑ x ∈ s with m x ≠ 0, m x = ∑ x ∈ s, m x := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    exact fun x hx hn => by_contra fun h => hn (Finset.mem_filter.mpr ⟨hx,h⟩)
  rw [← drop]
  apply Finset.sum_bij (fun z _ => l z)
  · intro z hz
    exact Finset.mem_filter.mpr ⟨supp _ ((nz _).mp hz), (nz _).mp hz⟩
  · exact fun _ _ _ _ eq => OnePoint.coe_injective (B.symm.injective eq)
  · intro x hx
    have h := (Finset.mem_filter.mp hx).2
    obtain ⟨y,rfl⟩ := B.symm.surjective x
    obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp
      (show y ≠ ∞ from fun e => h (e.symm ▸ inf))
    exact ⟨z,(nz z).mpr h,rfl⟩
  · exact fun z _ => (count_roots p).trans (order z)

variable [ChartedSpace Plane S] (F : ThurstonMap S)

/-- An adapted topological coordinate is analytic since its power is
analytic. Injectivity then makes the order of that coordinate one. -/
theorem coordinate (B : S ≃ₜ Y) (z : ℂ) (j : OpenPartialHomeomorph S ℂ)
    (hj : OrientedChart j) (atj : F.f (B.symm z) ∈ j.source)
    (zero : j (F.f (B.symm z)) = 0) {p q : ℂ[X]} (hq : q.eval z ≠ 0) (c : ℂ)
    (chart : ∀ᶠ w : ℂ in 𝓝 z, p.eval w / q.eval w - c = j (F.f (B.symm w))) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u z ∧ u z = 0 ∧ deriv u z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, p.eval w / q.eval w - c = u w ^ F.localDegree (B.symm z) := by
  let b := fun w : ℂ => B.symm (w : Y)
  have cb : Continuous b := B.symm.continuous.comp OnePoint.continuous_coe
  let n := F.localDegree (b z)
  have hn : n ≠ 0 := (F.model _).1.ne'
  obtain ⟨a,az,_,pow⟩ := adaptPower (F.model (b z)) j hj atj zero
  let u := a ∘ b
  have near : b ⁻¹' a.source ∈ 𝓝 z := cb.continuousAt (a.open_source.mem_nhds az)
  have inj : InjOn u (b ⁻¹' a.source) :=
    a.injOn.comp (B.symm.injective.comp OnePoint.coe_injective).injOn (mapsTo_preimage _ _)
  have uz : u z = 0 := eq_zero_of_pow_eq_zero ((pow _ az).2.symm.trans zero)
  have eq : ∀ᶠ w in 𝓝 z, p.eval w / q.eval w - c = u w ^ n := by
    filter_upwards [near,chart] with w hw he using he.trans (pow _ hw).2
  have au : AnalyticAt ℂ u z := by
    apply analyticAt_lift (g := fun w => w ^ n)
    · filter_upwards [near] with w hw using (a.continuousAt hw).comp cb.continuousAt
    · exact analyticAt_id.fun_pow n
    · exact (((poly_analytic p z).div (poly_analytic q z) hq).sub analyticAt_const).congr eq
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds near] with w hw hy
      exact fun e => hw (inj hy az ((eq_zero_of_pow_eq_zero
        (e.trans (by rw [uz,zero_pow hn]))).trans uz.symm))
  exact ⟨u,au,uz,SphereQuadratic.derivative_of_injective au near inj,eq⟩

/-- The power charts already orient the reference surface. -/
theorem orientation_of_map [T2Space S] [SecondCountableTopology S]
    (G : ThurstonMap S) : OrientedSurface S := by
  constructor
  intro a ha b hb
  apply (orientation_iff _).mpr
  intro w hw
  have aw : w ∈ a.target := hw.1
  obtain ⟨_,c,_,hc,_,cx,_⟩ := G.model (a.symm w)
  have t := ((orientedChart_iff _).mp hc a ha _ (a.map_target aw) cx).trans
    ((orientedChart_iff _).mp hc b hb _ hw.2 cx).symm
  refine (t.chart a.symm aw rfl).congr ?_ .rfl
  filter_upwards [a.open_target.mem_nhds aw] with v hv
  exact congrArg toC (a.right_inv hv)


/-- The normalized numerator and denominator, with the full
commutative square recorded in affine coordinates. -/
structure Model where
  a : S ≃ₜ Y
  b : S ≃ₜ Y
  pos : PositiveMarking a
  pole : a (F.f (b.symm ∞)) = ∞
  regular : F.f (b.symm ∞) ∉ F.P
  p : ℂ[X]
  q : ℂ[X]
  cop : IsCoprime p q
  form : ∀ z : ℂ, a (F.f (b.symm z)) =
    if q.eval z = 0 then ∞ else ((p.eval z / q.eval z : ℂ) : Y)

theorem normalized : Nonempty (Model F) := by
  let e := F.sphere.some.symm
  let := e.t2Space
  let := e.symm.secondCountableTopology
  let : ConnectedSpace S := e.surjective.connectedSpace e.continuous
  let := e.compactSpace
  let := orientation_of_map F
  let : Infinite S := Infinite.of_injective e e.injective
  obtain ⟨x,hx⟩ := F.preimage_finite.exists_notMem
  obtain ⟨u,hu⟩ := External.positive_marking inferInstance F.sphere
  obtain ⟨t,dt,eqt⟩ := send_to_infty (u (F.f x))
  let a := u.trans t
  have ha : PositiveMarking a :=
    positive_of_biholomorph (hu.marked F.P) t dt (inverse_holomorphic dt)
  obtain ⟨v,_,R,_,r,sq⟩ := proposition_2_2 F ha
  obtain ⟨s,ds,eqs⟩ := send_to_infty (v x)
  let b := v.trans s
  have be : b.symm ∞ = x := b.symm_apply_eq.mpr eqs.symm
  have pair (y : Y) : (R ∘ s.symm) y = a (F.f (b.symm y)) := by
    rw [Function.comp_apply, ← sq, Homeomorph.symm_trans_apply, v.apply_symm_apply]
  have fin : ((R ∘ s.symm) ⁻¹' {∞}).Finite := by
    apply ((F.fiber_finite (a.symm ∞)).preimage b.symm.injective.injOn).subset
    intro y hy
    exact a.injective ((pair y).symm.trans ((show (R ∘ s.symm) y = ∞ from hy).trans (a.apply_symm_apply _).symm))
  obtain ⟨_,p,q,_,cop,h⟩ :=
    rationalOnSphere_of_mdifferentiable (r.mdifferentiable.comp (inverse_holomorphic ds)) fin
  exact ⟨⟨a,b,ha,by rw [be]; exact eqt,by rw [be]; exact hx,p,q,cop,
    fun z => (pair z).symm.trans (h z)⟩⟩

namespace Model
variable {F} (M : Model F)
theorem cop_eval (z : ℂ) (h : M.q.eval z = 0) : M.p.eval z ≠ 0 := by
  obtain ⟨a,b,he⟩ := M.cop
  intro hp
  have t := congrArg (eval z) he
  simp [hp,h] at t

theorem finite_chart (z : ℂ) (h : M.q.eval z ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u z ∧ u z = 0 ∧ deriv u z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, M.p.eval w / M.q.eval w - M.p.eval z / M.q.eval z =
        u w ^ F.localDegree (M.b.symm z) := by
  let c := M.p.eval z / M.q.eval z
  let k := M.a.toOpenPartialHomeomorph.trans south
  let j := k.trans (Homeomorph.addRight (-c)).toOpenPartialHomeomorph
  have atz : M.a (F.f (M.b.symm z)) = (c : Y) := (M.form z).trans (ite_eq_right h)
  refine coordinate F M.b z j (oriented_translate k M.pos c) ⟨⟨trivial,?_⟩,trivial⟩ ?_ h c ?_
  · change M.a (F.f (M.b.symm z)) ∈ south.source
    rw [atz,south_source]
    exact OnePoint.coe_ne_infty _
  · change south (M.a (F.f (M.b.symm z))) + -c = 0
    rw [atz,south_coe,add_neg_cancel]
  · filter_upwards [(poly_analytic M.q z).continuousAt.eventually_ne h] with w hw
    change _ = south (M.a (F.f (M.b.symm w))) + -c
    rw [M.form w, ite_eq_right hw,south_coe,sub_eq_add_neg]

theorem pole_chart (z : ℂ) (h : M.q.eval z = 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u z ∧ u z = 0 ∧ deriv u z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, M.q.eval w / M.p.eval w - 0 = u w ^ F.localDegree (M.b.symm z) := by
  let j := M.a.toOpenPartialHomeomorph.trans north
  have hj : OrientedChart j := (marking_iff _).mp M.pos.oriented north (Or.inr rfl)
  have atz : M.a (F.f (M.b.symm z)) = ∞ := (M.form z).trans (ite_eq_left h)
  refine coordinate F M.b z j hj ⟨trivial,?_⟩ ?_ (M.cop_eval z h) 0 ?_
  · change M.a (F.f (M.b.symm z)) ∈ north.source
    rw [atz]
    exact OnePoint.infty_ne_coe _
  · change reciprocal (M.a (F.f (M.b.symm z))) = 0
    rw [atz]; rfl
  · filter_upwards with w
    change _ = reciprocal (M.a (F.f (M.b.symm w)))
    rw [M.form w, sub_zero]
    split_ifs with hw
    · rw [hw,zero_div]; rfl
    · exact (inv_div _ _).symm


theorem nonzero : M.p ≠ 0 ∧ M.q ≠ 0 := by
  let y := M.a.symm ((1 : ℂ) : Y)
  have hy : M.a y = ((1 : ℂ) : Y) := M.a.apply_symm_apply _
  have ex : ∃ x, F.f x = y := by
    by_contra hn
    have empty : (F.fiber_finite y).toFinset = ∅ :=
      Finset.eq_empty_of_forall_notMem fun x hx => hn ⟨x,(F.fiber_finite y).mem_toFinset.mp hx⟩
    have degree := F.degree_formula y
    rw [empty,Finset.sum_empty] at degree
    have := F.degree_ge_two
    omega
  obtain ⟨x,hx⟩ := ex
  obtain ⟨w,rfl⟩ := M.b.symm.surjective x
  induction w using OnePoint.rec with
  | infty => exact False.elim (OnePoint.coe_ne_infty (1 : ℂ)
      (hy.symm.trans ((congrArg M.a hx).symm.trans M.pole)))
  | coe z =>
    have h := M.form z
    rw [hx,hy] at h
    split_ifs at h with nz
    · exact False.elim (OnePoint.coe_ne_infty _ h)
    · have eq := OnePoint.coe_injective h
      exact ⟨fun he => by simp [he] at eq, fun he => nz (by simp [he])⟩

theorem pole_iff (z : ℂ) :
    M.q.eval z = 0 ↔ F.f (M.b.symm z) = M.a.symm ∞ := by
  rw [← M.a.injective.eq_iff,M.a.apply_symm_apply,M.form]
  split_ifs <;> simp_all

theorem zero_iff (z : ℂ) :
    M.p.eval z = 0 ↔ F.f (M.b.symm z) = M.a.symm ((0 : ℂ) : Y) := by
  rw [← M.a.injective.eq_iff,M.a.apply_symm_apply,M.form]
  split_ifs with h
  · simp [M.cop_eval z h]
  · rw [OnePoint.coe_eq_coe,div_eq_zero_iff]
    simp [h]

theorem p_degree : M.p.natDegree = F.degree := by
  classical
  let y := M.a.symm ((0 : ℂ) : Y)
  let s := (F.fiber_finite y).toFinset
  let m := fun x => if F.f x = y then F.localDegree x else 0
  have off : F.f (M.b.symm ∞) ≠ y := fun e => OnePoint.infty_ne_coe _
    (M.pole.symm.trans ((congrArg M.a e).trans (M.a.apply_symm_apply _)))
  rw [← F.degree_formula y]
  refine (degree_sum (p := M.p) M.b s m ?_ (by simp [m,off]) ?_).trans ?_
  · intro x hx
    by_contra hn
    exact hx (ite_eq_right (fun h => hn ((F.fiber_finite y).mem_toFinset.mpr h)))
  · intro z
    by_cases hz : M.p.eval z = 0
    · have hq : M.q.eval z ≠ 0 := fun h => M.cop_eval z h hz
      obtain ⟨u,au,uz,du,eq⟩ := M.finite_chart z hq
      rw [show m (M.b.symm z) = F.localDegree (M.b.symm z) from ite_eq_left ((M.zero_iff z).mp hz)]
      refine mult M.nonzero.1 au uz du (poly_analytic M.q z) hq _ ?_
      filter_upwards [eq,(poly_analytic M.q z).continuousAt.eventually_ne hq] with w hw ne
      rw [hz,zero_div,sub_zero] at hw
      exact (div_eq_iff ne).mp hw
    · rw [rootMultiplicity_eq_zero (show ¬M.p.IsRoot z from hz)]
      exact (show m (M.b.symm z) = 0 from ite_eq_right (mt (M.zero_iff z).mpr hz)).symm

  · exact Finset.sum_congr rfl fun x hx => show m x = F.localDegree x from ite_eq_left ((F.fiber_finite y).mem_toFinset.mp hx)

theorem q_degree : M.q.natDegree = F.degree - 1 := by
  classical
  let y := M.a.symm ∞
  let s := (F.fiber_finite y).toFinset
  let x₀ := M.b.symm ∞
  have mem : x₀ ∈ s := (F.fiber_finite y).mem_toFinset.mpr
    (M.a.injective (M.pole.trans (M.a.apply_symm_apply _).symm))
  have sum : ∑ x ∈ s.erase x₀, F.localDegree x = F.degree - 1 := by
    have t := Finset.sum_erase_add _ F.localDegree mem
    rw [show F.localDegree x₀ = 1 from F.localDegree_one_off_preimage M.regular,
      show ∑ x ∈ s, F.localDegree x = F.degree from F.degree_formula y] at t
    omega
  let m := fun x => if x ∈ s.erase x₀ then F.localDegree x else 0
  refine (degree_sum (p := M.q) M.b (s.erase x₀) m ?_ (by simp [m,x₀]) ?_).trans ?_
  · intro x hx
    by_contra hn
    exact hx (ite_eq_right hn)
  · intro z
    have hmem : M.b.symm z ∈ s.erase x₀ ↔ M.q.eval z = 0 := by
      rw [M.pole_iff,Finset.mem_erase]
      exact and_iff_right (fun e => OnePoint.coe_ne_infty z (M.b.symm.injective e)) |>.trans
        (F.fiber_finite y).mem_toFinset
    simp only [m,hmem]
    split_ifs with h
    · obtain ⟨u,au,uz,du,eq⟩ := M.pole_chart z h
      have ne := M.cop_eval z h
      refine mult M.nonzero.2 au uz du (poly_analytic M.p z) ne _ ?_
      filter_upwards [eq,(poly_analytic M.p z).continuousAt.eventually_ne ne] with w hw nw
      rw [sub_zero] at hw
      exact (div_eq_iff nw).mp hw
    · exact rootMultiplicity_eq_zero h

  · exact (Finset.sum_congr rfl fun x hx => show m x = F.localDegree x from ite_eq_left hx).trans sum

include M in
theorem sum_ramification :
    ∑ x ∈ F.preimage_finite.toFinset, (F.localDegree x - 1) = 2 * (F.degree - 1) := by
  have deg := wr_degree F.degree_ge_two M.p_degree M.q_degree
  have nw : wr M.p M.q ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at deg
    have := F.degree_ge_two
    omega
  rw [← deg]
  symm
  apply degree_sum (p := wr M.p M.q) (B := M.b)
  · intro x hx
    exact F.preimage_finite.mem_toFinset.mpr (by_contra fun h =>
      hx (by rw [F.localDegree_one_off_preimage h, Nat.sub_self]))
  · rw [F.localDegree_one_off_preimage M.regular, Nat.sub_self]
  · intro z
    by_cases h : M.q.eval z = 0
    · obtain ⟨u,au,uz,du,eq⟩ := M.pole_chart z h
      have flip : wr M.q M.p = -wr M.p M.q := by unfold wr; ring
      have t := wr_germ (p := M.q) (q := M.p) (by rw [flip]; exact neg_ne_zero.mpr nw)
        (M.cop_eval z h) au uz du (F.model _).1 eq
      rwa [flip, ← count_roots, roots_neg, count_roots] at t
    · obtain ⟨u,au,uz,du,eq⟩ := M.finite_chart z h
      exact wr_germ nw h au uz du (F.model _).1 eq

end Model

/-- In §§3–4 a holomorphic model has already been given. Normalize a
regular fibre in this square directly, so Riemann–Hurwitz in these
two arguments has no dependence on the Teichmüller metric. -/
theorem sum_of_square {a b : S ≃ₜ Y} (ha : PositiveMarking a)
    {R : Y → Y} (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) R)
    (sq : ∀ x, R (b x) = a (F.f x)) :
    ∑ x ∈ F.preimage_finite.toFinset, (F.localDegree x - 1) = 2 * (F.degree - 1) := by
  let : Infinite S := Infinite.of_injective a.symm a.symm.injective
  let := a.symm.t2Space
  let := a.secondCountableTopology
  let : ConnectedSpace S := a.symm.surjective.connectedSpace a.symm.continuous
  let := orientation_of_map F
  obtain ⟨x,hx⟩ := F.preimage_finite.exists_notMem
  obtain ⟨t,dt,et⟩ := send_to_infty (a (F.f x))
  obtain ⟨s,ds,es⟩ := send_to_infty (b x)
  let u := a.trans t
  let v := b.trans s
  have pv : v.symm ∞ = x := v.symm_apply_eq.mpr es.symm
  have pu : PositiveMarking u :=
    positive_of_biholomorph (ha.marked F.P) t dt (inverse_holomorphic dt)
  have eq (y : Y) : (t ∘ R ∘ s.symm) y = u (F.f (v.symm y)) := by
    change t (R (s.symm y)) = t (a (F.f (b.symm (s.symm y))))
    rw [← sq, b.apply_symm_apply]
  have fin : ((t ∘ R ∘ s.symm) ⁻¹' {∞}).Finite := by
    apply ((F.fiber_finite (u.symm ∞)).preimage v.symm.injective.injOn).subset
    intro y hy
    exact u.injective ((eq y).symm.trans
      ((show (t ∘ R ∘ s.symm) y = ∞ from hy).trans (u.apply_symm_apply _).symm))
  obtain ⟨_,p,q,_,cop,form⟩ := rationalOnSphere_of_mdifferentiable
    (dt.comp (hol.comp (inverse_holomorphic ds))) fin
  let M : Model F := ⟨u,v,pu,by rw [pv]; exact et,by rw [pv]; exact hx,
    p,q,cop,fun z => (eq z).symm.trans (form z)⟩
  exact M.sum_ramification

end Ramification

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]

/-- Riemann–Hurwitz for a branched self-cover of the topological sphere.
Uniformization supplies a rational model. The local multiplicity argument
above derives the sum over the original marked surface. -/
theorem External.riemann_hurwitz (F : ThurstonMap S) :
    ∑ x ∈ F.preimage_finite.toFinset, (F.localDegree x - 1) = 2 * (F.degree - 1) := by
  obtain ⟨M⟩ := Ramification.normalized F
  exact M.sum_ramification

end
end Surface
