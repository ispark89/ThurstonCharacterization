/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.QuadraticDifferentials.QuadraticNorm
public import Foundations.TeichmullerSpaces.IterationBasics
public import Foundations.TeichmullerSpaces.MotionTheorem

@[expose] public section
open Teichmuller.Extremal
/-!
# Douady–Hubbard §3 (pp. 269–274). Differentials and contraction

Using the polynomial and residue descriptions in QuadraticNodes, we establish
the trace identity for measurable bounded fields. BeltramiDual applies this
identity in Beltrami coordinates. The underlying
Teichmüller space, pullback, isotopy, sphere charts and rigidity implication
all come from v3.
-/

open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology
open scoped Thurston.Sphere OnePoint Manifold

namespace Surface
noncomputable section

open SphereQuadratic

namespace SphereQuadratic
variable {P : Set Y}

def affineCoord (x : Y) : ℂ → ℂ := south ∘ (chartAt ℂ x).symm

def germCoeff (q : Q P) (x : Y) (z : ℂ) : ℂ :=
  coeff q (affineCoord x z) * deriv (affineCoord x) z ^ 2

theorem affineCoord_coe (x : ℂ) : affineCoord x = id := by
  funext z
  simp [affineCoord]

theorem affineCoord_infty : affineCoord ∞ =ᶠ[𝓝[≠] (0 : ℂ)] Inv.inv := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [affineCoord, chart_infty, Function.comp_apply]
  change south (fromNorth z) = _
  rw [fromNorth, ite_eq_right (show z ≠ 0 from hz), south_coe]

theorem north_coord_eq_inv {z : ℂ} (hn : z ≠ 0) :
    affineCoord ∞ =ᶠ[𝓝 z] Inv.inv := by
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hn] with w hw
  simp only [affineCoord, chart_infty, Function.comp_apply]
  change south (fromNorth w) = _
  rw [fromNorth, ite_eq_right (show w ≠ 0 from hw), south_coe]

theorem affineCoord_affine (x : Y) :
    ∀ᶠ z in 𝓝[≠] chartAt ℂ x x, (affineCoord x z : Y) = (chartAt ℂ x).symm z ∧
      DifferentiableAt ℂ (affineCoord x) z := by
  induction x using OnePoint.rec with
  | coe t => simp [affineCoord_coe]
  | infty =>
    rw [chart_infty, north_infty]
    filter_upwards [self_mem_nhdsWithin, affineCoord_infty] with z hz hv
    have hn : z ≠ 0 := hz
    exact ⟨by rw [hv]; change ((z⁻¹ : ℂ) : Y) = fromNorth z; simp [fromNorth, hn],
      ((differentiableAt_id (𝕜 := ℂ)).inv hn).congr_of_eventuallyEq (north_coord_eq_inv hn)⟩

theorem coord_cofinite (x : Y) :
    Tendsto (affineCoord x) (𝓝[≠] chartAt ℂ x x) cofinite := by
  induction x using OnePoint.rec with
  | coe t => rw [affineCoord_coe]; exact tendsto_id.mono_right (nhdsNE_le_cofinite _)
  | infty =>
    rw [chart_infty, north_infty]
    exact ((inv_injective (G := ℂ)).tendsto_cofinite.mono_left
      (nhdsNE_le_cofinite _)).congr' affineCoord_infty.symm

/-- The coefficient of a simple pole is a limit in the preferred chart.
In the reciprocal coordinate the Jacobian contributes the factor z⁻⁴. -/
theorem principal_limit (hp : P.Finite) (q : Q P) (x : Y) :
    Tendsto (fun z => (z - chartAt ℂ x x) * germCoeff q x z)
      (𝓝[≠] chartAt ℂ x x) (𝓝 (principal q x)) := by
  classical
  induction x using OnePoint.rec with
  | coe t =>
    simp only [germCoeff, affineCoord_coe, deriv_id, id_eq, chart_coe, south_coe,
      coeff_nodes hp, one_pow, mul_one]
    by_cases ht : t ∈ nodes hp
    · rw [principal_finite hp q ht]
      have hi : ContinuousAt (fun z => q.val.eval z / ∏ a ∈ (nodes hp).erase t, (z - a)) t :=
        q.val.continuous.continuousAt.div (by fun_prop) (denom_ne _ _)
      apply (hi.tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [← Finset.prod_erase_mul _ (fun a => z - a) ht]
      have ne := sub_ne_zero.mpr (show z ≠ t from hz)
      field_simp
    · have ne : (∏ a ∈ nodes hp, (t - a)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr fun h => ht (h.symm ▸ ha)
      have hi : ContinuousAt (fun z => (z - t) * (q.val.eval z / ∏ a ∈ nodes hp, (z - a))) t :=
        (by fun_prop : ContinuousAt (fun z => z - t) t).mul
          (q.val.continuous.continuousAt.div (by fun_prop) ne)
      simpa [principal, mt (mem_nodes hp t).mpr ht] using
        (hi.tendsto.mono_left (nhdsWithin_le_nhds (s := {t}ᶜ)))
  | infty =>
    rw [chart_infty, north_infty]
    by_cases hq : q.val = 0
    · simp [germCoeff, coeff, principal, hq]
    let n := (nodes hp).card - 3
    have deg := Polynomial.mem_degreeLT.mp q.property
    rw [Polynomial.degree_eq_natDegree hq, Nat.cast_lt] at deg
    have eq := nodes_card hp
    have lt : q.val.natDegree ≤ n ∧ (nodes hp).card = n + 3 := by
      unfold n
      split at eq <;> omega
    let p := Polynomial.reflect n q.val
    have ev : p.eval 0 = principal q ∞ := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect,
        Polynomial.revAt_le (Nat.zero_le n), Nat.sub_zero]
      simp only [principal]
      split
      · rename_i h
        rw [ite_eq_left h] at eq
        rw [show P.ncard - 4 = n by omega]
      · rename_i h
        rw [ite_eq_right h] at eq
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hi : ContinuousAt (fun z => p.eval z / ∏ a ∈ nodes hp, (1 - a * z)) 0 :=
      p.continuous.continuousAt.div (by fun_prop) (by simp)
    have lim := hi.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    simp only [mul_zero, sub_zero, Finset.prod_const_one, div_one, ev] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin, affineCoord_infty] with z hz he
    have hn : z ≠ 0 := hz
    have hder : deriv (affineCoord ∞) z = -(z ^ 2)⁻¹ := by
      exact (north_coord_eq_inv hn).deriv_eq.trans deriv_inv
    have prod : (∏ a ∈ nodes hp, (z⁻¹ - a)) = (∏ a ∈ nodes hp, (1 - a * z)) / z ^ (n + 3) := by
      rw [← lt.2, ← Finset.prod_const, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro a _
      field_simp
    let := invertibleOfNonzero (inv_ne_zero hn)
    have pp := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ n q.val lt.1
    rw [invOf_eq_inv, inv_inv, Polynomial.eval₂_id, Polynomial.eval₂_id] at pp
    rw [sub_zero, germCoeff, he, hder, coeff_nodes hp, prod, ← pp, pow_add, inv_pow]
    unfold p
    field_simp
    simp [mul_comm]

/-- Transform the affine pullback identity into arbitrary source
and target coordinates before taking limits at a pole. -/
theorem germ_pull {R : Y → Y} (hR : RationalOnSphere R)
    {P' : Set Y} (q : Q P') (r : Q P) {c : ℂ}
    (pull : ∀ᶠ z : ℂ in cofinite, coeff q z =
      c * coeff r (south (R ↑z)) * localDeriv R ↑z ^ 2)
    (x : Y) (g : ℂ → ℂ) (eq : g = chartAt ℂ (R x) ∘ R ∘ (chartAt ℂ x).symm)
    (tg : Tendsto g (𝓝[≠] chartAt ℂ x x) (𝓝[≠] chartAt ℂ (R x) (R x))) :
    ∀ᶠ z in 𝓝[≠] chartAt ℂ x x,
      germCoeff q x z = c * germCoeff r (R x) (g z) * deriv g z ^ 2 := by
  let a := chartAt ℂ x
  let b := chartAt ℂ (R x)
  have ax : x ∈ a.source := mem_chart_source _ _
  have bx : R x ∈ b.source := mem_chart_source _ _
  have ag : AnalyticAt ℂ g (a x) := eq.symm ▸ analyticInCharts
    (p := x) (q := R x) hR.mdifferentiable ax bx
  have ht : Tendsto a.symm (𝓝 (a x)) (𝓝 x) :=
    by simpa only [a.left_inv ax] using (a.continuousAt_symm (a.map_source ax)).tendsto
  have near : ∀ᶠ z in 𝓝[≠] a x, R (affineCoord x z) = ↑(affineCoord (R x) (g z)) := by
    filter_upwards [affineCoord_affine x, tg.eventually (affineCoord_affine (R x)),
      nhdsWithin_le_nhds ((hR.1.continuousAt.tendsto.comp ht) (b.open_source.mem_nhds bx))]
        with z hz hv h
    rw [hz.1, hv.1, eq]
    exact (b.left_inv h).symm
  have e : ∀ᶠ z in 𝓝[≠] a x, ∀ᶠ w in 𝓝 z, R (affineCoord x w) = ↑(affineCoord (R x) (g w)) := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr near, self_mem_nhdsWithin] with z hz hn
    rwa [nhdsWithin_eq_nhds.mpr (isClosed_singleton.isOpen_compl.mem_nhds hn)] at hz
  filter_upwards [e, affineCoord_affine x, tg.eventually (affineCoord_affine (R x)),
    ag.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, (coord_cofinite x).eventually pull]
      with z ez hx hy hg hp
  have nz : R (affineCoord x z) ≠ ∞ := by rw [ez.self_of_nhds]; simp
  have id1 : affine R ∘ affineCoord x =ᶠ[𝓝 z] affineCoord (R x) ∘ g := by
    filter_upwards [ez] with w hw
    simp [affine, hw]
  have chain := id1.deriv_eq
  rw [deriv_comp _ (affine_analytic hR.mdifferentiable _ nz).differentiableAt hx.2,
    deriv_comp _ hy.2 hg.differentiableAt] at chain
  have e' : localDeriv R (affineCoord x z) = deriv (affine R) (affineCoord x z) := by
    unfold localDeriv
    rw [chart_coe, south_coe, ez.self_of_nhds, chart_coe]
    rfl
  rw [germCoeff, hp, e', ez.self_of_nhds, south_coe, germCoeff]
  rw [mul_assoc, ← mul_pow, chain, mul_pow]
  ring

end SphereQuadratic

/-- Local behavior of a simple pole under pullback by a rational map.
At an unramified point a change of coordinate preserves the pole order.
An identity on an affine cofinite set suffices since the forms are
meromorphic. No assumption on the dynamics or on norms is involved. -/
theorem pull_pole_unramified {R : Y → Y} (hR : RationalOnSphere R)
    {P P' : Set Y} (hp : P.Finite) (hp' : P'.Finite)
    (q : Q P') (r : Q P) {c : ℂ} (hc : c ≠ 0)
    (pull : ∀ᶠ z : ℂ in cofinite, coeff q z =
      c * coeff r (south (R ↑z)) * localDeriv R ↑z ^ 2)
    {x : Y} {U : Set Y} (hu : U ∈ 𝓝 x) (inj : InjOn R U) (pole : R x ∈ poles r) :
    x ∈ poles q := by
  let a := chartAt ℂ x
  let b := chartAt ℂ (R x)
  let g := b ∘ R ∘ a.symm
  have ax : x ∈ a.source := mem_chart_source _ _
  have bx : R x ∈ b.source := mem_chart_source _ _
  have ag : AnalyticAt ℂ g (a x) := analyticInCharts
    (p := x) (q := R x) hR.mdifferentiable ax bx
  have ge : g (a x) = b (R x) := by simp [g, a.left_inv ax]
  have ht : Tendsto a.symm (𝓝 (a x)) (𝓝 x) :=
    by simpa only [a.left_inv ax] using (a.continuousAt_symm (a.map_source ax)).tendsto
  let V := a.target ∩ a.symm ⁻¹' U ∩ a.symm ⁻¹' (R ⁻¹' b.source)
  have hv : V ∈ 𝓝 (a x) := inter_mem
    (inter_mem (a.open_target.mem_nhds (a.map_source ax)) (ht hu))
    (ht (hR.1.continuousAt (b.open_source.mem_nhds bx)))
  have hi : InjOn g V := by
    intro y hy z hz e
    exact a.symm.injOn hy.1.1 hz.1.1 (inj hy.1.2 hz.1.2 (b.injOn hy.2 hz.2 e))
  have dn := derivative_of_injective ag hv hi
  have tg : Tendsto g (𝓝[≠] a x) (𝓝[≠] b (R x)) := by
    rw [← ge, tendsto_nhdsWithin_iff]
    refine ⟨ag.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hv, self_mem_nhdsWithin] with z hz hn
    exact fun e => hn (hi hz (mem_of_mem_nhds hv) e)
  have lim := (principal_limit hp r (R x)).comp tg
  have ds := hasDerivAt_iff_tendsto_slope.mp ag.differentiableAt.hasDerivAt
  have dt := ag.deriv.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {a x}ᶜ))
  have lf := ((lim.const_mul c).mul (dt.pow 2)).div ds dn
  have diff : Tendsto (fun z => (z - a x) * germCoeff q x z) (𝓝[≠] a x)
      (𝓝 (c * principal r (R x) * deriv g (a x) ^ 2 / deriv g (a x))) := by
    apply lf.congr'
    filter_upwards [germ_pull hR q r pull x g rfl tg, tg.eventually self_mem_nhdsWithin,
      self_mem_nhdsWithin] with z ez hz hn
    have nonzero := sub_ne_zero.mpr (show g z ≠ b (R x) from hz)
    have nz := sub_ne_zero.mpr (show z ≠ a x from hn)
    rw [ez, Pi.div_apply, Function.comp_apply, slope_def_field, ge]
    change c * ((g z - b (R x)) * _) * _ / _ = _
    field_simp
  have value := tendsto_nhds_unique (principal_limit hp' q x) diff
  change principal q x ≠ 0
  rw [value]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hc pole) (pow_ne_zero _ dn)) dn

namespace SphereQuadratic

variable {R : Y → Y} {d : ℕ} {P P' : Set Y}

/-- A positive generic degree rules out a constant rational function.
Infinite fibers would make the numerator proportional to the denominator. -/
theorem RationalDegree.finite (hR : RationalDegree R d) (y : Y) : (R ⁻¹' {y}).Finite := by
  classical
  obtain ⟨⟨_, p, q, hq, _, eq⟩, pos, card⟩ := hR
  have aux : {z : ℂ | R (z : Y) = y}.Finite := by
    induction y using OnePoint.rec with
    | infty =>
      refine q.roots.toFinset.finite_toSet.subset fun z hz => ?_
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hq).mpr
      by_contra ne
      change R (z : Y) = ∞ at hz
      simp [eq] at hz
      exact ne hz
    | coe w =>
      by_contra infinite
      have prop : p = Polynomial.C w * q := by
        apply Polynomial.eq_of_infinite_eval_eq
        apply Set.Infinite.mono _ infinite
        intro z hz
        change R (z : Y) = (w : Y) at hz
        rw [eq] at hz
        split at hz
        · exact (OnePoint.infty_ne_coe w hz).elim
        · rename_i hn
          change p.eval z = _
          rw [Polynomial.eval_mul, Polynomial.eval_C]
          exact (div_eq_iff hn).mp (OnePoint.coe_injective hz)
      have : Infinite Y := Infinite.of_injective OnePoint.some OnePoint.coe_injective
      obtain ⟨v, hv, out⟩ := (card.and
        (((finite_singleton (R ∞)).insert (w : Y)).insert ∞).eventually_cofinite_notMem).exists
      obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (hv.symm ▸ pos.ne')
      change R x = v at hx
      subst v
      induction x using OnePoint.rec with
      | infty => exact out (by simp)
      | coe z =>
        rw [eq] at out
        split at out
        · exact out (by simp)
        · rename_i hn
          exact out (by simp [prop, hn])
  refine ((aux.image OnePoint.some).insert ∞).subset ?_
  intro x hx
  induction x using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z => exact Or.inr ⟨z,hx,rfl⟩

/-- An analytic function away from finitely many points that is real
almost everywhere is constant on that punctured plane. -/
theorem real_rigid (u : ℂ → ℂ) (reg : ∀ᶠ z in cofinite, AnalyticAt ℂ u z)
    (real : ∀ᵐ z : ℂ, (u z).im = 0) : ∃ a, ∀ᶠ z in cofinite, u z = a := by
  let E := {z | ¬ AnalyticAt ℂ u z}
  have fin : E.Finite := eventually_cofinite.mp reg
  have anal : AnalyticOnNhd ℂ u Eᶜ := fun _ h => not_not.mp h
  have conn : IsConnected Eᶜ :=
    fin.countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have op := fin.isClosed.isOpen_compl
  have zero : EqOn (fun z => (u z).im) (fun _ => (0 : ℝ)) Eᶜ :=
    Measure.eqOn_of_ae_eq (μ := volume) (ae_restrict_of_ae real)
      (Complex.continuous_im.comp_continuousOn anal.continuousOn) continuousOn_const
      (by rw [op.interior_eq]; exact subset_closure)
  obtain ⟨z, hz⟩ := conn.nonempty
  have eq := (anal z hz).eventually_constant_or_nhds_le_map_nhds.resolve_right (by
    intro h
    have seen : ∀ᶠ w in 𝓝 (u z), w.im = 0 := by
      apply Eventually.filter_mono h
      rw [eventually_map]
      exact eventually_of_mem (op.mem_nhds hz) fun _ hx => zero hx
    have hm : 𝓝 (u z).im ≤ Filter.map Complex.im (𝓝 (u z)) :=
      Complex.isOpenMap_im.nhds_le _
    have all : ∀ᶠ y in 𝓝 (u z).im, y = 0 := Eventually.filter_mono hm
      (eventually_map.mpr seen)
    have all' := all.filter_mono (nhdsWithin_le_nhds (s := {(u z).im}ᶜ))
    obtain ⟨t, ht, ne⟩ := (all'.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    exact ne (ht.trans (show (u z).im = 0 from zero hz).symm))
  exact ⟨u z, eventually_of_mem fin.compl_mem_cofinite fun _ hx =>
    anal.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const conn.isPreconnected hz eq hx⟩

/-- Logarithmic derivative of a holomorphic germ at a zero of finite order. -/
theorem logarithmic_limit {g : ℂ → ℂ} {a : ℂ} (ag : AnalyticAt ℂ g a)
    (reg : ∀ᶠ z in 𝓝[≠] a, g z ≠ g a) :
    ∃ n : ℕ, 0 < n ∧ Tendsto (fun z => (z - a) * deriv g z / (g z - g a))
      (𝓝[≠] a) (𝓝 (n : ℂ)) := by
  have an : AnalyticAt ℂ (fun z => g z - g a) a := ag.sub analyticAt_const
  obtain ⟨n, h, ah, nz, eq⟩ := an.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr (by
    intro he
    obtain ⟨z, hz, ne⟩ := ((he.filter_mono nhdsWithin_le_nhds).and reg).exists
    exact ne (sub_eq_zero.mp hz))
  simp only [smul_eq_mul] at eq
  have pos : 0 < n := by
    by_contra! hn
    have e := eq.self_of_nhds
    simp [Nat.eq_zero_of_le_zero hn, nz.symm] at e
  have hc : ContinuousAt (fun z => (n : ℂ) + (z - a) * deriv h z / h z) a :=
    continuousAt_const.add (((continuousAt_id.sub continuousAt_const).mul
      ah.deriv.continuousAt).div ah.continuousAt nz)
  refine ⟨n, pos, ?_⟩
  have lim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  simp only [sub_self, zero_mul, zero_div, add_zero] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin, (eventually_eventually_nhds.mpr eq).filter_mono
    nhdsWithin_le_nhds, ah.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    ah.continuousAt.eventually_ne nz |>.filter_mono nhdsWithin_le_nhds,
    ag.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z hz e ha hn hz'
  have E : (fun w => g w - g a) =ᶠ[𝓝 z] fun w => (w-a)^n * h w := e
  have en := E.deriv_eq
  rw [(hz'.differentiableAt.hasDerivAt.sub_const _).deriv,
    ((((hasDerivAt_id' z).sub_const a).fun_pow n).fun_mul ha.differentiableAt.hasDerivAt).deriv]
    at en
  have ne := sub_ne_zero.mpr (show z ≠ a from hz)
  rw [en, show g z - g a = (z-a)^n * h z from E.self_of_nhds, mul_one, show (z-a)^n = (z-a)^(n-1) * (z-a) from
    (pow_sub_one_mul pos.ne' (z-a)).symm]
  field_simp

/-- Principal parts of integrable quadratic differentials under arbitrary
finite pullback. The extra derivative factor vanishes on ramified sheets. -/
theorem principal_pull (hR : RationalDegree R d)
    (hp : P.Finite) (hp' : P'.Finite) (q : Q P') (r : Q P) {c : ℂ}
    (pull : ∀ᶠ z : ℂ in cofinite, coeff q z =
      c * coeff r (south (R ↑z)) * localDeriv R ↑z ^ 2) (x : Y) :
    ∃ n : ℕ, 0 < n ∧ principal q x =
      c * principal r (R x) * (n : ℂ) * localDeriv R x := by
  let a := chartAt ℂ x
  let b := chartAt ℂ (R x)
  let g := b ∘ R ∘ a.symm
  have ax : x ∈ a.source := mem_chart_source _ _
  have bx : R x ∈ b.source := mem_chart_source _ _
  have ag : AnalyticAt ℂ g (a x) := analyticInCharts
    (p := x) (q := R x) hR.1.mdifferentiable ax bx
  have ge : g (a x) = b (R x) := by simp [g, a.left_inv ax]
  have ht : Tendsto a.symm (𝓝 (a x)) (𝓝 x) :=
    by simpa only [a.left_inv ax] using (a.continuousAt_symm (a.map_source ax)).tendsto
  have off : (R ⁻¹' {R x} \ {x})ᶜ ∈ 𝓝 x :=
    (hR.finite _).sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  have reg : ∀ᶠ z in 𝓝[≠] a x, g z ≠ g (a x) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ht off),
      nhdsWithin_le_nhds (a.open_target.mem_nhds (a.map_source ax)),
      nhdsWithin_le_nhds ((hR.1.1.continuousAt.tendsto.comp ht) (b.open_source.mem_nhds bx))]
      with z hn out az bz
    intro e
    apply out
    exact ⟨b.injOn bz bx (e.trans ge), fun he => hn
      ((a.right_inv az).symm.trans (congrArg a (show a.symm z = x from he)))⟩
  have tg : Tendsto g (𝓝[≠] a x) (𝓝[≠] b (R x)) := by
    rw [← ge, tendsto_nhdsWithin_iff]
    exact ⟨ag.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, reg⟩
  obtain ⟨n, pos, loglim⟩ := logarithmic_limit ag reg
  have lim := (principal_limit hp r (R x)).comp tg
  have dt := ag.deriv.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {a x}ᶜ))
  have lf := ((lim.const_mul c).mul loglim).mul dt
  refine ⟨n, pos, tendsto_nhds_unique (principal_limit hp' q x) (lf.congr' ?_)⟩
  filter_upwards [germ_pull hR.1 q r pull x g rfl tg, reg] with z ez hz
  have nonzero := sub_ne_zero.mpr hz
  change c * ((g z - b (R x)) * _) * _ * _ = _
  rw [ez, ← ge]
  field_simp
  ring

theorem pull_phase_bound (R : Y → Y) (r : Q P) (z : ℂ) :
    ‖beltramiPull R (phase ∘ coeff r) z‖ ≤ 1 := by
  rw [beltramiPull, norm_div, norm_mul, Complex.norm_conj, mul_div_assoc]
  by_cases h : localDeriv R ↑z = 0
  · simp [h]
  rw [div_self (norm_ne_zero_iff.mpr h), mul_one]
  exact phase_bound _

/-- Equality of a supporting real functional with the complex norm
forces the product to be a nonnegative real number. -/
theorem support_sharp (u v : ℂ) (bound : ‖u‖ ≤ 1) (eq : (u*v).re = ‖v‖) :
    u * v = (‖v‖ : ℂ) := by
  have le : ‖u * v‖ ≤ ‖v‖ := by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) bound
  have sq := pow_le_pow_left₀ (norm_nonneg _) le 2
  rw [Complex.sq_norm, Complex.normSq_apply, eq] at sq
  exact Complex.ext eq (by simp only [Complex.ofReal_im]; nlinarith)

theorem norming_ratio {q r v : ℂ}
    (eq : phase r * starRingEnd ℂ v / v * q = (‖q‖ : ℂ)) :
    (r * v^2 / q).im = 0 := by
  by_cases nq : q = 0
  · simp [nq]
  by_cases nv : v = 0
  · simp [nv]
  have aux : (‖q‖ : ℂ) * r * v^2 = (‖r‖ : ℂ) * (‖v‖ : ℂ)^2 * q := by
    rw [← eq, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self, ← phase_mul r]
    field_simp
  have form : r * v^2 / q = ((‖r‖ * ‖v‖^2 / ‖q‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
    have ne : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr nq
    field_simp
    linear_combination aux
  rw [form, Complex.ofReal_im]

end SphereQuadratic

namespace SphereQuadratic.AreaFormula
open TopologicalSpace
variable {R : Y → Y} {d : ℕ} {P P' : Set Y}

theorem det (R : Y → Y) (z : ℂ) :
    |(jac R z).det| = Complex.normSq (localDeriv R z) := by
  simp [jac, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, abs_of_nonneg (Complex.normSq_nonneg _)]

/-- A countable disjoint measurable partition of the ordinary affine
sheets. Critical points make a zero contribution in the integral. -/
theorem partition (hR : RationalDegree R d) :
    ∃ s : ℕ → Set ℂ, (∀ i, MeasurableSet (s i)) ∧
      Pairwise (Function.onFun Disjoint s) ∧
      (∀ i, InjOn (affine R) (s i)) ∧ (∀ i, ∀ z ∈ s i, R z ≠ ∞) ∧
      ∀ z : ℂ, R z ≠ ∞ → localDeriv R z ≠ 0 → z ∈ ⋃ i, s i := by
  let S := {s ∈ countableBasis ℂ | InjOn (affine R) s ∧ ∀ z ∈ s, R z ≠ ∞}
  have cnt : S.Countable := (countable_countableBasis ℂ).mono (fun _ h => h.1)
  obtain ⟨u,eu⟩ := (cnt.insert ∅).exists_eq_range ⟨∅,Or.inl rfl⟩
  have sub (i) : u i ∈ insert ∅ S := eu.symm ▸ mem_range_self i
  have me (i) : MeasurableSet (u i) := by
    rcases sub i with he|h
    · rw [he]; exact MeasurableSet.empty
    exact (isOpen_of_mem_countableBasis h.1).measurableSet
  refine ⟨disjointed u, MeasurableSet.disjointed me, disjoint_disjointed _,?_,?_,?_⟩
  · intro i
    apply InjOn.mono (disjointed_le u i)
    rcases sub i with he|h
    · rw [he]; exact injOn_empty _
    exact h.2.1
  · intro i z hz
    have mem := disjointed_le u i hz
    rcases sub i with he|h
    · rw [he] at mem; exact mem.elim
    exact h.2.2 _ mem
  · intro z hz nz
    have a := (der hR.1 z hz).eventually_left_inverse nz
    have b : ∀ᶠ t : ℂ in 𝓝 z, R t ≠ ∞ :=
      (hR.1.1.comp OnePoint.continuous_coe).continuousAt.eventually_ne hz
    obtain ⟨v,hv,zv,ve⟩ := (isBasis_countableBasis ℂ).mem_nhds_iff.mp (a.and b)
    have inj : InjOn (affine R) v := by
      intro x hx y hy e
      exact (ve hx).1.symm.trans ((congrArg _ e).trans (ve hy).1)
    have vv : v ∈ insert ∅ S := Or.inr ⟨hv,inj,fun _ hx => (ve hx).2⟩
    rw [eu] at vv
    obtain ⟨i,rfl⟩ := vv
    rw [iUnion_disjointed]
    exact mem_iUnion.mpr ⟨i,zv⟩

def src (R : Y → Y) (q : Q P') (μ : ℂ → ℂ) (k z : ℂ) : ℝ :=
  (k * beltramiPull R μ z * coeff q z).re

theorem src_integrable (hR : RationalDegree R d) (hp' : P'.Finite)
    (q : Q P') (μ : ℂ → ℂ) (bd : TestField μ) (k : ℂ) :
    Integrable (src R q μ k) := by
  obtain ⟨⟨B,hB⟩,mb⟩ := bd
  have off : ∀ᶠ z : ℂ in cofinite, R z ≠ ∞ :=
    ((hR.finite ∞).preimage OnePoint.coe_injective.injOn).eventually_cofinite_notMem
  have mr : Measurable (affine R) := measurable_of_countable_not_continuousAt
    (eventually_cofinite.mp (off.mono fun z h => (affine_analytic hR.1.mdifferentiable z h).continuousAt)).countable
  have md : Measurable (fun z : ℂ => localDeriv R z) := measurable_of_countable_not_continuousAt
    (eventually_cofinite.mp (off.mono fun z h => (localDeriv_analytic hR.1 z h).continuousAt)).countable
  have mq : Measurable (coeff q) := by
    rw [show coeff q = _ from funext (coeff_nodes hp' q)]
    fun_prop
  apply ((External.simple_poles_integrable hp' q).const_mul (‖k‖ * B)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold src beltramiPull
    fun_prop
  · refine Eventually.of_forall fun z => ?_
    have b : ‖beltramiPull R μ z‖ ≤ B := by
      rw [beltramiPull, norm_div, norm_mul, Complex.norm_conj, mul_div_assoc]
      by_cases h : localDeriv R ↑z = 0
      · simp [h]; exact (norm_nonneg _).trans (hB 0)
      rw [div_self (norm_ne_zero_iff.mpr h), mul_one]
      exact hB _
    exact (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul, norm_mul]; gcongr)


def contribution (R : Y → Y) (q : Q P') (μ : ℂ → ℂ) (k w : ℂ) (x : Y) :=
  (k * μ w * (coeff q (south x) / localDeriv R x ^ 2)).re

open scoped Classical in
def dst (hR : RationalDegree R d) (q : Q P') (μ : ℂ → ℂ) (k : ℂ) (s : Set ℂ) (w : ℂ) :=
  ∑ x ∈ (hR.finite w).toFinset, if x ∈ OnePoint.some '' s then contribution R q μ k w x else 0

theorem dst_off (hR : RationalDegree R d) (q : Q P') (μ : ℂ → ℂ) (k : ℂ) (s : Set ℂ)
    (w : ℂ) (hw : w ∉ affine R '' s) : dst hR q μ k s w = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro x hx
  apply ite_eq_right
  rintro ⟨u,hu,rfl⟩
  have e : R u = w := (hR.finite w).mem_toFinset.mp hx
  exact hw ⟨u,hu,by rw [affine,e,south_coe]⟩

theorem dst_eq (hR : RationalDegree R d) (q : Q P') (μ : ℂ → ℂ) (k : ℂ)
    {s : Set ℂ} (inj : InjOn (affine R) s) (fin : ∀ z ∈ s, R z ≠ ∞)
    (z : ℂ) (hz : z ∈ s) :
    |(jac R z).det| • dst hR q μ k s (affine R z) = src R q μ k z := by
  classical
  have ez : R z = (affine R z : Y) :=
    (south.left_inv (show R z ∈ south.source by rw [south_source]; exact fin z hz)).symm
  rw [dst, Finset.sum_eq_single_of_mem (z : Y) ((hR.finite _).mem_toFinset.mpr ez),
    ite_eq_left (mem_image_of_mem _ hz), contribution, south_coe, det, smul_eq_mul,
    ← Complex.re_ofReal_mul, Complex.normSq_eq_conj_mul_self,src,beltramiPull]
  · by_cases hn : localDeriv R z = 0
    · simp [hn]
    apply congrArg Complex.re
    field_simp
  · intro x hx ne
    apply ite_eq_right
    rintro ⟨u,hu,rfl⟩
    have e : R u = (affine R z : Y) := (hR.finite _).mem_toFinset.mp hx
    exact ne (congrArg OnePoint.some (inj hu hz (by rw [affine,e,south_coe])))

/-- The real change of variables theorem on one injective Borel piece.
Apply it also to the absolute value to justify summing the integrals. -/
theorem piece (hR : RationalDegree R d) (q : Q P') (μ : ℂ → ℂ) (k : ℂ)
    (int : Integrable (src R q μ k)) {s : Set ℂ} (me : MeasurableSet s)
    (inj : InjOn (affine R) s) (fin : ∀ z ∈ s, R z ≠ ∞) :
    Integrable (dst hR q μ k s) ∧
    (∫ w, dst hR q μ k s w) = (∫ z in s, src R q μ k z) ∧
    (∫ w, ‖dst hR q μ k s w‖) = (∫ z in s, ‖src R q μ k z‖) := by
  have df (z) (hz : z ∈ s) : HasFDerivWithinAt (affine R) (jac R z) s z :=
    ((der hR.1 z (fin z hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have supp : Function.support (dst hR q μ k s) ⊆ affine R '' s :=
    fun w hw => by_contra fun hn => hw (dst_off hR q μ k s w hn)
  have id (z : ℂ) (hz : z ∈ s) := dst_eq hR q μ k inj fin z hz
  refine ⟨?_,?_,?_⟩
  · rw [← integrableOn_iff_integrable_of_support_subset supp,
      integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume me df inj]
    exact int.integrableOn.congr_fun (fun z hz => (id z hz).symm) me
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (dst_off hR q μ k s),
      integral_image_eq_integral_abs_det_fderiv_smul volume me df inj]
    exact setIntegral_congr_fun me id
  · have off : ∀ w ∉ affine R '' s, ‖dst hR q μ k s w‖ = 0 :=
      fun w hw => by rw [dst_off hR q μ k s w hw,norm_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero off,
      integral_image_eq_integral_abs_det_fderiv_smul volume me df inj]
    apply setIntegral_congr_fun me
    intro z hz
    simpa only [norm_mul, Real.norm_of_nonneg (abs_nonneg _), smul_eq_mul] using
      congrArg norm (id z hz)


theorem dst_sum (hR : RationalDegree R d) (hp : P.Finite) (q : Q P') (r : Q P) (push : Push R q r)
    (μ : ℂ → ℂ) (k : ℂ) (s : ℕ → Set ℂ) (dis : Pairwise (Function.onFun Disjoint s))
    (cov : ∀ z : ℂ, R z ≠ ∞ → localDeriv R z ≠ 0 → z ∈ ⋃ i, s i) :
    ∀ᵐ w : ℂ, (∑' i, dst hR q μ k (s i) w) = (k * μ w * coeff r w).re := by
  classical
  apply ae_of_cofinite
  have avoid : ∀ᶠ w : ℂ in cofinite, (w : Y) ∉ insert (R ∞) P :=
    OnePoint.coe_injective.tendsto_cofinite.eventually
      (hp.insert (R ∞)).eventually_cofinite_notMem
  filter_upwards [avoid,push] with w out he
  have hw : (w : Y) ≠ R ∞ := fun h => out (Or.inl h)
  rw [he, finsum_mem_eq_finite_toFinset_sum _ (hR.finite w),Finset.mul_sum,Complex.re_sum]
  apply HasSum.tsum_eq
  unfold dst
  apply hasSum_sum
  intro x hx
  have e : R x = (w : Y) := (hR.finite w).mem_toFinset.mp hx
  obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp (show x ≠ ∞ from fun h => hw
    (e.symm.trans (congrArg R h)))
  by_cases zero : localDeriv R z = 0
  · simp [contribution, zero]
  obtain ⟨j,hj⟩ := mem_iUnion.mp (cov z (by rw [e]; exact OnePoint.coe_ne_infty w) zero)
  apply (hasSum_ite_eq j (contribution R q μ k w z)).congr_fun
  intro i
  by_cases ij : i = j
  · subst i
    simp [hj]
  have hn : z ∉ s i := fun h => disjoint_left.mp (dis ij) h hj
  simp [ij,hn]

end SphereQuadratic.AreaFormula

open SphereQuadratic.AreaFormula in
/-- Weighted area formula for finite rational maps. In affine coordinates
the Jacobian is |R'|² and the trace contains the factors 1/(R')².
This applies to arbitrary test fields, with no equality-of-norms
hypothesis or dynamical restriction. -/
theorem External.trace_change_variables {R : Y → Y} {d : ℕ} (hR : RationalDegree R d)
    {P P' : Set Y} (hp : P.Finite) (hp' : P'.Finite) (q : Q P') (r : Q P)
    (push : Push R q r) (μ : ℂ → ℂ) (bd : TestField μ) (k : ℂ) :
    test q (beltramiPull R μ) k = test r μ k := by
  classical
  obtain ⟨s,me,dis,inj,fin,cov⟩ := partition hR
  have h := src_integrable hR hp' q μ bd k
  have part (i) := piece hR q μ k h (me i) (inj i) (fin i)
  have zero : ∀ᵐ z : ℂ, z ∉ ⋃ i, s i → src R q μ k z = 0 := by
    apply ae_of_cofinite
    filter_upwards [((hR.finite ∞).preimage OnePoint.coe_injective.injOn).eventually_cofinite_notMem]
      with z hz hn
    have nz : localDeriv R z = 0 := by_contra fun h => hn (cov z hz h)
    simp [src,beltramiPull,nz]
  have summ : Summable fun i => ∫ w, ‖dst hR q μ k (s i) w‖ := by
    simp_rw [fun i => (part i).2.2]
    exact (hasSum_integral_iUnion me dis h.norm.integrableOn).summable
  change (∫ z, src R q μ k z) = _
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero zero, integral_iUnion me dis h.integrableOn]
  simp_rw [fun i => (part i).2.1.symm]
  rw [integral_tsum_of_summable_integral_norm (fun i => (part i).1) summ]
  exact integral_congr_ae (dst_sum hR hp q r push μ k s dis cov)

namespace SphereQuadratic
variable {R : Y → Y} {d : ℕ} {P P' : Set Y}

/-- Equality of total masses leaves a zero nonnegative defect. Testing
against the norming phase of the output gives a real ratio a.e. -/
theorem real_ratio (hR : RationalDegree R d)
    (hp : P.Finite) (hp' : P'.Finite) (q : Q P') (r : Q P)
    (push : Push R q r) (he : dhNorm r = dhNorm q) (hne : dhNorm q ≠ 0) :
    ∀ᵐ z : ℂ, (coeff r (affine R z) * localDeriv R ↑z ^ 2 / coeff q z).im = 0 := by
  let μ := phase ∘ coeff r
  let v := beltramiPull R μ
  have trans := External.trace_change_variables hR hp hp' q r push μ
    (phase_test hp r (he ▸ hne)) 1
  have norm : area q ≠ 0 := fun h => hne (by simp [dhNorm, h])
  have ae : area r = area q := mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he
  have eq : (∫ z : ℂ, (v z * coeff q z).re) = area q := by
    rw [← ae]
    simpa only [test, μ, Function.comp_apply, one_mul, phase_mul, Complex.ofReal_re,
      area, v] using trans
  have g : Integrable (fun z => ‖coeff q z‖) := Classical.byContradiction fun h => norm (integral_undef h)
  have t : Integrable (fun z => (v z * coeff q z).re) :=
    Classical.byContradiction fun h => norm (eq.symm.trans (integral_undef h))
  have pos : 0 ≤ (fun z => ‖coeff q z‖ - (v z * coeff q z).re) := by
    intro z
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans (by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (pull_phase_bound R r z)))
  have zero := (integral_eq_zero_iff_of_nonneg pos (g.sub t)).mp (by
    rw [integral_sub g t, eq]; exact sub_self _)
  filter_upwards [zero] with z hz
  exact norming_ratio (support_sharp (v z) _ (pull_phase_bound R r z)
    (sub_eq_zero.mp hz).symm)

/-- The affine function of a positive degree rational map has finite
fibers even with the convention chosen for the south coordinate at ∞. -/
theorem RationalDegree.tendsto (hR : RationalDegree R d) :
    Tendsto (affine R) cofinite cofinite := by
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro b
  have fin := ((hR.finite ↑b).union (hR.finite ∞)).preimage
    (OnePoint.coe_injective.injOn (s := _))
  apply Set.Finite.to_subtype
  apply fin.subset
  intro z hz
  change south (R (z : Y)) = b at hz
  change R (z : Y) = (b : Y) ∨ R (z : Y) = ∞
  generalize R (z : Y) = y at hz ⊢
  induction y using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe w => exact Or.inl (congrArg OnePoint.some ((south_coe w).symm.trans hz))

theorem constant_ratio (hR : RationalDegree R d)
    (hp : P.Finite) (hp' : P'.Finite) (q : Q P') (r : Q P)
    (push : Push R q r) (he : dhNorm r = dhNorm q) (hne : dhNorm q ≠ 0) :
    ∃ c : ℂ, ∀ᶠ z : ℂ in cofinite, coeff q z ≠ 0 ∧
      coeff r (affine R z) * localDeriv R ↑z ^ 2 = c * coeff q z := by
  let u (z : ℂ) := coeff r (affine R z) * localDeriv R ↑z ^ 2 / coeff q z
  have reg : ∀ᶠ z in cofinite, AnalyticAt ℂ u z := by
    filter_upwards [coeff_regular hp' q hne, hR.tendsto.eventually (coeff_regular hp r (he ▸ hne)),
      ((hR.finite ∞).preimage OnePoint.coe_injective.injOn).eventually_cofinite_notMem]
      with z hq hr hz
    exact ((hr.1.comp (affine_analytic hR.1.mdifferentiable z hz)).mul
      ((localDeriv_analytic hR.1 z hz).pow 2)).div hq.1 hq.2
  obtain ⟨c, hc⟩ := real_rigid u reg (real_ratio hR hp hp' q r push he hne)
  refine ⟨c, ?_⟩
  filter_upwards [hc, coeff_regular hp' q hne] with z eq hq
  exact ⟨hq.2, (div_eq_iff hq.2).mp eq⟩

/-- Evaluate the constant on a generic fiber. The trace at a point
where the output is nonzero rules out zero proportionality. -/
theorem ratio_degree (hR : RationalDegree R d) (hp : P.Finite)
    (q : Q P') (r : Q P) (push : Push R q r) (hr : dhNorm r ≠ 0)
    {c : ℂ} (rel : ∀ᶠ z : ℂ in cofinite, coeff q z ≠ 0 ∧
      coeff r (affine R z) * localDeriv R ↑z ^ 2 = c * coeff q z) :
    c = (d : ℂ) := by
  classical
  let bad := (R '' (OnePoint.some '' {z | ¬(coeff q z ≠ 0 ∧
    coeff r (affine R z) * localDeriv R ↑z ^ 2 = c * coeff q z)})) ∪ {R ∞}
  have fb : bad.Finite := (((eventually_cofinite.mp rel).image _).image _).union
    (finite_singleton _)
  obtain ⟨w, eq, h, degree, out⟩ := (push.and ((coeff_regular hp r hr).and
    ((OnePoint.coe_injective.tendsto_cofinite.eventually hR.2.2).and
      ((fb.preimage OnePoint.coe_injective.injOn).eventually_cofinite_notMem)))).exists
  let W := R ⁻¹' {(w : Y)}
  have fw : W.Finite := hR.finite _
  have info (x : Y) (hx : x ∈ fw.toFinset) :
      coeff q (south x) ≠ 0 ∧ coeff r w * localDeriv R x ^ 2 = c * coeff q (south x) := by
    have hit : R x = ↑w := fw.mem_toFinset.mp hx
    induction x using OnePoint.rec with
    | infty => exact (out (Or.inr hit.symm)).elim
    | coe z =>
      have good : coeff q z ≠ 0 ∧
          coeff r (affine R z) * localDeriv R ↑z ^ 2 = c * coeff q z :=
        not_not.mp fun neg => out (Or.inl ⟨_, ⟨z, neg, rfl⟩, hit⟩)
      rwa [south_coe, ← show affine R z = w from by simp [affine, hit]]
  rw [finsum_mem_eq_finite_toFinset_sum _ fw] at eq
  have nz : c ≠ 0 := by
    intro hc
    apply h.2
    rw [eq]
    apply Finset.sum_eq_zero
    intro x hx
    have ex := (info x hx).2
    rw [hc, zero_mul] at ex
    rw [(mul_eq_zero.mp ex).resolve_left h.2, div_zero]
  have sum : c * coeff r w = ∑ _x ∈ fw.toFinset, coeff r w := by
    conv_lhs => rw [eq]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨ne, e⟩ := info x hx
    have dn : localDeriv R x ^ 2 ≠ 0 := fun he =>
      mul_ne_zero nz ne (e.symm.trans (by rw [he, mul_zero]))
    rw [← mul_div_assoc, ← e, mul_div_cancel_right₀ _ dn]
  rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card W fw,
    show W.ncard = d from degree] at sum
  exact mul_right_cancel₀ h.2 sum

end SphereQuadratic

/-- Lemma 1 in the proof of 3.3, p. 272. The equation is an identity of
meromorphic forms, checked off a finite set in the affine coordinate. -/
theorem lemma_3_1 {R : Y → Y} {d : ℕ} (hR : RationalDegree R d)
    {P P' : Set Y} (hp : P.Finite) (hp' : P'.Finite)
    (q : Q P') (r : Q P) (push : Push R q r)
    (he : dhNorm r = dhNorm q) (hne : dhNorm q ≠ 0) :
    (∀ᶠ z : ℂ in cofinite, coeff q z =
      (1 / (d : ℂ)) * coeff r (south (R ↑z)) * localDeriv R ↑z ^ 2) ∧
    R ⁻¹' (R '' poles q) ⊆ poles q ∪ ramification R := by
  obtain ⟨c, rel⟩ := constant_ratio hR hp hp' q r push he hne
  have cd := ratio_degree hR hp q r push (he ▸ hne) rel
  subst c
  have dn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR.2.1.ne'
  have pull : ∀ᶠ z : ℂ in cofinite, coeff q z =
      (1 / (d : ℂ)) * coeff r (south (R ↑z)) * localDeriv R ↑z ^ 2 := by
    filter_upwards [rel] with z hz
    rw [mul_assoc, ← show affine R z = south (R ↑z) from rfl, hz.2,
      ← mul_assoc, one_div, inv_mul_cancel₀ dn, one_mul]
  refine ⟨pull, ?_⟩
  rintro x ⟨y, hy, eq⟩
  obtain ⟨m, _, ey⟩ := principal_pull hR hp hp' q r pull y
  have pole : principal r (R x) ≠ 0 := by
    intro hz
    apply hy
    rw [ey, eq, hz]
    ring
  by_cases crit : localDeriv R x = 0
  · exact Or.inr crit
  obtain ⟨n, pos, ex⟩ := principal_pull hR hp hp' q r pull x
  apply Or.inl
  change principal q x ≠ 0
  rw [ex]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (one_div_ne_zero dn) pole)
    (Nat.cast_ne_zero.mpr pos.ne')) crit

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]

/-!
### Finite ramification counts

Two simplifications of the orbit-counting argument on pp. 272–273:
`P ∪ Ω` maps onto `P`, so the points of `P ∖ Z` already use at least
`#P − #Z` distinct preimages outside `f⁻¹(Z)`. Also, the hypothesis
on the inverse image is closed under unions, hence applies to `Z ∪ Z'`
whenever it applies to both. This avoids any choices of first-return times.
-/

/-- Count distinct critical points, retaining the equality condition. -/
theorem critical_count_of_sum (F : ThurstonMap S)
    (rh : ∑ x ∈ F.preimage_finite.toFinset, (F.localDegree x - 1) = 2 * (F.degree - 1)) :
    let Ω := {x | 1 < F.localDegree x}
    Ω.ncard ≤ 2 * (F.degree - 1) ∧
      (Ω.ncard = 2 * (F.degree - 1) → ∀ x ∈ Ω, F.localDegree x = 2) := by
  let Ω := {x | 1 < F.localDegree x}
  have sub : Ω ⊆ F.f ⁻¹' F.P := fun _ hx => criticalValue_mem hx
  have fin : Ω.Finite := F.preimage_finite.subset sub
  have sum : ∑ x ∈ fin.toFinset, (F.localDegree x - 1) = 2 * (F.degree - 1) := by
    rw [← rh]
    apply Finset.sum_subset (Finite.toFinset_mono sub)
    intro x _ hx
    have h : ¬ 1 < F.localDegree x := fun t => hx (fin.mem_toFinset.mpr t)
    omega
  have cnt : ∑ _ ∈ fin.toFinset, (1 : ℕ) = Ω.ncard := by
    simp [ncard_eq_toFinset_card _ fin]
  have le : ∀ x ∈ fin.toFinset, 1 ≤ F.localDegree x - 1 := by
    intro x hx
    have : 1 < F.localDegree x := fin.mem_toFinset.mp hx
    omega
  refine ⟨cnt.symm.le.trans ((Finset.sum_le_sum le).trans sum.le), ?_⟩
  intro e x hx
  have t := (Finset.sum_eq_sum_iff_of_le le).mp (cnt.trans (e.trans sum.symm))
    x (fin.mem_toFinset.mpr hx)
  omega

theorem critical_count (F : ThurstonMap S) :
    let Ω := {x | 1 < F.localDegree x}
    Ω.ncard ≤ 2 * (F.degree - 1) ∧
      (Ω.ncard = 2 * (F.degree - 1) → ∀ x ∈ Ω, F.localDegree x = 2) :=
  critical_count_of_sum F (External.riemann_hurwitz F)

/-- A purely dynamical upper bound on the number of distinct preimages. -/
theorem count_unweighted (F : ThurstonMap S) {Z : Set S} (hZ : Z ⊆ F.P)
    (h : F.f ⁻¹' Z ⊆ F.P ∪ {x | 1 < F.localDegree x}) :
    (F.f ⁻¹' Z).ncard + F.P.ncard ≤
      (F.P ∪ {x | 1 < F.localDegree x}).ncard + Z.ncard := by
  let Ω := {x | 1 < F.localDegree x}
  have fin : (F.P ∪ Ω).Finite :=
    F.pcf.union (F.preimage_finite.subset fun _ hx => criticalValue_mem hx)
  have sub : F.P \ Z ⊆ F.f '' ((F.P ∪ Ω) \ (F.f ⁻¹' Z)) := by
    rintro _ ⟨⟨x, hx, n, rfl⟩, hn⟩
    rw [Function.iterate_succ_apply'] at hn ⊢
    refine ⟨F.f^[n] x, ⟨?_, hn⟩, rfl⟩
    cases n with
    | zero => exact Or.inr hx
    | succ k => exact Or.inl ⟨x, hx, k, rfl⟩
  change (F.f ⁻¹' Z).ncard + F.P.ncard ≤ (F.P ∪ Ω).ncard + Z.ncard
  have a := (ncard_le_ncard sub ((fin.sdiff).image F.f)).trans
    (ncard_image_le (fin.sdiff))
  change F.f ⁻¹' Z ⊆ F.P ∪ Ω at h
  have b := ncard_sdiff_add_ncard_of_subset h fin
  have c := ncard_sdiff_add_ncard_of_subset hZ (show F.P.Finite from F.pcf)
  omega

/-- The upper bound is stable under union; record the extra equalities
in case of saturation for the second application of the bound. -/
theorem count_four_of_sum (F : ThurstonMap S)
    (rh : ∑ x ∈ F.preimage_finite.toFinset, (F.localDegree x - 1) = 2 * (F.degree - 1)) {Z : Set S} (hZ : Z ⊆ F.P)
    (h : F.f ⁻¹' Z ⊆ F.P ∪ {x | 1 < F.localDegree x}) :
    let Ω := {x | 1 < F.localDegree x}
    Z.ncard ≤ 4 ∧ (Z.ncard = 4 →
      (∀ x ∈ Ω, F.localDegree x = 2) ∧ F.f '' Ω ⊆ Z ∧ Disjoint F.P Ω ∧
        ((F.f ⁻¹' Z) \ Ω).ncard = 4) := by
  classical
  let Ω := {x | 1 < F.localDegree x}
  have sub : Ω ⊆ F.f ⁻¹' F.P := fun _ hx => criticalValue_mem hx
  have hs : F.f ⁻¹' Z ⊆ F.f ⁻¹' F.P := preimage_mono hZ
  have ha := F.preimage_finite.subset hs
  have e := count_over_set F (F.pcf.subset hZ) ha
  have d : ha.toFinset ⊆ F.preimage_finite.toFinset := Finite.toFinset_mono hs
  have rem := Finset.sum_sdiff (f := fun x => F.localDegree x - 1) d
  rw [rh] at rem
  have a := count_unweighted F hZ h
  change (F.f ⁻¹' Z).ncard + F.P.ncard ≤ (F.P ∪ Ω).ncard + Z.ncard at a
  have b := ncard_union_le F.P Ω
  have c : Ω.ncard ≤ 2 * (F.degree - 1) := (critical_count_of_sum F rh).1
  have hd := F.degree_ge_two
  constructor
  · apply Nat.le_of_mul_le_mul_left (c := F.degree - 1) _ (by omega)
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm _ 4]
    omega
  intro four
  rw [four, Nat.mul_comm _ 4] at e
  have eq : Ω.ncard = 2 * (F.degree - 1) := by omega
  have all : Ω ⊆ F.f ⁻¹' Z := by
    intro x hx
    by_contra hn
    have t : 0 < ∑ x ∈ F.preimage_finite.toFinset \ ha.toFinset, (F.localDegree x - 1) := by
      apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      refine ⟨x, Finset.mem_sdiff.mpr ⟨F.preimage_finite.mem_toFinset.mpr (sub hx),
        fun h' => hn (ha.mem_toFinset.mp h')⟩, ?_⟩
      change 1 < F.localDegree x at hx
      omega
    omega
  refine ⟨(critical_count_of_sum F rh).2 eq, image_subset_iff.mpr all, ?_, ?_⟩
  · exact (ncard_union_eq_iff (show F.P.Finite from F.pcf) (F.preimage_finite.subset sub)).mp (by omega)
  · change ((F.f ⁻¹' Z) \ Ω).ncard = 4
    have := ncard_sdiff_add_ncard_of_subset all ha
    omega

theorem count_four (F : ThurstonMap S) {Z : Set S} (hZ : Z ⊆ F.P)
    (h : F.f ⁻¹' Z ⊆ F.P ∪ {x | 1 < F.localDegree x}) :
    let Ω := {x | 1 < F.localDegree x}
    Z.ncard ≤ 4 ∧ (Z.ncard = 4 →
      (∀ x ∈ Ω, F.localDegree x = 2) ∧ F.f '' Ω ⊆ Z ∧ Disjoint F.P Ω ∧
        ((F.f ⁻¹' Z) \ Ω).ncard = 4) :=
  count_four_of_sum F (External.riemann_hurwitz F) hZ h

/-- If all critical points are simple and their forward orbits avoid
the critical set, every postcritical weight is two. -/
theorem weight_two_of_simple (F : ThurstonMap S)
    (simple : ∀ x ∈ {x | 1 < F.localDegree x}, F.localDegree x = 2)
    (disj : Disjoint F.P {x | 1 < F.localDegree x}) {y : S} (hy : y ∈ F.P) :
    F.weight y = 2 := by
  have dvd (z : S) (k : ℕ) : F.iterateDegree z k ∣ 2 := by
    induction k with
    | zero => simp [ThurstonMap.iterateDegree]
    | succ k ih =>
      rw [F.iterateDegree_succ]
      by_cases hc : 1 < F.localDegree (F.f^[k] z)
      · have hn : F.f^[k] z ∉ F.P := fun hp => disjoint_left.mp disj hp hc
        rw [F.iterateDegree_eq_one hn, simple _ hc, one_mul]
      · have hpos := (F.model (F.f^[k] z)).1
        rw [show F.localDegree (F.f^[k] z) = 1 by omega, mul_one]
        exact ih
  have hw : F.weight y ∣ 2 := F.weight_dvd (fun z k _ => dvd z k)
  have le := Nat.le_of_dvd (by decide : 0 < 2) hw
  have nz := Nat.pos_of_dvd_of_pos hw (by decide : 0 < 2)
  have := F.weight_on_P hy
  omega

/-- Lemma 2 (a)–(c) in the proof of 3.3, pp. 272–273.
All point counts here discard multiplicities. -/
theorem lemma_3_2_of_sum (F : ThurstonMap S)
    (rh : ∑ x ∈ F.preimage_finite.toFinset, (F.localDegree x - 1) = 2 * (F.degree - 1)) (Z : Set S) (hZ : Z ⊆ F.P)
    (h : F.f ⁻¹' Z ⊆ F.P ∪ {x | 1 < F.localDegree x}) :
    let Ω := {x | 1 < F.localDegree x}
    let Z' := (F.f ⁻¹' Z) \ Ω
    Z.ncard ≤ 4 ∧ (Z.ncard = 4 →
      (∀ x ∈ Ω, F.localDegree x = 2) ∧ F.f '' Ω ⊆ Z ∧ Disjoint Z Ω ∧
      ((F.f '' Z ⊆ Z ∧ Z = F.P ∧ ¬ F.HyperbolicOrbifold) ∨
        ¬ (F.f ⁻¹' Z' ⊆ F.P ∪ Ω))) := by
  let Ω := {x | 1 < F.localDegree x}
  let U := (F.f ⁻¹' Z) \ Ω
  refine ⟨(count_four_of_sum F rh hZ h).1, ?_⟩
  intro four
  obtain ⟨simple, vals, disj, card⟩ := (count_four_of_sum F rh hZ h).2 four
  refine ⟨simple, vals, disj.mono_left hZ, or_iff_not_imp_right.mpr ?_⟩
  intro hs
  have hu : F.f ⁻¹' U ⊆ F.P ∪ Ω := by_contra fun n => hs n
  have sub : U ⊆ F.P := fun _ hx => (h hx.1).resolve_right hx.2
  have hz := union_subset hZ sub
  have hcup : F.f ⁻¹' (Z ∪ U) ⊆ F.P ∪ Ω := union_subset h hu
  have bound := (count_four_of_sum F rh hz hcup).1
  have eq : Z = U := by
    have fin := F.pcf.subset hz
    exact (eq_of_subset_of_ncard_le subset_union_left (bound.trans_eq four.symm) fin).trans
      (eq_of_subset_of_ncard_le subset_union_right (bound.trans_eq card.symm) fin).symm
  have fwd : MapsTo F.f Z Z := fun x hx => (show x ∈ U from eq ▸ hx).1
  have all : Z = F.P := by
    apply Subset.antisymm hZ
    rintro _ ⟨x, hx, k, rfl⟩
    rw [Function.iterate_succ_apply]
    exact fwd.iterate k (vals (mem_image_of_mem _ hx))
  refine ⟨fwd.image_subset, all, ?_⟩
  rw [F.hyperbolic_four_iff (all ▸ four)]
  rintro ⟨x, hx, hn⟩
  exact hn (weight_two_of_simple F simple disj hx)

theorem lemma_3_2 (F : ThurstonMap S) (Z : Set S) (hZ : Z ⊆ F.P)
    (h : F.f ⁻¹' Z ⊆ F.P ∪ {x | 1 < F.localDegree x}) :
    let Ω := {x | 1 < F.localDegree x}
    let Z' := (F.f ⁻¹' Z) \ Ω
    Z.ncard ≤ 4 ∧ (Z.ncard = 4 →
      (∀ x ∈ Ω, F.localDegree x = 2) ∧ F.f '' Ω ⊆ Z ∧ Disjoint Z Ω ∧
      ((F.f '' Z ⊆ Z ∧ Z = F.P ∧ ¬ F.HyperbolicOrbifold) ∨
        ¬ (F.f ⁻¹' Z' ⊆ F.P ∪ Ω))) :=
  lemma_3_2_of_sum F (External.riemann_hurwitz F) Z hZ h

/-- The pole condition of Lemma 2 cannot hold twice in succession if
the orbifold is hyperbolic and the last set has at least four points. -/
theorem no_double_equality_of_sum (F : ThurstonMap S)
    (rh : ∑ x ∈ F.preimage_finite.toFinset, (F.localDegree x - 1) = 2 * (F.degree - 1)) (hyp : F.HyperbolicOrbifold)
    {Z U : Set S} (hz : Z ⊆ F.P) (hu : U ⊆ F.P) (four : 4 ≤ Z.ncard)
    (lift : F.f ⁻¹' Z ⊆ U ∪ {x | 1 < F.localDegree x})
    (next : F.f ⁻¹' U ⊆ F.P ∪ {x | 1 < F.localDegree x}) : False := by
  have h := lift.trans (union_subset_union_left _ hu)
  obtain ⟨le, eq⟩ := lemma_3_2_of_sum F rh Z hz h
  have alt := (eq (le_antisymm le four)).2.2.2
  rcases alt with case1|case2
  · exact case1.2.2 hyp
  · apply case2
    apply Subset.trans _ next
    apply preimage_mono
    exact fun _ hx => (lift hx.1).resolve_right hx.2

theorem no_double_equality (F : ThurstonMap S) (hyp : F.HyperbolicOrbifold)
    {Z U : Set S} (hz : Z ⊆ F.P) (hu : U ⊆ F.P) (four : 4 ≤ Z.ncard)
    (lift : F.f ⁻¹' Z ⊆ U ∪ {x | 1 < F.localDegree x})
    (next : F.f ⁻¹' U ⊆ F.P ∪ {x | 1 < F.localDegree x}) : False :=
  no_double_equality_of_sum F (External.riemann_hurwitz F) hyp hz hu four lift next

variable [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
  [CompactSpace S] [OrientedSurface S]

namespace SphereQuadratic

def point (F : ThurstonMap S) (A : Frame S) : TeichmullerSpace S F.P :=
  TeichmullerSpace.mk (A.pos.marked F.P)

/-- One square of Proposition 2.2 with a specified rational coordinate map. -/
def Square (F : ThurstonMap S) (A B : Frame S) (R : Y → Y) : Prop :=
  RationalOnSphere R ∧ ∀ x, R (B.a x) = A.a (F.f x)

/-- Identify the source of this square with the pullback point by v3. -/
theorem Square.sigma {F : ThurstonMap S} {A B : Frame S} {R : Y → Y}
    (sq : Square F A B R) : F.sigma (point F A) = point F B :=
  (F.sigma_sphere_iff A.pos B.pos).mpr
    ⟨B.a, R, B.pos, sq.1, ⟨ContinuousMap.HomotopyRel.refl _ _, fun _ => B.a.isHomeomorph⟩,
      sq.2⟩

end SphereQuadratic

/-- The covering and forgetting arguments use the extremal map in a
specific relative isotopy class. Its restriction to a smaller marking
set has exactly the same modulus bound. -/
theorem _root_.Surface.FiniteType.forget_nonexpanding {P Q : Set S} (sub : P ⊆ Q) (fin : Q.Finite) (ft : Surface.HasFiniteType S)
    (x y : TeichmullerSpace S Q) :
    Surface.FiniteType.distance (TeichmullerSpace.forget sub x) (TeichmullerSpace.forget sub y) ≤
      Surface.FiniteType.distance x y := by
  obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S Q) x
  obtain ⟨N,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S Q) y
  let := N.topology
  obtain ⟨h,qc,_,iso⟩ := (External.teich_extremal fin ft M N _).2 le_rfl
  have bd := (External.teich_extremal (fin.subset sub) ft (M.remark P) (N.remark P) _).1
    h qc (iso.mono sub)
  exact le_of_mul_le_mul_left (Real.exp_le_exp.mp bd) (by norm_num : (0:ℝ) < 2)

/-- Specialization to the two explicit markings used for rational squares. -/
theorem sphere_extremal (F : ThurstonMap S) (A B : Frame S) :
    ∃ (K : ℝ) (h : Y ≃ₜ Y), RingQC K h ∧
      SurfaceIsotopicRel (A.a.trans h).toContinuousMap B.a.toContinuousMap F.P := by
    obtain ⟨h,qc,orient,iso⟩ :=
      (External.teich_extremal F.pcf (Or.inl F.sphere) (A.pos.marked F.P) (B.pos.marked F.P) _).2 le_rfl
    change Y ≃ₜ Y at h
    change IsOrientationPreservingMarking (A.a.trans h) at orient
    have ah : PositiveMarking (A.a.trans h) :=
      (marking_iff _).mp orient south (Or.inl rfl)
    have pos := ((Positive.of_marking A.pos).symm.trans (Positive.of_marking ah)).marking
    have eq : A.a.symm.trans (A.a.trans h) = h := by
      ext1 x
      simp
    rw [eq] at pos
    exact ⟨_,h,RingQC.ofFT qc pos,iso⟩


namespace SphereQuadratic

/-- On a finite-dimensional linear graph satisfying pointwise
nonexpansion, the product unit sphere is the unit sphere of the
first coordinate. Maximize the norm of the second projection there. -/
theorem graph_bound {X Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Z]
    [NormedSpace ℂ X] [NormedSpace ℂ Z]
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ Z]
    (G : Submodule ℂ (X × Z)) (h : ∀ p : G, ‖p.val.2‖ ≤ ‖p.val.1‖) :
    ∃ k : ℝ, 0 ≤ k ∧ k ≤ 1 ∧
      (∀ x y, (x, y) ∈ G → ‖y‖ ≤ k * ‖x‖) ∧
      (k ≠ 0 → ∃ x y, (x, y) ∈ G ∧ ‖x‖ ≠ 0 ∧ ‖y‖ = k * ‖x‖) := by
  let := FiniteDimensional.proper ℂ G
  have fn (p : G) : ‖p.val.1‖ = ‖p‖ := by
    rw [← Submodule.norm_coe, Prod.norm_def, max_eq_left (h p)]
  have unit (p : G) (hp : p ≠ 0) :
      (‖p‖ : ℂ)⁻¹ • p ∈ Metric.sphere (0 : G) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℂ) hp
  by_cases ne : (Metric.sphere (0 : G) 1).Nonempty
  · obtain ⟨p, hp, mx⟩ := (isCompact_sphere (0 : G) 1).exists_isMaxOn ne
      (show Continuous (fun p : G => ‖p.val.2‖) by fun_prop).continuousOn
    rw [Metric.mem_sphere, dist_zero_right] at hp
    have one := (fn p).trans hp
    refine ⟨‖p.val.2‖, norm_nonneg _, (h p).trans_eq one, ?_,
      fun _ => ⟨_, _, p.property, by rw [one]; exact one_ne_zero, by rw [one, mul_one]⟩⟩
    intro x y xy
    let q : G := ⟨(x,y),xy⟩
    change ‖q.val.2‖ ≤ _ * ‖q.val.1‖
    rw [fn q]
    by_cases hq : q = 0
    · simp [hq]
    have le : ‖(((‖q‖ : ℂ)⁻¹ • q : G).val).2‖ ≤ ‖p.val.2‖ := mx (unit q hq)
    rw [Submodule.coe_smul, Prod.smul_snd, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_le_iff₀ (norm_pos_iff.mpr hq),
      mul_comm] at le
    exact le
  · refine ⟨0, le_rfl, zero_le_one, ?_, fun h => (h rfl).elim⟩
    intro x y xy
    let q : G := ⟨(x,y),xy⟩
    have eq : q = 0 := by_contra fun hq => ne ⟨_, unit q hq⟩
    change ‖q.val.2‖ ≤ _
    simp [eq]

end SphereQuadratic

namespace SphereQuadratic
variable {P P' : Set Y} {R : Y → Y} {d : ℕ}

def traceGraph (hR : RationalDegree R d) (P P' : Set Y) :
    Submodule ℂ (Q P' × Q P) where
  carrier := {z | Push R z.1 z.2}
  zero_mem' := by
    change Push R (0 : Q P') (0 : Q P)
    simp [Push, coeff]
  add_mem' := by
    rintro ⟨q₁, r₁⟩ ⟨q₂, r₂⟩ (e₁ : Push R q₁ r₁) (e₂ : Push R q₂ r₂)
    change Push R (q₁+q₂) (r₁+r₂)
    filter_upwards [e₁, e₂] with w h₁ h₂
    simp only [coeff_add, add_div, finsum_mem_add_distrib (hR.finite ↑w), h₁, h₂]
  smul_mem' := by
    rintro c ⟨q,r⟩ (e : Push R q r)
    change Push R (c • q) (c • r)
    filter_upwards [e] with w h
    simp only [coeff_smul, mul_div_assoc, h, mul_finsum_mem]

/-- Test with the phase of the output and estimate the pulled-back
field pointwise by one. -/
theorem Push.nonexpanding (hR : RationalDegree R d) (hp : P.Finite) (hp' : P'.Finite)
    {q : Q P'} {r : Q P} (push : Push R q r) : dhNorm r ≤ dhNorm q := by
  by_cases hr : dhNorm r = 0
  · rw [hr]; exact dhNorm_nonneg _
  let μ := phase ∘ coeff r
  let v := beltramiPull R μ
  have trans := External.trace_change_variables hR hp hp' q r push μ (phase_test hp r hr) 1
  have eq : (∫ z : ℂ, (v z * coeff q z).re) = area r := by
    simpa only [test, μ, Function.comp_apply, one_mul, phase_mul, Complex.ofReal_re,
      area, v] using trans
  have t : Integrable (fun z => (v z * coeff q z).re) :=
    Classical.byContradiction fun h => hr (by rw [dhNorm, ← eq, integral_undef h, mul_zero])
  rw [dhNorm, dhNorm, ← eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply integral_mono t (External.simple_poles_integrable hp' _)
  intro z
  exact (Complex.re_le_norm _).trans (by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (pull_phase_bound R r z))

end SphereQuadratic

/-- The allowed input-output pairs form a linear graph. Compactness
of its unit sphere gives attainment even when some traces have poles
outside the specified target set. -/
theorem External.trace_bound {R : Y → Y} {d : ℕ} (hR : RationalDegree R d)
    {P P' : Set Y} (hp : P.Finite) (hp' : P'.Finite) :
    ∃ k : ℝ, 0 ≤ k ∧ k ≤ 1 ∧
      (∀ (q : Q P') (r : Q P), Push R q r → dhNorm r ≤ k * dhNorm q) ∧
      (k ≠ 0 → ∃ (q : Q P') (r : Q P), Push R q r ∧
        dhNorm q ≠ 0 ∧ dhNorm r = k * dhNorm q) := by
  let : Norm (Q P) := ⟨dhNorm⟩
  let : Norm (Q P') := ⟨dhNorm⟩
  let := NormedAddCommGroup.ofCore (dhCore hp)
  let := NormedAddCommGroup.ofCore (dhCore hp')
  let := NormedSpace.ofCore (dhCore hp)
  let := NormedSpace.ofCore (dhCore hp')
  let : FiniteDimensional ℂ (Q P) := (Polynomial.degreeLTEquiv ℂ _).symm.finiteDimensional
  let : FiniteDimensional ℂ (Q P') := (Polynomial.degreeLTEquiv ℂ _).symm.finiteDimensional
  exact graph_bound (traceGraph hR P P') (fun p => Push.nonexpanding hR hp hp' p.property)

section DoubleTrace

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [CompactSpace S]
  [OrientedSurface S]

variable {F : ThurstonMap S} {A B C : Frame S} {R T : Y → Y}

theorem SphereQuadratic.Square.fiber (sq : Square F A B R) (w : Y) :
    R ⁻¹' {w} = B.a '' (F.f ⁻¹' {A.a.symm w}) := by
  ext y
  obtain ⟨x, rfl⟩ := B.a.surjective y
  rw [mem_preimage, mem_singleton_iff, sq.2, ← A.a.eq_symm_apply,
    B.a.injective.mem_set_image]
  rfl

theorem SphereQuadratic.Square.degree (sq : Square F A B R) : RationalDegree R F.degree := by
  refine ⟨sq.1, (by have := F.degree_ge_two; omega), eventually_cofinite.mpr ?_⟩
  apply (F.pcf.image A.a).subset
  intro w hw
  by_contra hn
  have h : A.a.symm w ∉ F.P := fun h' => hn ⟨_, h', A.a.apply_symm_apply w⟩
  apply hw
  rw [sq.fiber, ncard_image_of_injective _ B.a.injective, F.card_fiber_off_P h]

/-- Compute the degree of the composite in rational charts directly from
ordinary fibers. This does not require a Thurston map for the iterate. -/
theorem SphereQuadratic.Square.comp_degree (sq : Square F A B R) (st : Square F B C T) :
    RationalDegree (R ∘ T) (F.degree * F.degree) := by
  have finite (w : Y) : (R ⁻¹' {w}).Finite := by
    rw [sq.fiber]
    exact (F.fiber_finite _).image _
  have finite' (w : Y) : (T ⁻¹' {w}).Finite := by
    rw [st.fiber]
    exact (F.fiber_finite _).image _
  refine ⟨rationalOnSphere_of_mdifferentiable (sq.1.mdifferentiable.comp st.1.mdifferentiable)
    ((finite ∞).preimage' (fun y _ => finite' y)), Nat.mul_pos sq.degree.2.1 sq.degree.2.1,
    eventually_cofinite.mpr ?_⟩
  apply (F.pcf.image A.a).subset
  intro w hw
  by_contra hn
  have h : A.a.symm w ∉ F.P := fun h' => hn ⟨_, h', A.a.apply_symm_apply w⟩
  let V := F.f ⁻¹' {A.a.symm w}
  have fv : V.Finite := F.fiber_finite _
  have fa : (F.f ⁻¹' V).Finite := fv.preimage' (fun y _ => F.fiber_finite y)
  have count := count_over_set F fv fa
  have zero : ∑ x ∈ fa.toFinset, (F.localDegree x - 1) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have he : F.f (F.f x) = A.a.symm w := fa.mem_toFinset.mp hx
    have off : F.f x ∉ F.P := fun hp => h (he ▸ F.mapsTo_P hp)
    rw [F.localDegree_one_off_preimage off, Nat.sub_self]
  have eq : (R ∘ T) ⁻¹' {w} = C.a '' (F.f ⁻¹' V) := by
    ext y
    obtain ⟨x, rfl⟩ := C.a.surjective y
    rw [mem_preimage, mem_singleton_iff, Function.comp_apply, st.2, sq.2,
      ← A.a.eq_symm_apply, C.a.injective.mem_set_image]
    rfl
  apply hw
  rw [eq, ncard_image_of_injective _ C.a.injective]
  rw [zero, add_zero, show V.ncard = F.degree from F.card_fiber_off_P h] at count
  exact count

/-- A simple sheet is injective on a neighborhood of its center. -/
theorem injective_sheet (F : ThurstonMap S) {x : S} (reg : ¬ 1 < F.localDegree x) :
    ∃ U ∈ 𝓝 x, InjOn F.f U := by
  have p := F.model x
  have pos := p.1
  rw [show F.localDegree x = 1 by omega] at p
  obtain ⟨_, a, b, _, _, _, _, _, _, near⟩ := p
  obtain ⟨U, sub, ho, hx⟩ := mem_nhds_iff.mp near
  refine ⟨U, ho.mem_nhds hx, ?_⟩
  intro y hy z hz eq
  apply a.injOn (sub hy).1 (sub hz).1
  simpa only [pow_one] using
    ((sub hy).2.2.symm.trans ((congrArg b eq).trans (sub hz).2.2))

theorem SphereQuadratic.Square.injective_sheet (sq : Square F A B R) {x : S}
    (reg : ¬ 1 < F.localDegree x) :
    ∃ U ∈ 𝓝 (B.a x), InjOn R U := by
  obtain ⟨V, v, inj⟩ := Surface.injective_sheet F reg
  refine ⟨B.a '' V, ?_, ?_⟩
  · rw [B.a.image_eq_preimage_symm]
    exact B.a.symm.continuous.continuousAt (by rwa [B.a.symm_apply_apply])
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ eq
    rw [sq.2, sq.2] at eq
    exact congrArg B.a (inj hy hz (A.a.injective eq))

/-- A pole of the output cannot lift along two ordinary sheets to an
unmarked point. To obtain the first-step condition separately, take
any preimage of a hypothetical unmarked intermediate point. Since
every critical value belongs to P, this extra sheet is ordinary. -/
theorem no_trace_equality (sq : Square F A B R) (st : Square F B C T)
    (hyp : F.HyperbolicOrbifold)
    (q : Q (C.a '' F.P)) (r : Q (A.a '' F.P))
    (push : Push (R ∘ T) q r) (hne : dhNorm q ≠ 0) (eq : dhNorm r = dhNorm q) :
    False := by
  have hp : (A.a '' F.P).Finite := F.pcf.image _
  have hp' : (C.a '' F.P).Finite := F.pcf.image _
  have deg := sq.comp_degree st
  have pull := (lemma_3_1 deg hp hp' q r push eq hne).1
  have pos := deg.2.1
  have nc : 1 / ((F.degree * F.degree : ℕ) : ℂ) ≠ 0 :=
    one_div_ne_zero (by exact_mod_cast pos.ne')
  let Z := A.a ⁻¹' poles r
  let Ω := {x | 1 < F.localDegree x}
  let U := (F.f ⁻¹' Z) \ Ω
  have hz : Z ⊆ F.P := by
    intro x hx
    exact A.a.injective.mem_set_image.mp (poles_subset r hx)
  have four : 4 ≤ Z.ncard := by
    rw [← ncard_image_of_injective Z A.a.injective, show A.a '' Z = poles r from
      image_preimage_eq _ A.a.surjective]
    exact four_poles hp r (eq ▸ hne)
  have next : F.f ⁻¹' U ⊆ F.P ∪ Ω := by
    intro x hx
    by_cases hc : x ∈ Ω
    · exact Or.inr hc
    obtain ⟨V, v, inj⟩ := st.injective_sheet hc
    obtain ⟨W, w, inj'⟩ := sq.injective_sheet hx.2
    have near : V ∩ T ⁻¹' W ∈ 𝓝 (C.a x) := by
      apply inter_mem v
      exact st.1.1.continuousAt (by rwa [st.2])
    have pole : (R ∘ T) (C.a x) ∈ poles r := by
      rw [Function.comp_apply, st.2, sq.2]
      exact hx.1
    have p := pull_pole_unramified deg.1 hp hp' q r nc pull near
      (inj'.comp (inj.mono inter_subset_left) fun _ h => h.2) pole
    exact Or.inl (C.a.injective.mem_set_image.mp (poles_subset q p))
  have hu : U ⊆ F.P := by
    intro y hy
    obtain ⟨x, rfl⟩ := map_onto F y
    rcases next hy with h|h
    · exact F.mapsTo_P h
    · exact criticalValue_mem h
  have rh := Ramification.sum_of_square F (b := B.a) A.pos sq.1.mdifferentiable sq.2
  apply no_double_equality_of_sum F rh hyp hz hu four _ next
  intro x hx
  by_cases hc : x ∈ Ω
  · exact Or.inr hc
  · exact Or.inl ⟨hx, hc⟩

end DoubleTrace

namespace SphereQuadratic

variable {P P' : Set Y}

/-- The unnormalized Cauchy transform. The scalar −1/π can be
absorbed into the choice of infinitesimal Beltrami representative. -/
def cauchyVelocity (μ : ℂ → ℂ) : Y → ℂ
  | ∞ => 0
  | (w : ℂ) => ∫ z : ℂ, μ z / (z-w)

private theorem integral_eval_re (f : ℂ → ℂ) (hf : Integrable f) :
    (∫ z : ℂ, (f z).re) = (∫ z : ℂ, f z).re := integral_re hf

/-- Partial fractions pair the vector field of a Beltrami variation with
the principal parts. No smoothness of the velocity at a pole is used. -/
theorem test_cauchy (hp : P.Finite) (q : Q P) (μ : ℂ → ℂ)
    (hi : ∀ w : ℂ, Integrable (fun z : ℂ => μ z / (z-w))) (k : ℂ) :
    test q μ k = (k * ∑ x ∈ hp.toFinset, principal q x * cauchyVelocity μ x).re := by
  classical
  let f (w z : ℂ) := (k * principal q w) * (μ z / (z-w))
  have integrable : ∀ w ∈ nodes hp, Integrable (f w) := fun w _ => (hi w).const_mul _
  have same : ∀ᵐ z : ℂ, k * μ z * coeff q z = ∑ w ∈ nodes hp, f w z := by
    have off : ∀ᵐ z : ℂ, z ∉ nodes hp :=
      ae_iff.mpr (by simpa using (nodes hp).finite_toSet.measure_zero (volume : Measure ℂ))
    filter_upwards [off] with z hz
    rw [partial_fractions hp q hz, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    dsimp [f]
    ring
  have eq : ∑ x ∈ hp.toFinset, principal q x * cauchyVelocity μ x =
      ∑ w ∈ nodes hp, principal q w * ∫ z : ℂ, μ z / (z-w) := by
    rw [split_nodes hp]
    split
    · rw [Finset.sum_insert (by simp), Finset.sum_image OnePoint.coe_injective.injOn,
        show cauchyVelocity μ ∞ = 0 from rfl, mul_zero, zero_add]
      rfl
    · rw [Finset.sum_image OnePoint.coe_injective.injOn]
      rfl
  rw [test, eq]
  trans ∫ z : ℂ, (∑ w ∈ nodes hp, f w z).re
  · apply integral_congr_ae
    filter_upwards [same] with z hz using congrArg Complex.re hz
  rw [integral_eval_re _ (integrable_finsetSum _ integrable), integral_finsetSum _ integrable]
  apply congrArg Complex.re
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  exact (integral_const_mul (μ := volume) (k * principal q w) (fun z : ℂ => μ z / (z-w))).trans
    (mul_assoc _ _ _)

/-- Two traces agree on the common regular values, hence their
polynomial numerators agree identically. -/
theorem Push.unique (hp : P.Finite) {q : Q P'} {r s : Q P} {R : Y → Y}
    (hr : Push R q r) (hs : Push R q s) : r = s := by
  have eq : ∀ᶠ z : ℂ in cofinite, r.val.eval z = s.val.eval z := by
    filter_upwards [hr, hs, (nodes hp).finite_toSet.eventually_cofinite_notMem] with z er es hz
    have e := er.trans es.symm
    rw [coeff_nodes hp, coeff_nodes hp] at e
    have ne : (∏ a ∈ nodes hp, (z - a)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr fun h => hz (h.symm ▸ ha)
    exact (div_left_inj₀ ne).mp e
  apply Subtype.ext
  apply Polynomial.eq_of_infinite_eval_eq
  simpa only [compl_ofPred, not_not] using (eventually_cofinite.mp eq).infinite_compl

end SphereQuadratic

namespace SphereQuadratic.Trace
open Asymptotics Bornology
variable {R : Y → Y} {d : ℕ} {P P' : Set Y}

def term (R : Y → Y) (q : Q P') (x : Y) : ℂ :=
  coeff q (south x) / localDeriv R x ^ 2

def raw (R : Y → Y) (q : Q P') (w : ℂ) : ℂ := ∑ᶠ x ∈ R ⁻¹' {(w : Y)}, term R q x

open scoped Classical in
def factor (P : Set Y) (y : Y) (v : ℂ) : ℂ :=
  (v - chartAt ℂ y y) * (if y ∈ P then v - chartAt ℂ y y else 1) *
    deriv (affineCoord y) v ^ 2

theorem change (hR : RationalOnSphere R) (q : Q P') (x : Y)
    (g : ℂ → ℂ) (eq : g = chartAt ℂ (R x) ∘ R ∘ (chartAt ℂ x).symm)
    (tg : Tendsto g (𝓝[≠] chartAt ℂ x x) (𝓝[≠] chartAt ℂ (R x) (R x))) :
    ∀ᶠ z in 𝓝[≠] chartAt ℂ x x,
      deriv (affineCoord (R x)) (g z) ^ 2 * term R q ((chartAt ℂ x).symm z) =
        germCoeff q x z / deriv g z ^ 2 := by

  let a := chartAt ℂ x
  let b := chartAt ℂ (R x)
  have ax : x ∈ a.source := mem_chart_source _ _
  have bx : R x ∈ b.source := mem_chart_source _ _
  have ag : AnalyticAt ℂ g (a x) := eq.symm ▸ analyticInCharts
    (p := x) (q := R x) hR.mdifferentiable ax bx
  have ht : Tendsto a.symm (𝓝 (a x)) (𝓝 x) :=
    by simpa only [a.left_inv ax] using (a.continuousAt_symm (a.map_source ax)).tendsto
  have near : ∀ᶠ z in 𝓝[≠] a x, R (affineCoord x z) = ↑(affineCoord (R x) (g z)) := by
    filter_upwards [affineCoord_affine x, tg.eventually (affineCoord_affine (R x)),
      nhdsWithin_le_nhds ((hR.1.continuousAt.tendsto.comp ht) (b.open_source.mem_nhds bx))]
        with z hz hv h
    rw [hz.1, hv.1, eq]
    exact (b.left_inv h).symm
  have e : ∀ᶠ z in 𝓝[≠] a x, ∀ᶠ w in 𝓝 z, R (affineCoord x w) = ↑(affineCoord (R x) (g w)) := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr near, self_mem_nhdsWithin] with z hz hn
    rwa [nhdsWithin_eq_nhds.mpr (isClosed_singleton.isOpen_compl.mem_nhds hn)] at hz
  have na : ∀ᶠ z in 𝓝[≠] a x, deriv (affineCoord x) z ≠ 0 := by
    unfold a
    induction x using OnePoint.rec with
    | coe t => simp [affineCoord_coe]
    | infty =>
      rw [chart_infty, north_infty]
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [(north_coord_eq_inv (show z ≠ 0 from hz)).deriv_eq, deriv_inv]
      simp [show z ≠ 0 from hz]
  filter_upwards [tg.eventually self_mem_nhdsWithin, na, e, affineCoord_affine x, tg.eventually (affineCoord_affine (R x)),
    ag.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
      with z gz da ez hx hy hg
  have nz : R (affineCoord x z) ≠ ∞ := by rw [ez.self_of_nhds]; simp
  have id1 : affine R ∘ affineCoord x =ᶠ[𝓝 z] affineCoord (R x) ∘ g := by
    filter_upwards [ez] with w hw
    simp [affine, hw]
  have chain := id1.deriv_eq
  rw [deriv_comp _ (affine_analytic hR.mdifferentiable _ nz).differentiableAt hx.2,
    deriv_comp _ hy.2 hg.differentiableAt] at chain
  have e' : localDeriv R (affineCoord x z) = deriv (affine R) (affineCoord x z) := by
    unfold localDeriv
    rw [chart_coe, south_coe, ez.self_of_nhds, chart_coe]
    rfl
  rw [term, ← hx.1, south_coe, e', germCoeff]
  change deriv (affineCoord (R x)) (g z) ^ 2 * (_ / deriv (affine R) _ ^ 2) = _
  change deriv (affine R) (affineCoord x z) * deriv (affineCoord x) z =
    deriv (affineCoord (R x)) (g z) * deriv g z at chain
  have chain := (eq_div_iff da).mpr chain
  rw [chain, div_pow]
  have db : deriv (affineCoord (R x)) (g z) ≠ 0 := by
    have nn (u : Y) (v : ℂ) (ne : v ≠ chartAt ℂ u u) : deriv (affineCoord u) v ≠ 0 := by
      induction u using OnePoint.rec with
      | coe t => simp [affineCoord_coe]
      | infty =>
        rw [chart_infty,north_infty] at ne
        rw [(north_coord_eq_inv ne).deriv_eq, deriv_inv]
        simp [ne]
    apply nn
    exact gz
  by_cases dg : deriv g z = 0
  · simp [dg]
  field_simp


/-- At a marked value two powers of the target coordinate force every
trace summand to tend to zero. At an ordinary unmarked value one suffices. -/
theorem single_limit (hR : RationalDegree R d) (hp' : P'.Finite)
    (marks : MapsTo R P' P) (unram : ∀ y, R y ∉ P → ∃ U ∈ 𝓝 y, InjOn R U)
    (q : Q P') (x : Y) :
    Tendsto (fun u => factor P (R x) (chartAt ℂ (R x) (R u)) * term R q u)
      (𝓝[≠] x) (𝓝 0) := by
  classical
  let a := chartAt ℂ x
  let b := chartAt ℂ (R x)
  let g := b ∘ R ∘ a.symm
  have ax : x ∈ a.source := mem_chart_source _ _
  have bx : R x ∈ b.source := mem_chart_source _ _
  have ag : AnalyticAt ℂ g (a x) := analyticInCharts
    (p := x) (q := R x) hR.1.mdifferentiable ax bx
  have ge : g (a x) = b (R x) := by simp [g, a.left_inv ax]
  have ht : Tendsto a.symm (𝓝 (a x)) (𝓝 x) :=
    by simpa only [a.left_inv ax] using (a.continuousAt_symm (a.map_source ax)).tendsto
  have off : (R ⁻¹' {R x} \ {x})ᶜ ∈ 𝓝 x :=
    (hR.finite _).sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  have reg : ∀ᶠ z in 𝓝[≠] a x, g z ≠ g (a x) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ht off),
      nhdsWithin_le_nhds (a.open_target.mem_nhds (a.map_source ax)),
      nhdsWithin_le_nhds ((hR.1.1.continuousAt.tendsto.comp ht) (b.open_source.mem_nhds bx))]
      with z hn out az bz
    intro e
    apply out
    exact ⟨b.injOn bz bx (e.trans ge), fun he => hn
      ((a.right_inv az).symm.trans (congrArg a (show a.symm z = x from he)))⟩
  have tg : Tendsto g (𝓝[≠] a x) (𝓝[≠] b (R x)) := by
    rw [← ge, tendsto_nhdsWithin_iff]
    exact ⟨ag.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, reg⟩
  obtain ⟨n, pos, loglim⟩ := logarithmic_limit ag reg
  have dt := ag.deriv.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {a x}ᶜ))
  have na : Tendsto a (𝓝[≠] x) (𝓝[≠] a x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(a.continuousAt ax).tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (a.open_source.mem_nhds ax)] with y hy ay
    exact fun e => hy (a.injOn ay ax e)
  suffices h : Tendsto (fun z => (g z - b (R x)) * (if R x ∈ P then g z - b (R x) else 1) *
      (germCoeff q x z / deriv g z ^ 2)) (𝓝[≠] a x) (𝓝 0) by
    apply (h.comp na).congr'
    filter_upwards [na.eventually (change hR.1 q x _ rfl tg),
      nhdsWithin_le_nhds (a.open_source.mem_nhds ax)] with u hu au
    rw [Function.comp_apply, ← hu, ← mul_assoc]
    unfold g factor
    rw [Function.comp_apply, Function.comp_apply, show (chartAt ℂ x).symm (a u) = u from a.left_inv au]
  have lim := principal_limit hp' q x
  have nn : (n : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have dn := loglim.eventually_ne nn
  by_cases mark : R x ∈ P
  · have dif : Tendsto (fun z => z - a x) (𝓝[≠] a x) (𝓝 0) := by
      simpa only [id_eq,sub_self] using ((tendsto_id.mono_left
        (nhdsWithin_le_nhds (a := a x) (s := {a x}ᶜ))).sub_const (a x))
    have lt := (lim.mul dif).div (loglim.pow 2) (pow_ne_zero _ nn)
    rw [mul_zero, zero_div] at lt
    apply lt.congr'
    filter_upwards [dn, reg, self_mem_nhdsWithin] with z nz hz hn
    have ez := sub_ne_zero.mpr hz
    have ax' := sub_ne_zero.mpr (show z ≠ a x from hn)
    have dz : deriv g z ≠ 0 := fun h => nz (by simp [h])
    simp only [ite_eq_left mark, ← ge, Pi.div_apply]
    unfold a at *
    field_simp
  · obtain ⟨U,hu,inj⟩ := unram x mark
    let V := a.target ∩ a.symm ⁻¹' U ∩ a.symm ⁻¹' (R ⁻¹' b.source)
    have hv : V ∈ 𝓝 (a x) := inter_mem
      (inter_mem (a.open_target.mem_nhds (a.map_source ax)) (ht hu))
      (ht (hR.1.1.continuousAt (b.open_source.mem_nhds bx)))
    have hi : InjOn g V := by
      intro y hy z hz e
      exact a.symm.injOn hy.1.1 hz.1.1 (inj hy.1.2 hz.1.2 (b.injOn hy.2 hz.2 e))
    have dn' := derivative_of_injective ag hv hi
    have lt := (lim.div loglim nn).div dt dn'
    have zero : principal q x = 0 := by simp [principal, show x ∉ P' from mt (@marks x) mark]
    rw [zero, zero_div, zero_div] at lt
    apply lt.congr'
    filter_upwards [dn, reg, self_mem_nhdsWithin] with z nz hz hn
    have ez := sub_ne_zero.mpr hz
    have ax' := sub_ne_zero.mpr (show z ≠ a x from hn)
    have dz : deriv g z ≠ 0 := fun h => nz (by simp [h])
    simp only [ite_eq_right mark, ← ge, Pi.div_apply, mul_one]
    unfold a at *
    field_simp


/-- Compactness makes the local estimates uniform over the finite
fiber. On a punctured target chart each regular fiber has d points. -/
theorem raw_limit (hR : RationalDegree R d) (hp' : P'.Finite)
    (marks : MapsTo R P' P) (unram : ∀ y, R y ∉ P → ∃ U ∈ 𝓝 y, InjOn R U)
    (q : Q P') (y : Y) :
    Tendsto (fun v => factor P y v * raw R q (affineCoord y v))
      (𝓝[≠] chartAt ℂ y y) (𝓝 0) := by
  classical
  let b := chartAt ℂ y
  have by' : y ∈ b.source := mem_chart_source _ _
  have ht : Tendsto b.symm (𝓝 (b y)) (𝓝 y) :=
    by simpa only [b.left_inv by'] using (b.continuousAt_symm (b.map_source by')).tendsto
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have dp : (0:ℝ) < d := by exact_mod_cast hR.2.1
  let δ := ε / d
  have δp : 0 < δ := div_pos he dp
  let U := {u : Y | ‖factor P y (b (R u)) * term R q u‖ < δ}
  have cover (x : Y) (hx : R x = y) : x ∈ interior ((R ⁻¹' {y}) ∪ U) := by
    apply mem_interior_iff_mem_nhds.mpr
    have small := Metric.tendsto_nhds.mp (single_limit hR hp' marks unram q x) δ δp
    rw [hx] at small
    filter_upwards [eventually_nhdsWithin_iff.mp small] with u hu
    by_cases eq : R u = y
    · exact Or.inl eq
    · exact Or.inr (by simpa only [dist_zero_right,U,mem_ofPred_eq,b] using hu (fun e => eq ((congrArg R e).trans hx)))
  let V := (R '' (interior ((R ⁻¹' {y}) ∪ U))ᶜ)ᶜ
  have near : V ∈ 𝓝 y := (hR.1.1.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds
    (by rintro ⟨x,hx,eq⟩; exact hx (cover x eq))
  have card := (OnePoint.coe_injective.tendsto_cofinite.comp (coord_cofinite y)).eventually hR.2.2
  filter_upwards [card, affineCoord_affine y, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ht near),nhdsWithin_le_nhds (b.open_target.mem_nhds (b.map_source by'))]
    with v hv ha ne hy tv
  let w := (affineCoord y v : Y)
  have den : b w = v := by unfold w; rw [ha.1]; exact b.right_inv tv
  let T := (hR.finite w).toFinset
  have c : T.card = d := (ncard_eq_toFinset_card _ (hR.finite w)).symm.trans hv
  have bd (x) (hx : x ∈ T) : ‖factor P y v * term R q x‖ < δ := by
    have eq : R x = w := (hR.finite w).mem_toFinset.mp hx
    have inn : x ∈ interior ((R ⁻¹' {y}) ∪ U) := by
      by_contra hh
      exact hy ⟨x,hh,eq.trans ha.1⟩
    rcases interior_subset inn with ht'|hu
    · have e : R x = y := ht'
      exact (ne (den.symm.trans (congrArg b (eq.symm.trans e)))).elim
    · rw [← den, ← eq]
      exact hu
  rw [dist_zero_right, raw, finsum_mem_eq_finite_toFinset_sum _ (hR.finite w), Finset.mul_sum]
  refine (norm_sum_le _ _).trans_lt ?_
  calc
    _ < ∑ _x ∈ T, δ := Finset.sum_lt_sum_of_nonempty
      (Finset.card_pos.mp (c.symm ▸ hR.2.1)) bd
    _ = ε := by rw [Finset.sum_const, nsmul_eq_mul, c]; exact mul_div_cancel₀ _ dp.ne'


theorem local_branch (hR : RationalDegree R d) (hp' : P'.Finite)
    (marks : MapsTo R P' P) (unram : ∀ y, R y ∉ P → ∃ U ∈ 𝓝 y, InjOn R U)
    (q : Q P') {w : ℂ} (nw : (w : Y) ∉ P) (inf : R ∞ ≠ w)
    {x : Y} (hx : R x = w) :
    ∃ b : ℂ → Y, b w = x ∧ ContinuousAt b w ∧ (∀ᶠ v in 𝓝 w, R (b v) = v) ∧
      DifferentiableAt ℂ (term R q ∘ b) w := by
  classical
  obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp (show x ≠ ∞ from fun e => inf (e ▸ hx))
  have fin : R z ≠ ∞ := hx ▸ OnePoint.coe_ne_infty _
  have off : R z ∉ P := hx.symm ▸ nw
  have out : z ∉ nodes hp' := fun h => off (marks ((mem_nodes hp' z).mp h))
  have az := affine_analytic hR.1.mdifferentiable z fin
  have hz : affine R z = w := by rw [affine, hx, south_coe]
  have good := (hR.1.1.comp (OnePoint.continuous_coe (X := ℂ))).continuousAt.eventually_ne fin
  obtain ⟨U,hu,inj⟩ := unram z off
  have ap : ∀ᶠ u : ℂ in 𝓝 z, R u = (affine R u : Y) := by
    filter_upwards [good] with u hu
    exact (south.left_inv (show R u ∈ south.source by rwa [south_source])).symm
  have nz : deriv (affine R) z ≠ 0 := by
    apply derivative_of_injective az (inter_mem ap (OnePoint.continuous_coe.continuousAt hu))
    intro u hu v hv e
    exact OnePoint.coe_injective (inj hu.2 hv.2 (hu.1.trans ((congrArg OnePoint.some e).trans hv.1.symm)))
  let a := az.hasStrictDerivAt
  let b := HasStrictDerivAt.localInverse _ _ _ a nz
  have db : DifferentiableAt ℂ b w := hz ▸ (a.to_localInverse nz).hasDerivAt.differentiableAt
  have eq : b w = z := by rw [← hz]; exact (a.eventually_left_inverse nz).self_of_nhds
  have ir : ∀ᶠ u in 𝓝 w, affine R (b u) = u := hz ▸ a.eventually_right_inverse nz
  refine ⟨OnePoint.some ∘ b, congrArg OnePoint.some eq,
    OnePoint.continuous_coe.continuousAt.comp db.continuousAt, ?_, ?_⟩
  · refine ((db.continuousAt.eventually (eq.symm ▸ ap)).and ir).mono fun v hv => ?_
    exact hv.1.trans (congrArg OnePoint.some hv.2)
  have dt : DifferentiableAt ℂ (fun t : ℂ => term R q t) z := by
    have nq : (∏ a ∈ nodes hp', (z - a)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr fun e => out (e.symm ▸ ha)
    have aq : AnalyticAt ℂ (coeff q) z := by
      rw [show coeff q = (fun w => q.val.eval w / ∏ a ∈ nodes hp', (w - a)) from
        funext (coeff_nodes hp' q)]
      exact (q.val.differentiable.analyticAt z).fun_div
        ((nodes hp').analyticAt_fun_prod (fun _ _ => analyticAt_id.sub analyticAt_const)) nq
    have e : localDeriv R z = deriv (affine R) z := by
      rw [localDeriv, chart_coe, south_coe, hx, chart_coe]; rfl
    simp only [term, south_coe]
    exact aq.differentiableAt.fun_div ((localDeriv_analytic hR.1 z fin).differentiableAt.pow 2)
      (pow_ne_zero _ (e.symm ▸ nz))
  exact (show DifferentiableAt ℂ (fun t : ℂ => term R q t) (b w) by rwa [eq]).comp _ db

theorem regular (hR : RationalDegree R d) (hp : P.Finite) (hp' : P'.Finite)
    (marks : MapsTo R P' P) (unram : ∀ y, R y ∉ P → ∃ U ∈ 𝓝 y, InjOn R U)
    (q : Q P') : ∀ᶠ w in cofinite, DifferentiableAt ℂ (raw R q) w := by
  classical
  have card : ∀ᶠ v : ℂ in cofinite, (R ⁻¹' {(v : Y)}).ncard = d :=
    OnePoint.coe_injective.tendsto_cofinite.eventually hR.2.2
  filter_upwards [OnePoint.coe_injective.tendsto_cofinite.eventually
    (hp.insert (R ∞)).eventually_cofinite_notMem, card] with w hw cw
  have inf : R ∞ ≠ w := fun e => hw (Or.inl e.symm)
  let s := (hR.finite w).toFinset
  have sc : s.card = d := (ncard_eq_toFinset_card _ (hR.finite w)).symm.trans cw
  have br (x) (hx : x ∈ s) := local_branch hR hp' marks unram q (w := w)
    (fun h => hw (Or.inr h)) inf (x := x) ((hR.finite w).mem_toFinset.mp hx)
  choose! b bw cb eb db using br
  apply (DifferentiableAt.fun_sum db).congr_of_eventuallyEq
  have inj : ∀ᶠ v in 𝓝 w, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → b x v ≠ b y v := by
    refine s.finite_toSet.eventually_all.mpr fun x hx => s.finite_toSet.eventually_all.mpr fun y hy => ?_
    by_cases hxy : x = y
    · exact Eventually.of_forall fun _ h => (h hxy).elim
    have h : b x w ≠ b y w := by rwa [bw x hx,bw y hy]
    exact (((cb x hx).ne_iff_eventually_ne (cb y hy)).mp h).mono fun _ e _ => e
  have size : ∀ᶠ v : ℂ in 𝓝 w, (R ⁻¹' {(v : Y)}).ncard = d := by
    filter_upwards [eventually_nhdsWithin_iff.mp (card.filter_mono (nhdsNE_le_cofinite w))] with v hv
    by_cases h : v = w
    · exact h.symm ▸ cw
    exact hv h
  filter_upwards [inj, s.finite_toSet.eventually_all.mpr eb, size] with v ive ev cv
  let f := fun x => b x v
  have fi : InjOn f ↑s := fun x hx y hy e => by_contra fun ne => ive x hx y hy ne e
  have e : s.image f = (hR.finite v).toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      exact (hR.finite v).mem_toFinset.mpr (ev x hx)
    rw [Finset.card_image_iff.mpr fi, sc, ← ncard_eq_toFinset_card _ (hR.finite v), cv]
  rw [raw,finsum_mem_eq_finite_toFinset_sum _ (hR.finite v),← e,Finset.sum_image fi]
  rfl


/-- Fill finitely many removable singularities. -/
theorem extend_entire (f : ℂ → ℂ) (reg : ∀ᶠ w in cofinite, DifferentiableAt ℂ f w)
    (small : ∀ a, Tendsto (fun z => (z-a)*f z) (𝓝[≠] a) (𝓝 0)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F =ᶠ[cofinite] f := by
  let F := fun a => limUnder (𝓝[≠] a) f
  have eq : F =ᶠ[cofinite] f := by
    filter_upwards [reg] with z hz
    exact (hz.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := z) (s := {z}ᶜ))).limUnder_eq
  refine ⟨F, ?_, eq⟩
  intro a
  have reg' : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z := reg.filter_mono (nhdsNE_le_cofinite a)
  have sm : (fun z => f z - f a) =o[𝓝[≠] a] fun z => (z-a)⁻¹ := by
    refine isLittleO_of_tendsto (fun z hz => ?_) ?_
    · rw [inv_eq_zero,sub_eq_zero] at hz
      rw [hz,sub_self]
    have diff : Tendsto (fun z => (z-a)*f a) (𝓝[≠] a) (𝓝 0) := by
      have h : ContinuousAt (fun z => (z-a)*f a) a := by fun_prop
      simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
    have h := (small a).sub diff
    simp only [sub_zero] at h
    apply h.congr
    intro z
    rw [div_inv_eq_mul]
    ring
  have ct : ContinuousAt F a := by
    apply continuousWithinAt_compl_self.mp
    exact (Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_isLittleO reg' sm).congr'
      (eq.symm.filter_mono (nhdsNE_le_cofinite a))
  have dF : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ F z := by
    filter_upwards [reg', self_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr
      (eq.filter_mono (nhdsNE_le_cofinite a))] with z hz nz ez
    rw [nhdsWithin_eq_nhds.mpr (isClosed_singleton.isOpen_compl.mem_nhds nz)] at ez
    exact hz.congr_of_eventuallyEq ez
  exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt dF ct).differentiableAt

theorem poly_bound (F : ℂ → ℂ) (df : Differentiable ℂ F) (n : ℕ)
    (h : Tendsto (fun t => t^n * F t⁻¹) (𝓝[≠] (0:ℂ)) (𝓝 0)) :
    ∃ p : Polynomial ℂ, p.degree < ↑n ∧ F = p.eval := by
  have b : F =O[cobounded ℂ] (· ^ n) := by
    have hi : Tendsto Inv.inv (cobounded ℂ) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv₀_cobounded,
        (eventually_ne_cobounded _).mono fun _ hx => inv_ne_zero hx⟩
    refine isBigO_of_div_tendsto_nhds ?_ 0 ?_
    · filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz h0
      exact False.elim (pow_ne_zero n hz h0)
    apply (h.comp hi).congr
    intro z
    simp [inv_pow, div_eq_mul_inv, mul_comm]
  obtain ⟨p,le,eq⟩ := df.exists_eq_polynomial_eval_of_isBigO_pow b
  rw [eq] at h
  have h₀ : Tendsto (Polynomial.reflect n p).eval (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    let := invertibleOfNonzero (inv_ne_zero hn)
    have pp := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) t⁻¹ n p le
    rw [invOf_eq_inv, inv_inv, Polynomial.eval₂_id, Polynomial.eval₂_id,inv_pow] at pp
    rw [← pp]
    field_simp
  have zero := tendsto_nhds_unique
    ((Polynomial.reflect n p).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h₀
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect,
    Polynomial.revAt_le (Nat.zero_le n), Nat.sub_zero] at zero
  refine ⟨p,(Polynomial.degree_lt_iff_coeff_zero _ _).mpr ?_,eq⟩
  intro m hm
  rcases hm.eq_or_lt with rfl|gt
  · exact zero
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (le.trans_lt gt)


/-- In the reciprocal chart, the trace has order of decay at least
three or four, according to whether infinity is marked or not. -/
theorem decay (hR : RationalDegree R d) (hp' : P'.Finite)
    (marks : MapsTo R P' P) (unram : ∀ y, R y ∉ P → ∃ U ∈ 𝓝 y, InjOn R U)
    (q : Q P') :
    ∃ k : ℕ, (∀ hp : P.Finite, (nodes hp).card ≤ (P.ncard-3) + k) ∧
      Tendsto (fun t : ℂ => raw R q t⁻¹ / t^k) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
  classical
  have h := raw_limit hR hp' marks unram q ∞
  simp only [factor, chart_infty, north_infty, sub_zero] at h
  by_cases inf : (∞ : Y) ∈ P
  · refine ⟨2,fun hp => ?_, ?_⟩
    · rw [nodes_card hp, ite_eq_left inf]; omega
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin, affineCoord_infty] with t ht he
    have hn : t ≠ 0 := ht
    rw [ite_eq_left inf, he, (north_coord_eq_inv hn).deriv_eq,deriv_inv]
    field_simp
  · refine ⟨3,fun hp => ?_, ?_⟩
    · rw [nodes_card hp, ite_eq_right inf]; omega
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin, affineCoord_infty] with t ht he
    have hn : t ≠ 0 := ht
    rw [ite_eq_right inf, he, (north_coord_eq_inv hn).deriv_eq,deriv_inv]
    field_simp

/-- Clear the finite marked poles. Unmarked points of the exceptional
set have removable singularities even when our affine formula is undefined. -/
theorem clear (hR : RationalDegree R d) (hp : P.Finite) (hp' : P'.Finite)
    (marks : MapsTo R P' P) (unram : ∀ y, R y ∉ P → ∃ U ∈ 𝓝 y, InjOn R U)
    (q : Q P') :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ᶠ w in cofinite, F w = raw R q w * ∏ a ∈ nodes hp, (w - a) := by
  classical
  let f := fun w => raw R q w * ∏ a ∈ nodes hp, (w - a)
  apply extend_entire f
  · filter_upwards [regular hR hp hp' marks unram q] with w hw
    exact hw.mul (by fun_prop)
  intro a
  have lim := raw_limit hR hp' marks unram q a
  simp only [factor, chart_coe, south_coe, affineCoord_coe, deriv_id, id_eq, one_pow,
    mul_one] at lim
  have ct : ContinuousAt (fun w => ∏ b ∈ (nodes hp).erase a, (w-b)) a := by fun_prop
  have h := lim.mul (ct.tendsto.mono_left nhdsWithin_le_nhds)
  rw [zero_mul] at h
  apply h.congr
  intro w
  unfold f
  by_cases ha : a ∈ nodes hp
  · rw [← Finset.prod_erase_mul _ (fun b => w-b) ha,ite_eq_left ((mem_nodes hp a).mp ha)]
    ring
  · rw [Finset.erase_eq_of_notMem ha,ite_eq_right (mt (mem_nodes hp a).mpr ha)]
    ring

theorem growth (hR : RationalDegree R d) (hp : P.Finite) (hp' : P'.Finite)
    (marks : MapsTo R P' P) (unram : ∀ y, R y ∉ P → ∃ U ∈ 𝓝 y, InjOn R U)
    (q : Q P') (F : ℂ → ℂ) (eq : ∀ᶠ w in cofinite,
      F w = raw R q w * ∏ a ∈ nodes hp, (w - a)) :
    Tendsto (fun t => t^(P.ncard - 3) * F t⁻¹) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
  classical
  obtain ⟨k, h, lim⟩ := decay hR hp' marks unram q
  let m := (P.ncard-3) + k - (nodes hp).card
  have sum : m + (nodes hp).card = (P.ncard-3) + k := Nat.sub_add_cancel (h hp)
  have ct : ContinuousAt (fun t : ℂ => t^m * ∏ a ∈ nodes hp, (1 - a * t)) 0 := by fun_prop
  have l := lim.mul (ct.tendsto.mono_left nhdsWithin_le_nhds)
  rw [zero_mul] at l
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin, (inv_injective (G := ℂ)).tendsto_cofinite.mono_left
    (nhdsNE_le_cofinite _) |>.eventually eq] with t ht he
  have hn : t ≠ 0 := ht
  have prod : ∏ a ∈ nodes hp, (1 - a * t) =
      (∏ a ∈ nodes hp, (t⁻¹ - a)) * t^(nodes hp).card := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a _
    field_simp
  have pw : t^m * t^(nodes hp).card = t^(P.ncard-3) * t^k := by
    rw [← pow_add, ← pow_add, sum]
  rw [prod,he]
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero k hn)]
  linear_combination (raw R q t⁻¹ * ∏ a ∈ nodes hp, (t⁻¹ - a)) * pw

end SphereQuadratic.Trace

open SphereQuadratic.Trace in
/-- Local trace regularity for a finite rational map between two
arbitrarily marked spheres. A simple pole can arise only at a critical
value or at the image of a marked point. This is the usual power-chart
expansion of the trace at a branch value. -/
theorem External.trace_regular {R : Y → Y} {d : ℕ} (deg : RationalDegree R d)
    {P P' : Set Y} (hp : P.Finite) (hp' : P'.Finite)
    (marks : MapsTo R P' P) (unram : ∀ y, R y ∉ P → ∃ U ∈ 𝓝 y, InjOn R U)
    (q : Q P') : ∃ r : Q P, Push R q r := by
  classical
  obtain ⟨F,df,eq⟩ := clear deg hp hp' marks unram q
  obtain ⟨p,lt,e⟩ := poly_bound F df _ (growth deg hp hp' marks unram q F eq)
  let r : Q P := ⟨p,Polynomial.mem_degreeLT.mpr lt⟩
  refine ⟨r,?_⟩
  unfold Push
  filter_upwards [eq, (nodes hp).finite_toSet.eventually_cofinite_notMem] with w he nw
  have ne : (∏ a ∈ nodes hp, (w-a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr fun h => nw (h.symm ▸ ha)
  rw [coeff_nodes hp]
  change p.eval w / _ = raw R q w
  rw [e] at he
  exact (div_eq_iff ne).mpr he

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [CompactSpace S] [OrientedSurface S] in
/-- Proposition 3.3 (a)–(b), p. 271. The two-step operator in (b) uses
two consecutive rational coordinate maps, which need not coincide.
The strict operator bound is local to the given pair of squares. -/
theorem proposition_3_3 (F : ThurstonMap S) (A B : Frame S) (R : Y → Y)
    (sq : Square F A B R) :
    (∀ (q : Q (B.a '' F.P)) (r : Q (A.a '' F.P)),
      Push R q r → dhNorm r ≤ dhNorm q) ∧
    (F.HyperbolicOrbifold → ∀ (C : Frame S) (T : Y → Y), Square F B C T →
      ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧
        ∀ (q : Q (C.a '' F.P)) (r : Q (A.a '' F.P)),
          Push (R ∘ T) q r → dhNorm r ≤ k * dhNorm q) := by
  constructor
  · intro q r push
    obtain ⟨k, _, le, bound, _⟩ := External.trace_bound sq.degree
      (show (A.a '' F.P).Finite from F.pcf.image _) (show (B.a '' F.P).Finite from F.pcf.image _)
    have nonneg : 0 ≤ dhNorm q := mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _)
    exact (bound q r push).trans (mul_le_of_le_one_left nonneg le)
  · intro hyp C T st
    obtain ⟨k, hk, le, bound, sharp⟩ := External.trace_bound (sq.comp_degree st)
      (show (A.a '' F.P).Finite from F.pcf.image _) (show (C.a '' F.P).Finite from F.pcf.image _)
    refine ⟨k, hk, lt_of_le_of_ne le ?_, bound⟩
    rintro rfl
    obtain ⟨q, r, push, hne, eq⟩ := sharp one_ne_zero
    rw [one_mul] at eq
    exact no_trace_equality sq st hyp q r push hne eq

end
end Surface
