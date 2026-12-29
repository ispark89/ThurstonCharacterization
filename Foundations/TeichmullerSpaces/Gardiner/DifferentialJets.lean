/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.IntrinsicPhase
public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Analysis.Analytic.Order

@[expose] public section
open Set Filter Topology MeasureTheory Surface Surface.FiniteType
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Gardiner.Jets
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {P : Set X}

variable [T2Space X] [Finite P]
private theorem meas (q : QuadraticDifferential P) (e : Coordinate X) :
    Measurable (q.coeff e) := by
  classical
  have fin := Set.toFinite P
  let T := e.val.target ∩ e.val.symm ⁻¹' Pᶜ
  have op : IsOpen T := e.val.continuousOn_symm.isOpen_inter_preimage
    e.val.open_target fin.isClosed.isOpen_compl
  have c : ContinuousOn (q.coeff e) T :=
    fun z hz => (q.analytic e z hz.1 hz.2).continuousAt.continuousWithinAt
  have eq : q.coeff e = T.piecewise (q.coeff e) (fun _ => 0) := by
    classical
    ext z
    by_cases hz : z ∈ T
    · rw [piecewise_eq_of_mem T _ _ hz]
    · rw [piecewise_eq_of_notMem T _ _ hz]
      exact q.zero_off e z (by simpa only [T,mem_inter_iff,mem_preimage,mem_compl_iff,not_and_or,not_not] using hz)
  rw [eq]
  exact c.measurable_piecewise continuousOn_const op.measurableSet

def space (P : Set X) [Finite P] : Submodule ℂ (Coordinate X → ℂ → ℂ) where
  carrier := range (QuadraticDifferential.coeff (P := P))
  zero_mem' := by
    refine ⟨⟨0,by simp,fun _ _ _ _ => analyticAt_const,by simp,?_,by simp⟩,rfl⟩
    exact fun _ _ _ _ => ⟨0,analyticAt_const,by simp⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    refine ⟨⟨f.coeff + g.coeff,?_,?_,?_,?_,?_⟩,rfl⟩
    · intro e z h
      simp [f.zero_off e z h,g.zero_off e z h]
    · exact fun e z h n => (f.analytic e z h n).add (g.analytic e z h n)
    · intro e d x h k n
      simp only [Pi.add_apply,f.overlap e d x h k n,g.overlap e d x h k n,add_mul]
    · intro e a h k
      obtain ⟨u,b,c⟩ := f.simple e a h k
      obtain ⟨v,d,r⟩ := g.simple e a h k
      refine ⟨u+v,b.add d,?_⟩
      filter_upwards [c,r] with z hz h'
      simp [mul_add,hz,h']
    · intro e
      have h (q : QuadraticDifferential P) : IntegrableOn (q.coeff e) e.val.target :=
        (integrable_norm_iff (meas q e).aestronglyMeasurable).mp (q.integrable e)
      exact ((h f).add (h g)).norm
  smul_mem' := by
    rintro c _ ⟨f,rfl⟩
    refine ⟨⟨c • f.coeff,?_,?_,?_,?_,?_⟩,rfl⟩
    · intro e z h
      simp [f.zero_off e z h]
    · exact fun e z h n => analyticAt_const.mul (f.analytic e z h n)
    · intro e d x h k n
      simp only [Pi.smul_apply,smul_eq_mul,f.overlap e d x h k n,mul_assoc]
    · intro e a h k
      obtain ⟨u,b,r⟩ := f.simple e a h k
      refine ⟨fun z => c*u z,analyticAt_const.mul b,?_⟩
      filter_upwards [r] with z hz
      simp [← hz]; ring
    · intro e
      simpa [IntegrableOn,norm_mul] using (f.integrable e).const_mul ‖c‖

abbrev chart (x : X) : Coordinate X := ⟨chartAt ℂ x,chart_mem_atlas _ _⟩
abbrev pt (x : X) := (chart x).val x
def form (q : space P) : QuadraticDifferential P := Classical.choose q.property
theorem coeff (q : space P) : (form q).coeff = q.val := Classical.choose_spec q.property

theorem clear (q : space P) (x : X) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u (pt x) ∧
    ∀ᶠ z in 𝓝[≠] (pt x), (z-pt x)*q.val (chart x) z = u z := by
  rw [← coeff q]
  have h := (chart x).val.map_source (mem_chart_source ℂ x)
  by_cases m : (chart x).val.symm (pt x) ∈ P
  · exact (form q).simple _ _ h m
  exact ⟨_,(analyticAt_id.sub analyticAt_const).mul ((form q).analytic _ _ h m),
    Eventually.of_forall fun _ => rfl⟩

def reg (q : space P) (x : X) := (clear q x).choose
theorem an (q : space P) (x : X) : AnalyticAt ℂ (reg q x) (pt x) := (clear q x).choose_spec.1
theorem val (q : space P) (x : X) :
    ∀ᶠ z in 𝓝[≠] (pt x), (z-pt x)*q.val (chart x) z = reg q x z :=
  (clear q x).choose_spec.2

def jet (x : X) (n : ℕ) : space P →ₗ[ℂ] ℂ where
  toFun q := iteratedDeriv n (reg q x) (pt x)
  map_add' q r := by
    have h : reg (q+r) x =ᶠ[𝓝 (pt x)] reg q x + reg r x := by
      apply ((an _ _).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        ((an q x).add (an r x)).continuousAt).mp
      filter_upwards [val (q+r) x,val q x,val r x] with z a b c
      rw [← a,Pi.add_apply,← b,← c,← mul_add]
      rfl
    rw [h.iteratedDeriv_eq n,iteratedDeriv_add (an q x).contDiffAt (an r x).contDiffAt]
  map_smul' c q := by
    have h : reg (c • q) x =ᶠ[𝓝 (pt x)] fun z => c * reg q x z := by
      apply ((an _ _).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        (continuousAt_const.mul (an q x).continuousAt)).mp
      filter_upwards [val (c • q) x,val q x] with z a b
      rw [← a,Pi.mul_apply,← b,mul_left_comm]
      rfl
    rw [h.iteratedDeriv_eq n,iteratedDeriv_const_mul_field]
    rfl

def ratio (q r : space P) (x : X) := q.val (chart x) (pt x) / r.val (chart x) (pt x)

theorem change_chart (q r : space P) (e : Coordinate X) (x : X)
    (h : x ∈ e.val.source) :
    ratio q r x = q.val e (e.val x) / r.val e (e.val x) := by
  unfold ratio pt
  rw [← coeff q,← coeff r]
  have s : x ∈ (chart x).val.source := mem_chart_source _ _
  by_cases m : x ∈ P
  · rw [(form r).zero_off _ _ (.inr (by rwa [(chart x).val.left_inv s])),
      (form r).zero_off _ _ (.inr (by rwa [e.val.left_inv h])),div_zero,div_zero]
  by_cases n : x ∈ (form r).zeroLocus
  · rw [n _ s,n _ h,div_zero,div_zero]
  have nz : (form r).coeff (chart x) ((chart x).val x) ≠ 0 :=
    mt ((form r).at_chart _ s).mpr n
  rw [(form r).overlap _ e _ s h m] at nz
  rw [(form q).overlap _ e _ s h m,(form r).overlap _ e _ s h m,
    mul_div_mul_right _ _ (right_ne_zero_of_mul nz)]


variable [CompactSpace X] [ConnectedSpace X]
theorem ord (r : space P) (nz : ∃ x, x ∉ (form r).zeroLocus) (x : X) :
    analyticOrderAt (reg r x) (pt x) ≠ ⊤ := by
  intro h
  let e := chart x
  have s : x ∈ e.val.source := mem_chart_source _ _
  have away := (((form r).finite_zeros nz).image e.val).sdiff (t := {pt x})
  have op := away.isClosed.isOpen_compl.eventually_mem
    (show pt x ∉ e.val '' (form r).zeroLocus \ {pt x} from fun p => p.2 rfl)
  obtain ⟨z,ne,hz,t,v,u⟩ := (eventually_mem_nhdsWithin.and
    ((op.filter_mono nhdsWithin_le_nhds).and
    (((e.val.open_target.eventually_mem (e.val.map_source s)).filter_mono
      (show 𝓝[≠] (pt x) ≤ 𝓝 (pt x) from nhdsWithin_le_nhds)).and
    ((val r x).and ((analyticOrderAt_eq_top.mp h).filter_mono nhdsWithin_le_nhds))))).exists
  apply hz
  refine ⟨⟨e.val.symm z,((form r).at_chart e (e.val.map_target t)).mpr ?_,e.val.right_inv t⟩,ne⟩
  rw [e.val.right_inv t,coeff]
  exact (mul_eq_zero.mp (v.trans u)).resolve_left (sub_ne_zero.mpr ne)


def depth (r : space P) (x : X) := analyticOrderNatAt (reg r x) (pt x) + 1

theorem quotient_analytic (q r : space P) (nz : ∃ x, x ∉ (form r).zeroLocus)
    (x : X) (kill : x ∈ (form r).zeroLocus → ∀ i < depth r x, jet x i q = 0) :
    AnalyticAt ℂ (fun z => q.val (chart x) z / r.val (chart x) z) (pt x) := by
  have s : x ∈ (chart x).val.source := mem_chart_source _ _
  by_cases m : x ∈ (form r).zeroLocus
  · obtain ⟨g,hg,ng,eg⟩ := (an r x).analyticOrderAt_ne_top.mp (ord r nz x)
    have high : (depth r x : ℕ) ≤ analyticOrderAt (reg q x) (pt x) :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (an q x)).mpr (kill m)
    obtain ⟨f,hf,ef⟩ := (natCast_le_analyticOrderAt (an q x)).mp high
    have ha : AnalyticAt ℂ (fun z => (z-pt x) * f z / g z) (pt x) :=
      ((analyticAt_id.sub analyticAt_const).mul hf).div hg ng
    apply ha.congr
    filter_upwards [eventually_nhdsWithin_iff.mp (val q x),
      eventually_nhdsWithin_iff.mp (val r x),ef,eg] with z a b c d
    by_cases h : z = pt x
    · subst z
      have zero : r.val (chart x) (pt x) = 0 := by rw [← coeff]; exact m _ s
      simp [zero]
    have nn := sub_ne_zero.mpr h
    rw [← mul_div_mul_left (q.val (chart x) z) (r.val (chart x) z) nn,a h,b h,c,d,smul_eq_mul,smul_eq_mul,depth,
      pow_succ,mul_assoc,mul_div_mul_left _ _ (pow_ne_zero _ nn)]
  · have n : (chart x).val.symm (pt x) ∉ P :=
      fun k => m (((form r).at_chart _ s).mpr ((form r).zero_off _ _ (.inr k)))
    have t := (chart x).val.map_source s
    rw [← coeff q,← coeff r]
    exact ((form q).analytic _ _ t n).div ((form r).analytic _ _ t n)
      (mt ((form r).at_chart _ s).mpr m)


variable [IsManifold 𝓘(ℂ) ω X]

theorem kill_zero (q r : space P) (nz : ∃ x, x ∉ (form r).zeroLocus)
    (base : X) (hz : q.val (chart base) (pt base) = 0)
    (kill : ∀ x ∈ (form r).zeroLocus, ∀ i < depth r x, jet x i q = 0) : q = 0 := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  have md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (ratio q r) := by
    intro x
    have dx := mdifferentiableAt_iff_differentiableAt.mpr
      (quotient_analytic q r nz x (kill x)).differentiableAt
    have h := dx.comp (f := ⇑(chartAt ℂ x)) x ((mdifferentiable_chart (I := 𝓘(ℂ)) x).mdifferentiableAt
      (mem_chart_source ℂ x))
    apply h.congr_of_eventuallyEq
    filter_upwards [(chart x).val.open_source.eventually_mem (mem_chart_source ℂ x)] with y hy
    exact change_chart q r _ y hy
  obtain ⟨v,hv⟩ := md.exists_eq_const_of_compactSpace
  have v0 : v = 0 := by
    change Function.const X v base = 0
    rw [← hv,ratio,hz,zero_div]
  have fac : ∀ x, x ∈ (form q).zeroLocus ∨ x ∈ (form r).zeroLocus := by
    intro x
    have h : ratio q r x = 0 := by rw [hv]; exact v0
    rw [ratio,← coeff q,← coeff r,div_eq_zero_iff] at h
    exact h.imp (((form q).at_chart (chart x) (mem_chart_source _ _)).mpr)
      (((form r).at_chart (chart x) (mem_chart_source _ _)).mpr)

  apply Subtype.ext
  funext e z
  change q.val e z = 0
  rw [← coeff q]
  by_cases m : z ∉ e.val.target ∨ e.val.symm z ∈ P
  · exact (form q).zero_off _ _ m
  push Not at m
  have away := (((form r).finite_zeros nz).image e.val).sdiff (t := {z})
  have op := away.isClosed.isOpen_compl.eventually_mem
    (show z ∉ e.val '' (form r).zeroLocus \ {z} from fun p => p.2 rfl)
  have h : (form q).coeff e =ᶠ[𝓝[≠] z] (fun _ => 0) := by
    filter_upwards [eventually_mem_nhdsWithin,op.filter_mono nhdsWithin_le_nhds,
      (e.val.open_target.eventually_mem m.1).filter_mono nhdsWithin_le_nhds] with w ne b hw
    have a := (fac (e.val.symm w)).resolve_right fun k =>
      b ⟨⟨_,k,e.val.right_inv hw⟩,ne⟩
    simpa only [e.val.right_inv hw] using a e (e.val.map_target hw)
  exact (((form q).analytic e z m.1 m.2).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    continuousAt_const).mp h |>.self_of_nhds


omit [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] in
theorem nonzero (r : space P) (hr : r ≠ 0) : ∃ x, x ∉ (form r).zeroLocus := by
  by_contra! bad
  apply hr
  apply Subtype.ext
  funext e z
  change r.val e z = 0
  rw [← coeff]
  by_cases h : z ∈ e.val.target
  · simpa only [e.val.right_inv h] using bad (e.val.symm z) e (e.val.map_target h)
  exact (form r).zero_off _ _ (.inl h)

/-- A finite list of regularized jets and one value separates all forms. -/
theorem finite_dimensional (P : Set X) [Finite P] : FiniteDimensional ℂ (space P) := by
  classical
  by_cases h : ∃ r : space P, r ≠ 0
  · obtain ⟨r,hr⟩ := h
    have nz := nonzero r hr
    let b := nz.choose
    let Z := (form r).zeroLocus
    let : Fintype Z := ((form r).finite_zeros nz).fintype
    let J : space P →ₗ[ℂ] (ℂ × ((x : Z) → Fin (depth r x.val) → ℂ)) :=
      { toFun := fun q => (q.val (chart b) (pt b), fun x i => jet x.val i.val q)
        map_add' := by intros; apply Prod.ext; · rfl
                       funext x i; exact map_add _ _ _
        map_smul' := by intros; apply Prod.ext; · rfl
                        funext x i; exact map_smul _ _ _ }
    apply FiniteDimensional.of_injective J
    apply (injective_iff_map_eq_zero J).mpr
    intro q hq
    exact kill_zero q r nz b (congrArg Prod.fst hq)
      (fun x hx i hi => congrArg (fun v => v.2 ⟨x,hx⟩ ⟨i,hi⟩) hq)
  · push Not at h
    let : Subsingleton (space P) := ⟨fun x y => (h x).trans (h y).symm⟩
    infer_instance

end Teichmuller.Gardiner.Jets
end
