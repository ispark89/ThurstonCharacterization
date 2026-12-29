/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.CylinderParam
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FlatPresentation
public import Foundations.Quasiconformal.Tensor.QCTensor

@[expose] public section
open Surface Surface.FiniteType
/-! # The Beltrami tensor of a quadratic differential

Pull back the differential in each finite holomorphic parameter. Its
normalized conjugate is set to zero at zeroes and punctures. For the
negative real direction the tensor is constant on every univalent
horizontal strip patch. -/
open Surface Thurston Set Filter Topology MeasureTheory
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.Tensor
open Surface.Beltrami

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  {P : Set X} (q : QuadraticDifferential P)

private def basisAt (x : X) : Coordinate X := ⟨chartAt ℂ x,chart_mem_atlas _ _⟩

private def readQ (p : Param X) (e : Coordinate X) (z : ℂ) :=
  q.coeff e (e.val (p.f z)) * deriv (e.val ∘ p.f) z ^ 2

private def pullQ (p : Param X) (z : ℂ) := readQ q p (basisAt (p.f z)) z

variable [IsManifold 𝓘(ℂ) ω X]

private theorem coord_diff {g : ℂ → X} {z : ℂ} (dg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z)
    (e : Coordinate X) (hz : g z ∈ e.val.source) : DifferentiableAt ℂ (e.val ∘ g) z := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) e.property hz).comp z dg)

private theorem readQ_eq (p : Param X) (e : Coordinate X)
    {z : ℂ} (hz : z ∈ p.U) (he : p.f z ∈ e.val.source) :
    readQ q p e z = pullQ q p z := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  let b := basisAt (p.f z)
  have hb : p.f z ∈ b.val.source := mem_chart_source _ _
  change readQ q p e z = readQ q p b z
  unfold readQ
  by_cases h : p.f z ∈ P
  · rw [q.zero_off e _ (.inr (by rwa [e.val.left_inv he])),
      q.zero_off b _ (.inr (by rwa [b.val.left_inv hb])),zero_mul,zero_mul]
  have g := p.hol.mdifferentiableAt (p.op.mem_nhds hz)
  have d := coord_diff g e he
  have t := coord_diff
    (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) e.property (e.val.map_source he)) b
    (by rwa [e.val.left_inv he])
  have eq : b.val ∘ p.f =ᶠ[𝓝 z] (b.val ∘ e.val.symm) ∘ (e.val ∘ p.f) := by
    filter_upwards [g.continuousAt (e.val.open_source.mem_nhds he)] with w hw
    exact congrArg b.val (e.val.left_inv hw).symm
  rw [eq.deriv_eq,deriv_comp z t d,q.overlap e b _ he hb h,mul_pow,mul_assoc]
  rfl

private theorem pullQ_cont (p : Param X) {z : ℂ} (hz : z ∈ p.U) (hp : p.f z ∉ P) :
    ContinuousAt (pullQ q p) z := by
  let e := basisAt (p.f z)
  have he : p.f z ∈ e.val.source := mem_chart_source _ _
  have cg := p.hol.continuousOn.continuousAt (p.op.mem_nhds hz)
  have near : ∀ᶠ w in 𝓝 z, w ∈ p.U ∧ p.f w ∈ e.val.source :=
    inter_mem (p.op.mem_nhds hz) (cg (e.val.open_source.mem_nhds he))
  have a : AnalyticAt ℂ (e.val ∘ p.f) z := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [near] with w hw
    exact coord_diff (p.hol.mdifferentiableAt (p.op.mem_nhds hw.1)) e hw.2
  have c := q.analytic e _ (e.val.map_source he) (by rwa [e.val.left_inv he])
  have ce : ContinuousAt (readQ q p e) z :=
    (c.continuousAt.comp_of_eq a.continuousAt rfl).mul (a.deriv.continuousAt.pow 2)
  exact ce.congr (near.mono fun _ h => readQ_eq q p e h.1 h.2)


private theorem pullQ_comp (p r : Param X) {D : Set ℂ} (op : IsOpen D)
    (sub : D ⊆ p.U) {h : ℂ → ℂ} (dh : DifferentiableOn ℂ h D) (range : MapsTo h D r.U)
    (comp : EqOn p.f (r.f ∘ h) D) {z : ℂ} (hz : z ∈ D) :
    pullQ q p z = pullQ q r (h z) * deriv h z ^ 2 := by
  let e := basisAt (r.f (h z))
  have he : r.f (h z) ∈ e.val.source := mem_chart_source _ _
  have ep : p.f z ∈ e.val.source := by rwa [comp hz]
  have d := coord_diff (r.hol.mdifferentiableAt (r.op.mem_nhds (range hz))) e he
  have eq : e.val ∘ p.f =ᶠ[𝓝 z] (e.val ∘ r.f) ∘ h :=
    (op.eventually_mem hz).mono fun _ hw => congrArg e.val (comp hw)
  rw [← readQ_eq q p e (sub hz) ep,← readQ_eq q r e (range hz) he]
  unfold readQ
  rw [eq.deriv_eq,deriv_comp z d (dh.differentiableAt (op.mem_nhds hz)),
    comp hz,mul_pow,mul_assoc]
  rfl

private def direction (k : ℝ) (u : ℂ) := -(k:ℂ) * conj u / (‖u‖ : ℂ)

private theorem direction_bound {k : ℝ} (kn : 0 ≤ k) (u : ℂ) : ‖direction k u‖ ≤ k := by
  by_cases h : u = 0
  · simpa [direction,h] using kn
  rw [direction,norm_div,norm_mul,norm_neg,Complex.norm_conj,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg kn,Real.norm_of_nonneg (norm_nonneg _),
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h)]

private theorem direction_chain (k : ℝ) (u d : ℂ) (hd : d ≠ 0) :
    direction k (u * d^2) = direction k u * conj d / d := by
  have he : ((‖d‖^2 : ℝ) : ℂ) = d * conj d := by
    rw [← Complex.normSq_eq_norm_sq,Complex.mul_conj]
  by_cases h : u = 0
  · simp [direction,h]
  have n : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
  have cd : conj d ≠ 0 := by simpa using hd
  unfold direction
  rw [map_mul,map_pow,norm_mul,norm_pow,Complex.ofReal_mul,he]
  field_simp

variable [T2Space X]

private theorem param_direction (fin : P.Finite) {k : ℝ} (kn : 0 ≤ k) (p : Param X) :
    ∃ m : Planar, ‖m‖ ≤ k ∧ (∀ᵐ z : ℂ, z ∉ p.U → m z = 0) ∧
      ∀ᵐ z : ℂ, z ∈ p.U → m z = direction k (pullQ q p z) := by
  classical
  let D := p.U ∩ p.f ⁻¹' Pᶜ
  have op : IsOpen D := p.hol.continuousOn.isOpen_inter_preimage p.op fin.isClosed.isOpen_compl
  have c : ContinuousOn (pullQ q p) D :=
    fun _ h => (pullQ_cont q p h.1 h.2).continuousWithinAt
  let F := D.piecewise (pullQ q p) (fun _ => 0)
  have m : Measurable F := c.measurable_piecewise continuousOn_const op.measurableSet
  have md : Measurable (direction k ∘ F) := by
    simp only [direction,Function.comp_def]
    fun_prop
  obtain ⟨u,b,off,onU⟩ := bounded_extension p.op md kn
    (Eventually.of_forall fun _ _ => direction_bound kn _)
  refine ⟨u,b,off,?_⟩
  filter_upwards [onU] with z hz h
  rw [hz h,Function.comp_apply]
  congr 1
  by_cases hp : p.f z ∈ P
  · let e := basisAt (p.f z)
    have he : p.f z ∈ e.val.source := mem_chart_source _ _
    unfold F
    rw [piecewise_eq_of_notMem _ _ _ (show z ∉ D from fun l => l.2 hp)]
    change 0 = readQ q p e z
    rw [readQ,q.zero_off e _ (.inr (by rwa [e.val.left_inv he])),zero_mul]
  exact piecewise_eq_of_mem _ _ _ (show z ∈ D from ⟨h,hp⟩)


/-- The normalized conjugate of a quadratic differential defines a bounded
compatible tensor in all holomorphic parameters. Its values at poles
and critical points are immaterial. -/
theorem quadratic_tensor (fin : P.Finite) (q : QuadraticDifferential P)
    {k : ℝ} (kn : 0 ≤ k) (kl : k < 1) :
    ∃ μ : Ball X, ‖μ.val‖ ≤ k ∧ ∀ (p : Param X), ∀ᵐ z : ℂ, z ∈ p.U →
      ∀ e : Coordinate X, p.f z ∈ e.val.source →
        let v := q.coeff e (e.val (p.f z)) * deriv (e.val ∘ p.f) z ^ 2
        μ.val p z = -(k:ℂ) * conj v / (‖v‖ : ℂ) := by
  choose a n off eq using param_direction q fin kn
  let m : Ambient X := BoundedContinuousFunction.ofNormedAddCommGroup a
    continuous_of_discreteTopology k n
  have cm : Compatible m := by
    refine ⟨off,?_⟩
    intro p r D op sub h dh range comp
    have finite (x : ℂ) : (D ∩ h ⁻¹' {x}).Finite := by
      apply (p.fin (r.f x)).subset
      rintro z ⟨hz,he⟩
      exact ⟨sub hz,(comp hz).trans (congrArg r.f (show h z = x from he))⟩
    filter_upwards [regular_ae op dh finite,eq p,
      ae_preimage_on_regular h (ae_iff.mp (eq r))] with z reg ep pull hz
    have d := (dh.analyticAt (op.mem_nhds hz)).hasStrictDerivAt
    have er := not_not.mp (pull ⟨_,d,reg hz⟩)
    change a p z = a r (h z) * _ / _
    rw [ep (sub hz),er (range hz),pullQ_comp q p r op sub dh range comp hz]
    exact direction_chain k _ _ (reg hz)
  have lm : ‖m‖ ≤ k := (BoundedContinuousFunction.norm_le kn).mpr n
  refine ⟨⟨m,cm,lm.trans_lt kl⟩,lm,?_⟩
  intro p
  filter_upwards [eq p] with z ez hz e he
  exact (ez hz).trans (congrArg (direction k) (readQ_eq q p e hz he).symm)

/-- On a horizontal cylinder the pulled-back coefficient is the negative
constant in each restricted parameter, regardless of the chosen chart. -/
theorem cylinder_tensor (fin : P.Finite) (q : QuadraticDifferential P) (A : Cylinder P)
    (hor : q.horizontal A) {k : ℝ} (kn : 0 ≤ k) (kl : k < 1) :
    ∃ μ : Ball X, ‖μ.val‖ ≤ k ∧ ∀ (U : Set ℂ) (op : IsOpen U) (sub : U ⊆ strip A.h)
      (inj : InjOn A.g U), ∀ᵐ z : ℂ, z ∈ U → μ.val (cylinderParam A U op sub inj) z = -(k:ℂ) := by
  obtain ⟨μ,b,eq⟩ := quadratic_tensor fin q kn kl
  refine ⟨μ,b,?_⟩
  intro U op sub inj
  filter_upwards [eq (cylinderParam A U op sub inj)] with z h hz
  let e := basisAt (A.g z)
  have he : A.g z ∈ e.val.source := mem_chart_source _ _
  have hq := h hz e he
  change μ.val _ z = direction k (q.coeff e (e.val (A.g z)) * deriv (e.val ∘ A.g) z ^ 2) at hq
  simpa [hor z (sub hz) e he,direction] using hq

end Quasiconformal.Tensor
end
