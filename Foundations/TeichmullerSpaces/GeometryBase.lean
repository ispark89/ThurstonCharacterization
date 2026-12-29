/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.InfimumMetric
public import Foundations.TeichmullerSpaces.TeichmullerTheorems
public import Foundations.Quasiconformal.Rings.InverseMarking
public import Foundations.Quasiconformal.Tensor.SurfaceIntegration

@[expose] public section
open Quasiconformal.Rings Teichmuller.Extremal
open Surface Thurston Set
open scoped Manifold
noncomputable section
namespace Surface
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

/-- Existence and extremality give a common sharp distortion in the
forward and reverse marking classes. Inverting the markings only requires
a topological argument because the Teichmüller map has a two-sided ring
bound. -/
theorem _root_.Surface.FiniteType.teichmuller_minimum_both [CompactSpace S] (fin : P.Finite) (ft : Surface.HasFiniteType S)
    (M N : MarkedRiemannSurface S P) :
    ∃ K : ℝ, Surface.FiniteType.RepresentsQC M N K ∧ Surface.FiniteType.RepresentsQC N M K ∧
      ∀ L, Surface.FiniteType.LowerBound M N K L := by
  let := M.topology
  let := N.topology
  obtain ⟨K,h,th⟩ := Teichmuller.teichmuller_existence_finite_type fin ft M N
  obtain ⟨pos,iso,qc,inv,dir⟩ := th
  refine ⟨K,⟨h,qc,pos,iso⟩,⟨h.symm,inv,Quasiconformal.Rings.inverse_marking M N h pos iso⟩,?_⟩
  intro L g bd rel
  exact Teichmuller.Hubbard.teichmuller_extremality M N fin (h := h) ⟨pos,iso,qc,inv,dir⟩ bd rel

/-- The former minimum assumption follows from Teichmüller's existence
and extremality theorems on the specified finite-type surface. -/
theorem External.teichmuller_minimum [CompactSpace S] (fin : P.Finite) (ft : Surface.HasFiniteType S)
    (M N : MarkedRiemannSurface S P) :
    ∃ K : ℝ, Surface.FiniteType.RepresentsQC M N K ∧ ∀ L, Surface.FiniteType.LowerBound M N K L := by
  obtain ⟨K,r,_,low⟩ := Surface.FiniteType.teichmuller_minimum_both fin ft M N
  exact ⟨K,r,low⟩

/-- The infimum in the definition of Teichmüller distance is attained:
a corollary of Teichmüller existence and extremality, not a premise
of the definition. -/
theorem External.qcInf_isLeast [CompactSpace S] (fin : P.Finite) (ft : Surface.HasFiniteType S)
    (M N : MarkedRiemannSurface S P) :
    IsLeast {J : ℝ | Surface.FiniteType.RepresentsQC M N J} (qcInf M N) :=
  Surface.FiniteType.qcInf_isLeast_of_sharp (External.teichmuller_minimum fin ft M N)

/-- Attainment identifies the quotient distance with the sharp threshold.
Conformal rigidity at K = 1 follows from the ring theory. -/
theorem External.finite_extremal [CompactSpace S] (fin : P.Finite) (ft : Surface.HasFiniteType S)
    (M N : MarkedRiemannSurface S P) : Surface.FiniteType.ExtremalPair M N := by
  obtain ⟨K,r,rev,low⟩ := Surface.FiniteType.teichmuller_minimum_both fin ft M N
  have eq : Teichmuller.Extremal.qcInf M N = K := by
    refine le_antisymm r.inf_le (le_csInf ⟨K,r⟩ ?_)
    rintro J ⟨g,qc,_,iso⟩
    exact low J g qc iso
  unfold Surface.FiniteType.ExtremalPair
  dsimp only
  rw [Surface.FiniteType.distance_mk,eq,show 2 * (Real.log K / 2) = Real.log K by ring,
    Real.exp_log (zero_lt_one.trans_le r.one_le)]
  exact ⟨low,r,rev,fun one => Surface.FiniteType.RepresentsQC.rigid (one ▸ r)⟩

/-- The metric axioms follow from composition, inversion and rigidity. -/
theorem External.existsTeichMetric [CompactSpace S] (fin : P.Finite) (ft : Surface.HasFiniteType S) :
    ∃ m : MetricSpace (TeichmullerSpace S P),
      ∀ x y : TeichmullerSpace S P, @dist _ m.toDist x y = Surface.FiniteType.distance x y :=
  Surface.FiniteType.metric_of_extremal (External.finite_extremal fin ft)

/-- Teichmüller's extremal mapping theorem for compact marked surfaces.
The compactification is supplied with a finite-type witness. -/
theorem External.teich_extremal {P : Set S} [CompactSpace S] (fin : P.Finite) (ft : Surface.HasFiniteType S)
    (M N : MarkedRiemannSurface S P) (K : ℝ) :
    letI := M.topology
    letI := M.charted
    letI := N.topology
    letI := N.charted
    let D := Real.exp (2 * Surface.FiniteType.distance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N))
    (∀ h : M.X ≃ₜ N.X, Surface.FiniteType.RingQC K h →
      SurfaceIsotopicRel (M.f.trans h).toContinuousMap N.f.toContinuousMap P → D ≤ K) ∧
    (D ≤ K → ∃ h : M.X ≃ₜ N.X, Surface.FiniteType.RingQC K h ∧ IsOrientationPreservingMarking (M.f.trans h) ∧
      SurfaceIsotopicRel (M.f.trans h).toContinuousMap N.f.toContinuousMap P) :=
  Surface.FiniteType.extremal_threshold (External.finite_extremal fin ft) M N K

@[instance_reducible] def _root_.Surface.FiniteType.metric [CompactSpace S] (fin : P.Finite) (ft : Surface.HasFiniteType S) :
    MetricSpace (TeichmullerSpace S P) := (External.existsTeichMetric fin ft).choose

theorem _root_.Surface.FiniteType.metric_dist [CompactSpace S] (fin : P.Finite) (ft : Surface.HasFiniteType S) :
    letI := Surface.FiniteType.metric fin ft
    ∀ x y : TeichmullerSpace S P, dist x y = Surface.FiniteType.distance x y :=
  (External.existsTeichMetric fin ft).choose_spec

/-- DH §3(ii), p. 271. Agreement on P already follows from the relative
isotopy. The left side uses the same markings as the quotient. -/
theorem teichmuller_threshold [CompactSpace S] (fin : P.Finite) (ft : Surface.HasFiniteType S)
    (M N : MarkedRiemannSurface S P) (K : ℝ) :
    letI := Surface.FiniteType.metric fin ft
    Surface.FiniteType.RepresentsQC M N K ↔
      Real.exp (2 * dist (TeichmullerSpace.mk M) (TeichmullerSpace.mk N)) ≤ K := by
  let := Surface.FiniteType.metric fin ft
  rw [Surface.FiniteType.metric_dist fin ft]
  have h := External.teich_extremal fin ft M N K
  refine ⟨?_,h.2⟩
  rintro ⟨g,qc,_,iso⟩
  exact h.1 g qc iso

variable (F : ThurstonMap S)

@[instance_reducible] def teichMetric : MetricSpace (TeichmullerSpace S F.P) :=
  letI := F.sphere.some.symm.compactSpace
  Surface.FiniteType.metric F.pcf (Or.inl F.sphere)

theorem teichMetric_dist :
    letI := teichMetric F
    ∀ x y : TeichmullerSpace S F.P, dist x y = extremalDistance x y := by
  let := F.sphere.some.symm.compactSpace
  exact fun x y => (Surface.FiniteType.metric_dist F.pcf (Or.inl F.sphere) x y).trans (Surface.FiniteType.distance_sphere F.sphere x y)

/-- Forget the isotopy class of the marking but keep each label. -/
def LabelRel (P : Set S) (x y : TeichmullerSpace S P) : Prop :=
  ∃ M N : MarkedRiemannSurface S P,
    TeichmullerSpace.mk M = x ∧ TeichmullerSpace.mk N = y ∧
    (letI := M.topology
     letI := M.charted
     letI := N.topology
     letI := N.charted
     ∃ e : M.X ≃ₜ N.X, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧
       MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm ∧ ∀ p ∈ P, e (M.f p) = N.f p)

def SameLabels := LabelRel F.P
def Moduli := Quot (SameLabels F)
def proj : TeichmullerSpace S F.P → Moduli F := Quot.mk (SameLabels F)
@[instance_reducible] def moduliTopology : TopologicalSpace (Moduli F) :=
  letI := teichMetric F
  TopologicalSpace.coinduced (proj F) inferInstance

end Surface
end

/-! ## The marked sphere atlas used in §2 and genus-zero uniformization -/
open Thurston.Sphere
open scoped ContDiff Thurston.Sphere
namespace Surface
variable {S : Type}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]

/-- Coordinates of the labels remaining after fixing the images of three of them. -/
abbrev LabelSpace (F : ThurstonMap S) := Fin (F.P.ncard - 3) → ℂ

/-- The preferred charts record the locations of the remaining labels
when a fixed ordered triple has been placed at 0, 1 and infinity. -/
def NormalizedAtlas (F : ThurstonMap S) :
    letI := teichMetric F
    ChartedSpace (LabelSpace F) (TeichmullerSpace S F.P) → Prop :=
  letI := teichMetric F
  fun A =>
    letI := A
    ∀ _ : 3 ≤ F.P.ncard,
    ∃ (a b c : F.P) (l : Fin (F.P.ncard - 3) ↪ F.P),
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ Set.range l = ({a, b, c} : Set F.P)ᶜ ∧
      ∀ (τ σ : TeichmullerSpace S F.P), σ ∈ (chartAt (LabelSpace F) τ).source →
        ∃ (m : S ≃ₜ Y) (hm : PositiveMarking m),
          σ = TeichmullerSpace.mk (hm.marked F.P) ∧
          m a = ((0 : ℂ) : Y) ∧ m b = ((1 : ℂ) : Y) ∧ m c = OnePoint.infty ∧
          ∀ i, m (l i) = (((chartAt (LabelSpace F) τ) σ i : ℂ) : Y)

namespace FiniteType
/-- Complex dimension, including g=1 with no marked points. -/
def dim (g n : ℕ) : ℕ :=
  if g = 1 ∧ n = 0 then 1 else n + 3*g - 3

def Genus (S : Type) [TopologicalSpace S] (g : ℕ) : Prop :=
  (g = 0 ∧ Nonempty (S ≃ₜ OnePoint ℂ)) ∨ HasTopologicalGenus S g

abbrev Model (g : ℕ) (P : Set S) := Fin (dim g P.ncard) → ℂ

variable {P : Set S}

/-- Genus-zero normalization is required only for a sphere. The complex
dimension in positive genus includes the moduli of the compactification. -/
def ChartNormalization (g : ℕ) [TopologicalSpace (TeichmullerSpace S P)] :
    ChartedSpace (Model g P) (TeichmullerSpace S P) → Prop :=
  fun A =>
    letI := A
    ∀ _ : g = 0, ∀ _ : 3 ≤ P.ncard,
    ∃ (a b c : P) (l : Fin (dim g P.ncard) ↪ P),
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ Set.range l = ({a, b, c} : Set P)ᶜ ∧
      ∀ (τ σ : TeichmullerSpace S P), σ ∈ (chartAt (Model g P) τ).source →
        ∃ (m : S ≃ₜ Y) (hm : PositiveMarking m),
          σ = TeichmullerSpace.mk (hm.marked P) ∧
          m a = ((0 : ℂ) : Y) ∧ m b = ((1 : ℂ) : Y) ∧ m c = OnePoint.infty ∧
          ∀ i, m (l i) = (((chartAt (Model g P) τ) σ i : ℂ) : Y)

/-- The normalization condition for the topology supplied by the extremal metric. -/
def Preferred (g : ℕ) (fin : P.Finite) (ft : Surface.HasFiniteType S) :
    letI := metric fin ft
    ChartedSpace (Model g P) (TeichmullerSpace S P) → Prop :=
  letI := metric fin ft
  ChartNormalization g

/-- Only the selected charts are needed. This drops any extraneous charts
in a topological atlas to which no normalization hypothesis applies. -/
@[instance_reducible] def selectedCharts {E T : Type*} [TopologicalSpace E]
    [TopologicalSpace T] (A : ChartedSpace E T) : ChartedSpace E T where
  atlas := Set.range A.chartAt
  chartAt := A.chartAt
  mem_chart_source := A.mem_chart_source
  chart_mem_atlas x := ⟨x,rfl⟩

/-- If the selected charts agree on every overlap, their transition maps
are restrictions of the identity and hence analytic. -/
theorem analytic_of_chart_agreement {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace T] (A : ChartedSpace E T)
    (agree : ∀ x y z, z ∈ (A.chartAt x).source → z ∈ (A.chartAt y).source →
      A.chartAt x z = A.chartAt y z) :
    letI := selectedCharts A
    IsManifold 𝓘(ℂ,E) ω T := by
  let := selectedCharts A
  apply isManifold_of_contDiffOn
  rintro e e' ⟨x,rfl⟩ ⟨y,rfl⟩
  apply contDiff_id.contDiffOn.congr
  intro z hz
  have hz' := hz.1
  change z ∈ (A.chartAt x).target ∧ (A.chartAt x).symm z ∈ (A.chartAt y).source at hz'
  exact (agree y x _ hz'.2 ((A.chartAt x).map_target hz'.1)).trans
    ((A.chartAt x).right_inv hz'.1)

omit [CompactSpace S] in
/-- Normalize at the same three labels over the entire space. Equivalent
normalized markings have identical positions at all labels. -/
theorem preferred_overlap [TopologicalSpace (TeichmullerSpace S P)] :
    ∀ A : ChartedSpace (Model 0 P) (TeichmullerSpace S P),
      ChartNormalization 0 A → ∀ x y z, z ∈ (A.chartAt x).source → z ∈ (A.chartAt y).source →
        A.chartAt x z = A.chartAt y z := by
  intro A pref x y z hx hy
  by_cases hp : 3 ≤ P.ncard
  · obtain ⟨a,b,c,l,ab,bc,ac,_,rep⟩ := pref rfl hp
    obtain ⟨m,hm,r,ma,mb,mc,ml⟩ := rep x z hx
    obtain ⟨n,hn,s,na,nb,nc,nl⟩ := rep y z hy
    obtain ⟨e,he,_,iso⟩ := TeichmullerSpace.mk_eq_mk.mp (r.symm.trans s)
    change Y ≃ₜ Y at e
    change SurfaceIsotopicRel (m.trans e).toContinuousMap n.toContinuousMap P at iso
    have fix (p : P) : e (m p) = n p := eqOn_of_isotopic iso p.property
    have inj := m.injective.comp (Subtype.val_injective (p := (· ∈ P)))
    have ident := fixes_three he (inj.ne ab) (inj.ne ac) (inj.ne bc)
      ((fix a).trans (na.trans ma.symm)) ((fix b).trans (nb.trans mb.symm))
      ((fix c).trans (nc.trans mc.symm))
    funext i
    apply OnePoint.coe_injective
    exact (ml i).symm.trans ((ident _).symm.trans ((fix (l i)).trans (nl i)))
  · funext i
    have hi := i.isLt
    simp [dim] at hi
    omega

omit [CompactSpace S] in
theorem sphere_atlas_of_preferred [TopologicalSpace (TeichmullerSpace S P)] :
    ∀ A : ChartedSpace (Model 0 P) (TeichmullerSpace S P), ChartNormalization 0 A →
      letI := selectedCharts A
      IsManifold 𝓘(ℂ,Model 0 P) ω (TeichmullerSpace S P) ∧ ChartNormalization 0 (selectedCharts A) := by
  intro A pref
  exact ⟨analytic_of_chart_agreement A (preferred_overlap A pref),pref⟩

end FiniteType

end Surface
