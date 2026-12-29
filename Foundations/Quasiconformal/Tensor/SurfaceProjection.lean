/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.SurfaceProjectionCore
public import Foundations.TeichmullerSpaces.GeometryBase

@[expose] public section
open Surface Surface.FiniteType
open Surface Thurston Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace Quasiconformal.Tensor

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.analytic

variable {S T : Type}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
  [ConnectedSpace T] [ChartedSpace Plane T] [OrientedSurface T]

variable {A : Base T} {B : Base S}

/-- Use the Beltrami tensor of a single extremal representative. -/
theorem projection_surjective [CompactSpace T] (I : Integration A)
    {P : Set T} (fin : P.Finite) (ft : Surface.HasFiniteType T) : Function.Surjective (projection I P) := by
  intro y
  obtain ⟨N,rfl⟩ := Quotient.exists_rep (s := TeichSetoid T P) y
  let : CompactSpace A.X := A.f.compactSpace
  let : ConnectedSpace A.X := A.connected
  let : SecondCountableTopology A.X := A.secondCountable
  obtain ⟨u,qc,orient,iso⟩ := (External.teich_extremal fin ft (A.remark P) N _).2 le_rfl
  obtain ⟨m,hu⟩ := fixed_tensor A.f A.orientation u orient qc
  let v := A.f.symm.trans (I.deform m).f
  have hv : Solves m v := I.solves _
  refine ⟨m,TeichmullerSpace.mk_eq_mk.mpr
    ⟨v.symm.trans u,transition hu hv,transition hv hu,?_⟩⟩
  change SurfaceIsotopicRel ((I.deform m).f.trans (v.symm.trans u)).toContinuousMap
    N.f.toContinuousMap P
  have eq : (I.deform m).f.trans (v.symm.trans u) = A.f.trans u := by
    ext1 x
    change u (A.f ((I.deform m).f.symm ((I.deform m).f x))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  rw [eq]
  exact iso


theorem forget_projection (I : Integration A) {P Q : Set T} (sub : P ⊆ Q)
    (μ : Ball A.X) : TeichmullerSpace.forget sub (projection I Q μ) = projection I P μ := rfl

variable (F : MarkedCover S T) (I : Integration A) (J : Integration B)
  (r : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F.inModel A B))

/-- The pullback of a coefficient solves the *marked* graph, with the
entire preimage of P still marked. -/
theorem pull_graph (μ : Ball A.X) :
    F.Graph (projection I F.P μ) (projection J (F.f ⁻¹' F.P)
      (pullBall r (F.model_finite A B) μ)) := by
  let ν := pullBall r (F.model_finite A B) μ
  let a := I.deform μ
  let b := J.deform ν
  refine ⟨a.remark F.P, b.remark (F.f ⁻¹' F.P), rfl, rfl, ?_⟩
  have e : F.inModel (a.remark F.P) (b.remark (F.f ⁻¹' F.P)) =
      (A.f.symm.trans a.f) ∘ F.inModel A B ∘ (B.f.symm.trans b.f).symm := by
    funext z
    change a.f (F.f (b.f.symm z)) = a.f (A.f.symm (A.f (F.f (B.f.symm (B.f (b.f.symm z))))))
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  rw [e]
  exact holomorphic_square r (F.model_finite A B) (I.solves μ) (J.solves ν)


abbrev Space (I : Integration A) (P : Set T) := Quotient (Setoid.ker (projection I P))

def classOf (I : Integration A) (P : Set T) (μ : Ball A.X) : Space I P := Quotient.mk _ μ

/-- The intrinsic holomorphic germs on the quotient, defined by local
holomorphic coefficient lifts. This uses no metric or analytic atlas. -/
def Plot {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (I : Integration A)
    (P : Set T) (t : E) (u : E → Space I P) : Prop :=
  ∃ m : E → Ball A.X, Family t m ∧ u =ᶠ[𝓝 t] classOf I P ∘ m

def forget {P Q : Set T} (sub : P ⊆ Q) : Space I Q → Space I P :=
  Quotient.map id (fun _ _ h => congrArg (TeichmullerSpace.forget sub) h)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem forget_plot {P Q : Set T} (sub : P ⊆ Q)
    {t : E} {u : E → Space I Q} (h : Plot I Q t u) : Plot I P t (forget I sub ∘ u) := by
  obtain ⟨m,hm,e⟩ := h
  exact ⟨m,hm,e.fun_comp (forget I sub)⟩

variable [CompactSpace S]

theorem pull_respects {μ ν : Ball A.X} (h : projection I F.P μ = projection I F.P ν) :
    projection J (F.f ⁻¹' F.P) (pullBall r (F.model_finite A B) μ) =
      projection J (F.f ⁻¹' F.P) (pullBall r (F.model_finite A B) ν) := by
  have a := pull_graph F I J r μ
  rw [h] at a
  exact F.single_valued a (pull_graph F I J r ν)

def pullQuotient : Space I F.P → Space J (F.f ⁻¹' F.P) :=
  Quotient.map (pullBall r (F.model_finite A B)) (fun _ _ => pull_respects F I J r)

/-- In the intrinsic complex structure, a holomorphic family pulls back
holomorphically. This allows arbitrary genus, number of punctures, and
any finite holomorphic map whose branch values lie among the marks. -/
theorem pull_plot {t : E} {u : E → Space I F.P} (h : Plot I F.P t u) :
    Plot J (F.f ⁻¹' F.P) t (pullQuotient F I J r ∘ u) := by
  obtain ⟨m,hm,e⟩ := h
  exact ⟨_,pull_family r (F.model_finite A B) hm,e.fun_comp (pullQuotient F I J r)⟩

theorem pull_forget_plot {Q : Set S} (sub : Q ⊆ F.f ⁻¹' F.P)
    {t : E} {u : E → Space I F.P} (h : Plot I F.P t u) :
    Plot J Q t (forget J sub ∘ pullQuotient F I J r ∘ u) :=
  forget_plot J sub (pull_plot F I J r h)

variable [CompactSpace T]

omit [CompactSpace S] in
include r J I in
/-- A section is unnecessary for totality. It suffices that the target
marked classes admit some QC representative in the reference coordinate. -/
theorem graph_total (ft : Surface.HasFiniteType T)
    (x : TeichmullerSpace T F.P) : ∃ y, F.Graph x y := by
  obtain ⟨μ,rfl⟩ := projection_surjective I F.pcf ft x
  exact ⟨_,pull_graph F I J r μ⟩


def fullPullback (ft : Surface.HasFiniteType T) (x : TeichmullerSpace T F.P) : TeichmullerSpace S (F.f ⁻¹' F.P) :=
  (graph_total F I J r ft x).choose

theorem full_graph (ft : Surface.HasFiniteType T) (x : TeichmullerSpace T F.P) (y : TeichmullerSpace S (F.f ⁻¹' F.P)) :
    F.Graph x y ↔ fullPullback F I J r ft x = y := by
  have g : F.Graph x (fullPullback F I J r ft x) := (graph_total F I J r ft x).choose_spec
  exact ⟨F.single_valued g, fun e => e ▸ g⟩

theorem pull_projection (ft : Surface.HasFiniteType T) (μ : Ball A.X) :
    fullPullback F I J r ft (projection I F.P μ) =
      projection J (F.f ⁻¹' F.P) (pullBall r (F.model_finite A B) μ) :=
  (full_graph F I J r ft _ _).mp (pull_graph F I J r μ)

/-- Compatibility with the original sphere construction, including all
preimages before one forgets any extra marks. -/
theorem fullPullback_thurston (G : ThurstonMap S) {C : Base S}
    (K : Integration C) (g : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((MarkedCover.ofThurston G).inModel C B)) :
    fullPullback (MarkedCover.ofThurston G) K J g (Or.inl G.sphere) = G.fullPullback := by
  funext x
  exact (MarkedCover.full_agrees G
    ((full_graph (MarkedCover.ofThurston G) K J g (Or.inl G.sphere) x _).mpr rfl)).symm

end Quasiconformal.Tensor
end
