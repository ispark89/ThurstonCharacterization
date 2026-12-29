/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.LocalMap
public import Mathlib.Topology.Homotopy.Lifting
@[expose] public section


open Filter Topology Set Metric Complex InnerProductSpace Real
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

/-- The phase is discrete for analytic continuation. -/
@[ext] structure Phase where
  val : ℂ
  unit : ‖val‖ = 1

instance : TopologicalSpace Phase := ⊥
instance : DiscreteTopology Phase := ⟨rfl⟩
def phaseOne : Phase := ⟨1,norm_one⟩
def adjustPhase (a b : ℂ) (v : Phase) : Phase :=
  if h : ‖v.val * (a/b)‖ = 1 then ⟨_,h⟩ else v

lemma adjust_val {a b : ℂ} (h : ‖a‖ = ‖b‖) (n : b ≠ 0) (v : Phase) :
    (adjustPhase a b v).val = v.val * (a/b) := by
  have e : ‖v.val * (a/b)‖ = 1 := by rw [norm_mul,v.unit,norm_div,h,div_self (norm_ne_zero_iff.mpr n),one_mul]
  simp only [adjustPhase,dite_eq_left e]

lemma adjust_same (a : ℂ) (v : Phase) : adjustPhase a a v = v := by
  by_cases n : a = 0
  · simp [adjustPhase,n]
  apply Phase.ext
  rw [adjust_val rfl n,div_self n,mul_one]

variable {X : Type*} [TopologicalSpace X] {p : X}

/-- Only the distinguished patch meets the zero. -/
structure Branches (X : Type*) [TopologicalSpace X] (p : X) where
  U : X → Set X
  f : X → X → ℂ
  op : ∀ x, IsOpen (U x)
  mem : ∀ x, x ∈ U x
  only : ∀ x, p ∈ U x → x = p
  nz : ∀ x y, y ∈ U x → y ≠ p → f x y ≠ 0
  same : ∀ i j y, y ∈ U i → y ∈ U j → ‖f i y‖ = ‖f j y‖
  ratio : ∀ i j y, y ∈ U i → y ∈ U j → y ≠ p →
    ∀ᶠ t in 𝓝 y, f i t / f j t = f i y / f j y

def Branches.core (a : Branches X p) : FiberBundleCore X X Phase where
  baseSet := a.U
  isOpen_baseSet := a.op
  indexAt := id
  mem_baseSet_at := a.mem
  coordChange i j y := adjustPhase (a.f i y) (a.f j y)
  coordChange_self := fun _ _ _ v => adjust_same _ v
  continuousOn_coordChange := by
    intro i j
    rintro ⟨y,v⟩ ⟨⟨hi,hj⟩,_⟩
    apply ContinuousAt.continuousWithinAt
    by_cases n : y = p
    · subst y
      rw [a.only i hi,a.only j hj]
      change ContinuousAt (fun t : X × Phase => adjustPhase (a.f p t.1) (a.f p t.1) t.2) (p,v)
      simp only [adjust_same]
      exact continuousAt_snd
    apply (continuousAt_const (y := adjustPhase (a.f i y) (a.f j y) v)).congr
    have m : ∀ᶠ t : X × Phase in 𝓝 (y,v), t.2 = v :=
      continuousAt_snd (isOpen_discrete ({v} : Set Phase) |>.mem_nhds (mem_singleton v))
    filter_upwards [m,continuousAt_fst.eventually (a.ratio i j y hi hj n)] with t ht h
    simp only [ht,adjustPhase,h]
  coordChange_comp := by
    rintro i j k y ⟨⟨hi,hj⟩,hk⟩ v
    by_cases n : y = p
    · subst y
      rw [a.only i hi,a.only j hj,a.only k hk,adjust_same,adjust_same]
    have nj := a.nz j y hj n
    have nk := a.nz k y hk n
    apply Phase.ext
    rw [adjust_val (a.same j k y hj hk) nk, adjust_val (a.same i j y hi hj) nj,
      adjust_val (a.same i k y hi hk) nk]
    field_simp

theorem Branches.global [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (a : Branches X p) :
    ∃ F : X → ℂ, ∀ x, ∃ ξ : Phase, ∀ᶠ y in 𝓝 x, F y = ξ.val * a.f x y := by
  let Z := a.core
  have cov : IsCoveringMap Z.proj :=
    IsFiberBundle.isCoveringMap (F := Phase) (fun x => ⟨Z.localTriv x,a.mem x⟩)
  obtain ⟨s,⟨_,hs⟩,_⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id X) p
    (show Z.TotalSpace from ⟨p,phaseOne⟩) rfl
  have pr (x : X) : (s x).proj = x := congrFun hs x
  let v (x : X) : Phase := (s x).snd
  refine ⟨fun y => (v y).val * a.f y y, fun x => ?_⟩
  have m : (s x) ∈ (Z.localTriv x).source := by
    change (s x).proj ∈ a.U x
    rw [pr]
    exact a.mem x
  have t := ((Z.localTriv x).toOpenPartialHomeomorph.continuousAt m).comp (s.continuousAt (x := x))
  let ξ := (Z.localTriv x (s x)).2
  have k : ∀ᶠ y in 𝓝 x, (Z.localTriv x (s y)).2 = ξ :=
    t.snd (isOpen_discrete ({ξ} : Set Phase) |>.mem_nhds (mem_singleton ξ))
  refine ⟨ξ,?_⟩
  filter_upwards [k,(a.op x).mem_nhds (a.mem x)] with y h hy
  have h' : adjustPhase (a.f y y) (a.f x y) (v y) = ξ := by
    change adjustPhase (a.f (s y).proj (s y).proj) (a.f x (s y).proj) (v y) = ξ at h
    rwa [pr] at h
  rw [← h']
  by_cases n : y = p
  · subst y
    rw [a.only x hy,adjust_same]
  have nz := a.nz x y hy n
  rw [adjust_val (a.same y x y (a.mem y) hy) nz]
  field_simp
