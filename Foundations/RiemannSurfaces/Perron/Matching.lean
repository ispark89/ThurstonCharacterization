/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Peaks
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
@[expose] public section


open Filter Topology Set Metric Complex InnerProductSpace Real
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y] [CompactSpace Y] [ConnectedSpace X]
  [IsManifold 𝓘(ℂ) ω X] {i : X → Y} {B : Set Y}

def weight (B : Set Y) (t : Y) : ℝ := if t ∈ B then 0 else 1

omit [IsManifold 𝓘(ℂ) ω X] [T2Space X] [T2Space Y] in
lemma Border.strict (h : Border i) {H : Y → ℝ} (c : Continuous H)
    (a : Harmonic (H ∘ i)) (b : EqOn H (weight B) (range i)ᶜ)
    (ne : B.Nonempty) (sub : B ⊆ (range i)ᶜ) (t : Y) (ht : t ∈ range i) :
    H t < 1 := by
  have le := h.max c a.subharmonic (M := 1) (by
    intro y n
    rw [b n]
    unfold weight
    split <;> norm_num)
  obtain ⟨x,rfl⟩ := ht
  apply lt_of_le_of_ne (le _)
  intro e
  obtain ⟨w,hw⟩ := ne
  have q := a.subharmonic.plateau (M := 1) (fun z => le (i z)) (x := x) e
  have E : EqOn H (fun _ => 1) (range i) := by
    rintro _ ⟨z,rfl⟩
    exact q z
  have r : H w = 1 := E.closure c continuous_const (h.dense w)
  rw [b (sub hw),weight,ite_eq_left hw] at r
  norm_num at r

omit [IsManifold 𝓘(ℂ) ω X] [T2Space X] [T2Space Y] in
lemma Border.estimate (h : Border i) {U V H : Y → ℝ} {M : ℝ}
    (cu : Continuous U) (du : Harmonic (U ∘ i))
    (cv : Continuous V) (dv : Harmonic (V ∘ i))
    (ch : Continuous H) (dh : Harmonic (H ∘ i))
    (b : ∀ y ∉ range i, dist (U y) (V y) ≤ H y * M) (y : Y) :
    dist (U y) (V y) ≤ H y * M := by
  have aux (F G : Y → ℝ) (cf : Continuous F) (df : Harmonic (F ∘ i))
      (cg : Continuous G) (dg : Harmonic (G ∘ i))
      (l : ∀ t ∉ range i, F t - G t ≤ H t * M) : F y - G y ≤ H y * M := by
    have d : Harmonic ((F - G - M • H) ∘ i) := fun j hj =>
      ((df j hj).sub (dg j hj)).sub (dh j hj).const_smul
    have q := h.max ((cf.sub cg).sub (continuous_const.smul ch)) d.subharmonic (M := 0)
      (by
        intro t ht
        simp only [Pi.sub_apply,Pi.mul_apply,smul_eq_mul]
        linarith [l t ht]) y
    simp only [Pi.sub_apply,Pi.mul_apply,smul_eq_mul] at q
    linarith
  rw [Real.dist_eq,abs_le]
  have d (t) (ht : t ∉ range i) := abs_le.mp (show |U t - V t| ≤ H t * M from b t ht)
  exact ⟨by linarith [aux V U cv dv cu du (fun t ht => by linarith [(d t ht).1])],
    aux U V cu du cv dv (fun t ht => (d t ht).2)⟩

/-- Solve for unknown trace on an interior compact set via harmonic measure. -/
theorem Border.matching {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    (h : Border i) (p : Peaks i) (ne : B.Nonempty) (sub : B ⊆ (range i)ᶜ)
    (cw : ContinuousOn (weight B) (range i)ᶜ)
    (γ : A → Y) (cg : Continuous γ) (inside : ∀ t, γ t ∈ range i)
    (T : C(A, ℝ) → Y → ℝ) (ct : ∀ f, ContinuousOn (T f) (range i)ᶜ)
    (nt : ∀ f g, ∀ y ∉ range i, dist (T f y) (T g y) ≤ weight B y * dist f g) :
    ∃ (f : C(A, ℝ)) (U : Y → ℝ), Continuous U ∧ Harmonic (U ∘ i) ∧
      EqOn U (T f) (range i)ᶜ ∧ ∀ t, U (γ t) = f t := by
  obtain ⟨H,ch,dh,b⟩ := h.dirichlet p cw
  choose U cu du e using fun f => h.dirichlet p (ct f)
  let L (f : C(A, ℝ)) : C(A, ℝ) := ⟨U f ∘ γ,(cu f).comp cg⟩
  obtain ⟨x,_,mx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (ch.comp cg).continuousOn
  let k : NNReal := ⟨Max.max 0 (H (γ x)),le_max_left _ _⟩
  have contract : ContractingWith k L := by
    constructor
    · exact (show Max.max 0 (H (γ x)) < (1 : ℝ) from
        max_lt zero_lt_one (h.strict ch dh b ne sub _ (inside x)))
    apply LipschitzWith.of_dist_le_mul
    intro f g
    apply (ContinuousMap.dist_le (mul_nonneg k.val_nonneg dist_nonneg)).mpr
    intro t
    have q := h.estimate (cu f) (du f) (cu g) (du g) ch dh (M := dist f g)
      (by
        intro y n
        rw [e f n,e g n,b n]
        exact nt f g y n) (γ t)
    have a : H (γ t) ≤ H (γ x) := mx (mem_univ t)
    exact q.trans (mul_le_mul_of_nonneg_right (a.trans (le_max_right _ _)) dist_nonneg)
  let f := contract.fixedPoint L
  exact ⟨f,U f,cu f,du f,e f,fun t => congrArg (fun g : C(A,ℝ) => g t)
    (show L f = f from contract.fixedPoint_isFixedPt)⟩

abbrev Trace := C(↥(sphere (0 : ℂ) 2), ℝ)

def data (f : Trace) (z : ℂ) := if h : z ∈ sphere (0 : ℂ) 2 then f ⟨z,h⟩ else 0

lemma data_cont (f : Trace) : ContinuousOn (data f) (sphere 0 2) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert f.continuous using 1
  funext z
  simp [Set.domRestrict,data]

def liftTrace (f : Trace) := disk 0 2 (data f)

lemma lift_sol (f : Trace) : HarmonicContOnCl (liftTrace f) (ball 0 2) :=
  disk_solution (by norm_num) (data_cont f)

lemma lift_bound (f g : Trace) {z : ℂ} (hz : z ∈ closedBall 0 2) :
    liftTrace f z - liftTrace g z ≤ dist f g := by
  have p : (0 : ℝ) < 2 := by norm_num
  have d := lift_sol f
  have j := lift_sol g
  have u := d.continuousOn
  have v := j.continuousOn
  rw [closure_ball 0 p.ne'] at u v
  have a := d.harmonicOnNhd.sub j.harmonicOnNhd
  apply maximum (isCompact_closedBall 0 2) isOpen_ball ball_subset_closedBall (u.sub v)
    (local_of_harmonic isOpen_ball a) continuousOn_const
    (fun _ _ => harmonicAt_const (dist f g)) _ hz
  intro y h
  have m : y ∈ sphere (0 : ℂ) 2 := mem_sphere.mpr
    ((mem_closedBall.mp h.1).antisymm (not_lt.mp h.2))
  have t := ContinuousMap.dist_apply_le_dist (f := f) (g := g) ⟨y,m⟩
  rw [Real.dist_eq] at t
  simp only [Pi.sub_apply,liftTrace,disk_out h.2,data,dite_eq_left m]
  exact (abs_le.mp t).2

def transfer (B : Set Y) (φ : Y → ℂ) (f : Trace) (y : Y) : ℝ :=
  if y ∈ B then 0 else liftTrace f (φ y) + Real.log 2

theorem Border.pole_match (h : Border i) (p : Peaks i) (ne : B.Nonempty)
    {A : Set Y} (ba : (range i)ᶜ = B ∪ A) (cb : IsClosed B) (ca : IsClosed A)
    (dis : Disjoint B A) (φ : Y → ℂ) (cφ : ContinuousOn φ A) (s : MapsTo φ A (sphere 0 1))
    (γ : ℂ → Y) (cg : ContinuousOn γ (sphere 0 2)) (inside : MapsTo γ (sphere 0 2) (range i)) :
    ∃ (f : Trace) (U : Y → ℝ), Continuous U ∧ Harmonic (U ∘ i) ∧
      EqOn U (transfer B φ f) (range i)ᶜ ∧ ∀ t ∈ sphere (0 : ℂ) 2, U (γ t) = data f t := by
  have : Nonempty (↥(sphere (0 : ℂ) 2)) := ⟨⟨2,by simp⟩⟩
  have n (t) (ht : t ∈ A) : t ∉ B := fun a => dis.le_bot ⟨a,ht⟩
  have cw : ContinuousOn (weight B) (range i)ᶜ := by
    rw [ba]
    apply ContinuousOn.union_of_isClosed _ _ cb ca
    · exact (continuousOn_const (c := (0:ℝ))).congr (by intro t ht; simp [weight,ht])
    exact (continuousOn_const (c := (1:ℝ))).congr (by intro t ht; simp [weight,n t ht])
  have mp : MapsTo φ A (closedBall 0 2) :=
    s.mono_right (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have ct (f : Trace) : ContinuousOn (transfer B φ f) (range i)ᶜ := by
    rw [ba]
    have u := (lift_sol f).continuousOn
    rw [closure_ball 0 (by norm_num : (2 : ℝ) ≠ 0)] at u
    apply ContinuousOn.union_of_isClosed _ _ cb ca
    · exact (continuousOn_const (c := 0)).congr (by intro t ht; simp [transfer,ht])
    exact ((u.comp cφ mp).add (continuousOn_const (c := Real.log 2))).congr
      (by intro t ht; simp [transfer,n t ht])
  have nt (f g : Trace) (y) (hy : y ∉ range i) :
      dist (transfer B φ f y) (transfer B φ g y) ≤ weight B y * dist f g := by
    by_cases t : y ∈ B
    · simp [transfer,weight,t]
    have m := mp (Or.resolve_left (show y ∈ B ∪ A by rw [← ba]; exact hy) t)
    simp only [transfer,weight,ite_eq_right t,one_mul,Real.dist_eq,add_sub_add_right_eq_sub,abs_le]
    exact ⟨by linarith [lift_bound g f m,dist_comm g f],lift_bound f g m⟩
  obtain ⟨f,U,c,d,e,q⟩ := h.matching p ne (by rw [ba]; exact subset_union_left) cw
    (fun z : ↥(sphere (0 : ℂ) 2) => γ z) (continuousOn_iff_continuous_domRestrict.mp cg)
    (fun z => inside z.property) _ ct nt
  exact ⟨f,U,c,d,e,fun t ht => by simpa only [data,dite_eq_left ht] using q ⟨t,ht⟩⟩
