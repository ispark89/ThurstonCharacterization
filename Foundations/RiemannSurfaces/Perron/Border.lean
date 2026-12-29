/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Surface
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
@[expose] public section


open Filter Topology Set Metric Complex InnerProductSpace Real
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
variable {e j : OpenPartialHomeomorph X ℂ} {c z : ℂ} {R : ℝ}

variable {u : ℂ → ℝ} {M : ℝ}

lemma harmonic_max_disk (rp : 0 < R) (h : HarmonicContOnCl u (ball c R))
    (bd : ∀ y ∈ ball c R, u y ≤ M) (hc : u c = M) :
    ∀ y ∈ closedBall c R, u y = M := by
  let V := {y | y ∈ ball c R ∧ u y = M}
  have ov : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy,e⟩
    obtain ⟨r,p,s⟩ := Metric.isOpen_iff.mp isOpen_ball y hy
    filter_upwards [ball_mem_nhds y (half_pos p)] with w hw
    have j := s (ball_subset_ball (by linarith : r/2 ≤ r) hw)
    refine ⟨j,le_antisymm (bd w j) ?_⟩
    by_contra! bad
    have q := harnack (v := fun _ => M) (h.harmonicOnNhd.mono s)
      (fun _ _ => harmonicAt_const _) p (show 0 < (M-u w)/4 by linarith)
      (fun t ht => bd t (s ht)) (by linarith) hw
    linarith
  have eq : EqOn u (fun _ => M) (ball c R) := by
    intro y hy
    by_contra n
    have op := h.harmonicOnNhd.continuousOn.isOpen_inter_preimage isOpen_ball
      (isOpen_ne_fun (continuous_id : Continuous (fun t : ℝ => t)) (continuous_const (y := M)))
    obtain ⟨w,_,⟨_,a⟩,_,b⟩ := (convex_ball c R).isPreconnected V _ ov op
      (fun t ht => by
        by_cases e : u t = M
        · exact Or.inl ⟨ht,e⟩
        exact Or.inr ⟨ht,e⟩)
      ⟨c,mem_ball_self rp,mem_ball_self rp,hc⟩ ⟨y,hy,hy,n⟩
    exact b a
  rw [← closure_ball c rp.ne']
  intro y hy
  have := mem_closure_iff_nhdsWithin_neBot.mp hy
  exact tendsto_nhds_unique ((h.continuousOn y hy).mono subset_closure)
    (tendsto_const_nhds.congr' (eventuallyEq_of_mem self_mem_nhdsWithin eq.symm))

lemma max_plateau {D : Set ℂ} (o : IsOpen D) (cu : ContinuousOn u D)
    (m : Submean u D) (b : ∀ t ∈ D, u t ≤ M) (a : c ∈ D) (eq : u c = M) :
    ∀ᶠ t in 𝓝 c, u t = M := by
  obtain ⟨r,p,s⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds a)
  filter_upwards [ball_mem_nhds c p] with w hw
  by_cases n : w = c
  · exact n ▸ eq
  let d := dist w c
  have dp : 0 < d := dist_pos.mpr n
  have i := (closedBall_subset_closedBall (mem_ball.mp hw).le).trans s
  have sol := disk_solution dp (cu.mono (sphere_subset_closedBall.trans i))
  have up (t) (ht : t ∈ ball c d) : disk c d u t ≤ M := by
    have q : HarmonicOnNhd (fun _ : ℂ => M) (closedBall c d) := fun _ _ => harmonicAt_const _
    have v := disk_order dp (cu.mono (sphere_subset_closedBall.trans i)) continuousOn_const
      (fun y hy => b y (i (sphere_subset_closedBall hy))) (ball_subset_closedBall ht)
    rw [disk_fix q] at v
    exact v
  have lo := comparison dp (cu.mono i)
    (fun t r p h => m t r p (h.trans (ball_subset_closedBall.trans i))) sol
    (fun _ h => (disk_out (fun l => (mem_ball.mp l).ne (mem_sphere.mp h))).symm.le)
    (mem_ball_self dp)
  have val := harmonic_max_disk dp sol up ((up c (mem_ball_self dp)).antisymm (eq ▸ lo))
    w (mem_closedBall.mpr le_rfl)
  rwa [disk_out (fun h => (mem_ball.mp h).false)] at val

variable {Y : Type*} [TopologicalSpace Y] {i : X → Y} {v w : X → ℝ}

omit [IsManifold 𝓘(ℂ) ω X] in
theorem Subharmonic.plateau [PreconnectedSpace X] (hv : Subharmonic v)
    (b : ∀ y, v y ≤ M) {x : X} (a : v x = M) : ∀ y, v y = M := by
  have op : IsOpen {y | v y = M} := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    let j := chartAt ℂ y
    have hj : y ∈ j.source := mem_chart_source ℂ y
    have t := max_plateau j.open_target (hv.cont.comp_continuousOn j.continuousOn_symm)
      (hv.mean j (chart_mem_atlas ℂ y)) (fun z _ => b _) (j.map_source hj)
      (by rw [Function.comp_apply,j.left_inv hj]; exact hy)
    filter_upwards [(j.continuousAt hj).eventually t,j.open_source.mem_nhds hj] with z hz h
    simpa only [mem_ofPred_eq,Function.comp_apply,j.left_inv h] using hz
  have cl : IsClopen {y | v y = M} := ⟨isClosed_eq hv.cont continuous_const,op⟩
  intro y
  exact (show y ∈ {y | v y = M} by rw [cl.eq_univ ⟨x,a⟩]; trivial)

omit [IsManifold 𝓘(ℂ) ω X] in
lemma Subharmonic.add (hv : Subharmonic v) (hw : Subharmonic w) : Subharmonic (v + w) := by
  refine ⟨hv.cont.add hw.cont,?_⟩
  intro j hj t r p s
  have a := hv.mean j hj t r p s
  have b := hw.mean j hj t r p s
  have I (u : X → ℝ) (h : Continuous u) :=
    ((h.comp_continuousOn j.continuousOn_symm).mono (sphere_subset_closedBall.trans s)).circleIntegrable p.le
  exact (add_le_add a b).trans_eq (circleAverage_add (I v hv.cont) (I w hw.cont)).symm

omit [IsManifold 𝓘(ℂ) ω X] in
lemma Subharmonic.scale (hv : Subharmonic v) {a : ℝ} (ha : 0 ≤ a) :
    Subharmonic (fun y => a * v y) := by
  refine ⟨continuous_const.mul hv.cont,?_⟩
  intro j hj t r p s
  change a * v (j.symm t) ≤ circleAverage (a • (v ∘ j.symm)) t r
  rw [circleAverage_smul]
  exact mul_le_mul_of_nonneg_left (hv.mean j hj t r p s) ha

omit [IsManifold 𝓘(ℂ) ω X] in
lemma const_sub (a : ℝ) : Subharmonic (fun _ : X => a) :=
  Harmonic.subharmonic (fun _ _ _ _ => harmonicAt_const _)

structure Border (i : X → Y) : Prop where
  emb : IsOpenEmbedding i
  dense : DenseRange i
  edge : (range i)ᶜ.Nonempty

variable [T2Space X] [T2Space Y] [CompactSpace Y] [ConnectedSpace X]
variable {F G : Y → ℝ}

omit [IsManifold 𝓘(ℂ) ω X] [T2Space X] [T2Space Y] in
lemma Border.max (h : Border i) (c : Continuous F) (a : Subharmonic (F ∘ i))
    (bd : ∀ y ∉ range i, F y ≤ M) (y : Y) : F y ≤ M := by
  obtain ⟨e,ne⟩ := h.edge
  obtain ⟨t,_,b⟩ := isCompact_univ.exists_isMaxOn ⟨e,mem_univ _⟩ c.continuousOn
  apply (show F y ≤ F t from b (mem_univ y)).trans
  by_cases n : t ∈ range i
  · obtain ⟨x,rfl⟩ := n
    have q := a.plateau (M := F (i x)) (fun z => b (mem_univ (i z))) (x := x) rfl
    have E : EqOn F (fun _ => F (i x)) (range i) := by
      rintro _ ⟨z,rfl⟩
      exact q z
    exact (show F e = F (i x) from E.closure c continuous_const (h.dense e)).ge.trans (bd e ne)
  exact bd t n

def lowerClass (i : X → Y) (F : Y → ℝ) (M : ℝ) : Set (X → ℝ) :=
  {v | Subharmonic v ∧ (∀ x, -M ≤ v x) ∧ ∃ V : Y → ℝ, Continuous V ∧
    V ∘ i = v ∧ ∀ y ∉ range i, V y ≤ F y}

omit [IsManifold 𝓘(ℂ) ω X] [T2Space X] [T2Space Y] in
lemma Border.upper (h : Border i) (hv : v ∈ lowerClass i F M)
    (cg : Continuous G) (sg : Subharmonic (fun x => -G (i x)))
    (b : ∀ y ∉ range i, F y ≤ G y) (x : X) : v x ≤ G (i x) := by
  obtain ⟨a,_,V,c,rfl,d⟩ := hv
  have q := h.max (F := V - G) (M := 0) (c.sub cg) (a.add sg)
    (fun y n => sub_nonpos.mpr ((d y n).trans (b y n))) (i x)
  exact sub_nonpos.mp q

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace Y] [ConnectedSpace X] in
lemma Border.extend (h : Border i) (cg : Continuous v) (cf : Continuous F)
    {A : Set X} (k : IsCompact A) (eq : EqOn v (F ∘ i) Aᶜ) :
    Continuous (Function.extend i v F) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases n : y ∈ range i
  · obtain ⟨x,rfl⟩ := n
    rw [← h.emb.continuousAt_iff]
    simpa only [Function.comp_def,h.emb.injective.extend_apply] using
      (show ContinuousAt (fun z => v z) x from cg.continuousAt)
  apply cf.continuousAt.congr
  filter_upwards [(k.image h.emb.continuous).isClosed.isOpen_compl.mem_nhds
    (show y ∈ (i '' A)ᶜ from fun m => n (image_subset_range _ _ m))] with z hz
  by_cases t : z ∈ range i
  · obtain ⟨x,rfl⟩ := t
    rw [h.emb.injective.extend_apply]
    exact (eq (show x ∈ Aᶜ from fun a => hz ⟨x,a,rfl⟩)).symm
  exact (Function.extend_apply' v F z t).symm

theorem Border.family (h : Border i) (b : ∀ y ∉ range i, |F y| ≤ M) :
    Family (lowerClass i F M) := by
  constructor
  · exact ⟨fun _ => -M,const_sub _,fun _ => le_rfl,fun _ => -M,continuous_const,rfl,
      fun y n => (abs_le.mp (b y n)).1⟩
  · refine ⟨M,fun f hf x => abs_le.mpr ⟨hf.2.1 x,?_⟩⟩
    exact h.upper (G := fun _ => M) hf continuous_const (const_sub _)
      (fun y n => (abs_le.mp (b y n)).2) x
  · exact fun _ a => a.1
  · rintro _ ⟨a,p,V,c,rfl,d⟩ _ ⟨a',_,W,c',rfl,d'⟩
    exact ⟨a.max a',fun x => (p x).trans (le_max_left _ _),fun t => Max.max (V t) (W t),
      c.max c',rfl,fun y n => max_le (d y n) (d' y n)⟩
  · rintro j hj t r p s _ ⟨a,l,V,c,rfl,d⟩
    obtain ⟨g,hg,dg,eq,le⟩ := a.replace hj p s
    refine ⟨g,⟨hg,fun x => (l x).trans (le x), Function.extend i g V,?_,?_,?_⟩,dg,eq⟩
    · exact h.extend hg.cont c ((isCompact_closedBall t r).image_of_continuousOn
        (j.continuousOn_symm.mono s)) (eq.mono (compl_subset_compl.mpr (image_mono ball_subset_closedBall)))
    · funext x
      exact h.emb.injective.extend_apply g V x
    intro y n
    rw [Function.extend_apply' g V y n]
    exact d y n

/-- A global negative subharmonic barrier at each ideal boundary point. -/
def Peaks (i : X → Y) : Prop :=
  ∀ y ∉ range i, ∃ P : Y → ℝ, Continuous P ∧ Subharmonic (P ∘ i) ∧
    P y = 0 ∧ ∀ t ∉ range i, t ≠ y → P t < 0

omit [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X] [ConnectedSpace X] in
lemma peak_bound {B : Set Y} {y : Y} {P : Y → ℝ} {ε : ℝ} (k : IsCompact B)
    (_hy : y ∈ B) (cf : ContinuousOn F B) (cp : Continuous P)
    (z : P y = 0) (neg : ∀ t ∈ B, t ≠ y → P t < 0) (ep : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ B, |F t - F y| ≤ ε - A * P t := by
  let C := {t ∈ B | ε ≤ |F t - F y|}
  have kc : IsCompact C := by
    let : CompactSpace B := isCompact_iff_compactSpace.mp k
    have a : Continuous (fun t : B => |F t - F y|) := ((continuousOn_iff_continuous_domRestrict.mp cf).sub continuous_const).abs
    have q := ((isClosed_le (continuous_const (y := ε)) a).isCompact.image continuous_subtypeVal)
    convert q using 1
    ext t
    simp [C,and_comm]
  by_cases n : C.Nonempty
  · obtain ⟨w,hw,m⟩ := kc.exists_isMaxOn n cp.continuousOn
    have pw := neg w hw.1 (by
      rintro rfl
      have a := hw.2
      simp [ep.not_ge] at a)
    obtain ⟨L,b⟩ := k.exists_bound_of_continuousOn (cf.sub (continuousOn_const (c := F y)))
    let A := |L| / (-P w)
    have ap : 0 ≤ A := div_nonneg (abs_nonneg _) (by linarith)
    refine ⟨A,ap,fun t ht => ?_⟩
    by_cases h : ε ≤ |F t - F y|
    · have a : A * (-P w) = |L| := div_mul_cancel₀ _ (by linarith)
      have q : |F t - F y| ≤ L := b t ht
      linarith [le_abs_self L,mul_le_mul_of_nonneg_left (show P t ≤ P w from m ⟨ht,h⟩) ap]
    have q : P t ≤ 0 := by
      by_cases e : t = y
      · rw [e,z]
      exact (neg t ht e).le
    linarith [mul_nonpos_of_nonneg_of_nonpos ap q]
  refine ⟨0,le_rfl,fun t ht => ?_⟩
  simpa using (not_le.mp (fun h => n ⟨t,ht,h⟩) : |F t - F y| < ε).le

/-- Dirichlet problem on a compactification of a connected Riemann surface. -/
theorem Border.dirichlet (h : Border i) (peaks : Peaks i)
    (cf : ContinuousOn F (range i)ᶜ) :
    ∃ U : Y → ℝ, Continuous U ∧ Harmonic (U ∘ i) ∧ EqOn U F (range i)ᶜ := by
  have k := h.emb.isOpen_range.isClosed_compl.isCompact
  obtain ⟨L,b⟩ := k.exists_bound_of_continuousOn cf
  have B (y) (n : y ∉ range i) : |F y| ≤ L := b y n
  have fam := h.family B
  let u := envelope (lowerClass i F L)
  let U := Function.extend i u F
  have E : U ∘ i = u := funext (h.emb.injective.extend_apply u F)
  have edge : EqOn U F (range i)ᶜ := fun y n => Function.extend_apply' u F y n
  refine ⟨U,?_,by rw [E]; exact fam.harmonic_envelope,edge⟩
  rw [continuous_iff_continuousAt]
  intro y
  by_cases n : y ∈ range i
  · obtain ⟨x,rfl⟩ := n
    rw [← h.emb.continuousAt_iff,E]
    exact fam.continuous_envelope.continuousAt
  obtain ⟨P,cp,sp,z,d⟩ := peaks y n
  apply Metric.continuousAt_iff'.mpr
  intro ε ep
  obtain ⟨A,ap,q⟩ := peak_bound k n cf cp z d (half_pos ep)
  let V (t : Y) := F y - ε/2 + A * P t
  let W (t : Y) := F y + ε/2 - A * P t
  have cv : Continuous V := by unfold V; fun_prop
  have cw : Continuous W := by unfold W; fun_prop
  have lo (t) (nt : t ∉ range i) : V t ≤ F t := by
    unfold V
    linarith [(abs_le.mp (q t nt)).1]
  have hi (t) (nt : t ∉ range i) : F t ≤ W t := by
    unfold W
    linarith [(abs_le.mp (q t nt)).2]
  have sw : Subharmonic (fun x => -W (i x)) := by
    have a := (const_sub (X := X) (-(F y + ε/2))).add (sp.scale ap)
    convert a using 1
    funext x
    simp [W,sub_eq_add_neg,add_comm]
  have m : (fun x => Max.max (-L) (V (i x))) ∈ lowerClass i F L :=
    ⟨(const_sub (-L)).max ((const_sub (F y - ε/2)).add (sp.scale ap)),
      fun x => le_max_left _ _,fun t => Max.max (-L) (V t),continuous_const.max cv,rfl,
      fun t nt => max_le (abs_le.mp (B t nt)).1 (lo t nt)⟩
  have sandwich (t) : V t ≤ U t ∧ U t ≤ W t := by
    by_cases ht : t ∈ range i
    · obtain ⟨x,rfl⟩ := ht
      change V (i x) ≤ (U ∘ i) x ∧ (U ∘ i) x ≤ W (i x)
      rw [E]
      exact ⟨(le_max_right _ _).trans (fam.le m x),
        csSup_le (fam.nonempty.image (fun g => g x)) (by
          rintro _ ⟨g,hg,rfl⟩
          exact h.upper hg cw sw hi x)⟩
    rw [edge ht]
    exact ⟨lo t ht,hi t ht⟩
  have l : F y - ε < V y := by simp [V,z]; linarith
  have r : W y < F y + ε := by simp [W,z]; linarith
  filter_upwards [cv.continuousAt.eventually (lt_mem_nhds l),
    cw.continuousAt.eventually (gt_mem_nhds r)] with t a b
  rw [Real.dist_eq,edge n,abs_lt]
  constructor <;> linarith [sandwich t]

omit [IsManifold 𝓘(ℂ) ω X] [T2Space X] [T2Space Y] in
theorem Border.unique (h : Border i) (c : Continuous F) (d : Continuous G)
    (a : Harmonic (F ∘ i)) (b : Harmonic (G ∘ i)) (e : EqOn F G (range i)ᶜ) : F = G := by
  have A : Harmonic ((F - G) ∘ i) := fun j hj => (a j hj).sub (b j hj)
  have B : Harmonic ((G - F) ∘ i) := fun j hj => (b j hj).sub (a j hj)
  funext y
  exact le_antisymm
    (sub_nonpos.mp (h.max (c.sub d) A.subharmonic (M := 0)
      (fun t n => sub_nonpos.mpr (e n).le) y))
    (sub_nonpos.mp (h.max (d.sub c) B.subharmonic (M := 0)
      (fun t n => sub_nonpos.mpr (e n).ge) y))
