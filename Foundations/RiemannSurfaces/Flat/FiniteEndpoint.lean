/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.SingularTrajectories

@[expose] public section
/-! # Finite time limits of natural vertical developments

A finite-time trajectory that stays in a compact subset of the
compactified surface has a unique limit even at a zero or simple pole.
The squared cone development provides a bounded derivative on compact
coordinate neighborhoods. Short remaining time prevents escape from
arbitrarily small neighborhoods of any cluster point.
-/
open Complex Surface Surface.FiniteType Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X}

namespace ConeCoordinate
variable {q : QuadraticDifferential P} {p : X}

/-- The square of the local (possibly branched) natural coordinate. -/
def squaredCoord (C : ConeCoordinate q p) (y : X) : ℂ :=
  (C.ζ (C.e.val y))^C.n

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem squaredCoord_continuousOn (C : ConeCoordinate q p) :
    ContinuousOn C.squaredCoord C.surfaceDomain :=
  (C.an.continuousOn.comp (C.e.val.continuousOn.mono inter_subset_left)
    (fun _ h => h.2)).pow _

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem squaredCoord_zero (C : ConeCoordinate q p) : C.squaredCoord p = 0 := by
  simp [squaredCoord,C.zero,zero_pow C.pos.ne']

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem squaredCoord_ne_zero (C : ConeCoordinate q p) {y : X}
    (hy : y ∈ C.surfaceDomain) (ne : y ≠ p) : C.squaredCoord y ≠ 0 := by
  apply pow_ne_zero
  intro eq
  exact ne (C.surfaceCoord_inj hy C.surfaceDomain_mem (eq.trans C.zero.symm))

omit [T2Space X] in
theorem squaredCoord_analyticAt (C : ConeCoordinate q p)
    {D : Set ℂ} {f : ℂ → X} (op : IsOpen D) (nd : NaturalDevelopment q D f)
    {z : ℂ} (hz : z ∈ D) (src : f z ∈ C.surfaceDomain) :
    AnalyticAt ℂ (C.squaredCoord ∘ f) z := by
  have ca := analyticAt_chart_comp op nd.hol hz C.e src.1
  have cp : AnalyticAt ℂ (C.ζ ∘ (C.e.val ∘ f)) z :=
    (C.an _ src.2).comp (f := C.e.val ∘ f) (g := C.ζ) ca
  exact cp.fun_pow C.n

omit [T2Space X] in
/-- The local squared coordinate has derivative square equal to four
times its value. At a regular preimage of the apex the identity extends
by analyticity and local injectivity. -/
theorem squaredCoord_deriv_sq (C : ConeCoordinate q p)
    {D : Set ℂ} {f : ℂ → X} (op : IsOpen D) (nd : NaturalDevelopment q D f)
    {z : ℂ} (hz : z ∈ D) (src : f z ∈ C.surfaceDomain) :
    (deriv (C.squaredCoord ∘ f) z)^2 = 4*C.squaredCoord (f z) := by
  have eqAway (u : ℂ) (hu : u ∈ D) (hs : f u ∈ C.surfaceDomain) (ne : f u ≠ p) :
      (deriv (C.squaredCoord ∘ f) u)^2 = 4*C.squaredCoord (f u) := by
    let w := C.ζ ∘ (C.e.val ∘ f)
    have ca := analyticAt_chart_comp op nd.hol hu C.e hs.1
    have aw : AnalyticAt ℂ w u :=
      (C.an _ hs.2).comp (f := C.e.val ∘ f) (g := C.ζ) ca
    have ch : deriv w u = deriv C.ζ (C.e.val (f u)) * deriv (C.e.val ∘ f) u :=
      ((C.an _ hs.2).differentiableAt.hasDerivAt.comp u ca.differentiableAt.hasDerivAt).deriv
    have ne' : C.e.val (f u) ≠ C.e.val p := fun h => ne (C.e.val.injOn hs.1 C.source h)
    have norm := C.normal _ hs.2 ne'
    have unit := nd.unit u hu C.e hs.1
    have id : (C.n:ℂ)^2 * (w u)^(C.n-1) * (deriv w u)^2 = 4*w u := by
      change (C.n:ℂ)^2*(C.ζ (C.e.val (f u)))^(C.n-1)*(deriv w u)^2 = 4*C.ζ (C.e.val (f u))
      rw [ch,mul_pow,← mul_assoc,← norm,mul_assoc,unit,mul_one]
    have der : deriv (C.squaredCoord ∘ f) u = C.n * (w u)^(C.n-1) * deriv w u :=
      (aw.differentiableAt.hasDerivAt.fun_pow C.n).deriv
    rw [der]
    change ((C.n:ℂ)*w u^(C.n-1)*deriv w u)^2 = 4*w u^C.n
    calc
      _ = ((C.n:ℂ)^2 * w u^(C.n-1) * (deriv w u)^2) * w u^(C.n-1) := by
        rw [mul_pow,mul_pow]; ring
      _ = _ := by
        have hn := C.pos
        rw [id,show C.n = C.n-1+1 by omega,pow_succ]
        simp only [show C.n - 1 + 1 - 1 = C.n-1 by omega]; ring
  by_cases yes : f z = p
  · obtain ⟨U,uo,uz,ud,inj⟩ := nd.locally_injective q op hz
    have cont := (nd.hol.mdifferentiableAt (op.mem_nhds hz)).continuousAt
    have event : ∀ᶠ u in 𝓝[≠] z, (deriv (C.squaredCoord ∘ f) u)^2 = 4*C.squaredCoord (f u) := by
      filter_upwards [(show ∀ᶠ u in 𝓝 z, u ∈ U from uo.mem_nhds uz).filter_mono nhdsWithin_le_nhds,
        (show ∀ᶠ u in 𝓝 z, f u ∈ C.surfaceDomain from cont (C.surfaceDomain_open.mem_nhds src)).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with u hu hs hne
      exact eqAway u (ud hu) hs (fun hh => hne (inj hu uz (hh.trans yes.symm)))
    have an := C.squaredCoord_analyticAt op nd hz src
    exact tendsto_nhds_unique_of_eventuallyEq
      ((an.deriv.continuousAt.pow 2).continuousWithinAt)
      ((continuous_const.continuousAt.mul an.continuousAt).continuousWithinAt)
      event
  · exact eqAway z hz src yes

omit [T2Space X] in
/-- Along a real vertical segment the squared coordinate obeys
(h')² = -4h, including at a regular preimage of the apex. -/
theorem vertical_derivative (C : ConeCoordinate q p)
    {D : Set ℂ} {f : ℂ → X} (op : IsOpen D) (nd : NaturalDevelopment q D f)
    {x t : ℝ} (ht : (x:ℂ)+(t:ℂ)*I ∈ D)
    (src : f ((x:ℂ)+(t:ℂ)*I) ∈ C.surfaceDomain) :
    let h := fun u : ℝ => C.squaredCoord (f ((x:ℂ)+(u:ℂ)*I))
    DifferentiableAt ℝ h t ∧ (deriv h t)^2 = -4*h t := by
  let z : ℂ := (x:ℂ)+(t:ℂ)*I
  let h := fun u : ℝ => C.squaredCoord (f ((x:ℂ)+(u:ℂ)*I))
  have an := C.squaredCoord_analyticAt op nd ht src
  have d : HasDerivAt h (deriv (C.squaredCoord ∘ f) z * I) t := by
    have dd := an.differentiableAt.hasDerivAt.comp (t:ℂ)
      (((hasDerivAt_id' (t:ℂ)).mul_const I).const_add (x:ℂ))
    simpa [h,z,Function.comp_def] using dd.comp_ofReal
  refine ⟨d.differentiableAt,?_⟩
  rw [d.deriv,mul_pow,C.squaredCoord_deriv_sq op nd ht src,I_sq]
  change 4*h t * (-1) = -4*h t
  ring

end ConeCoordinate

omit [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
/-- The first exit from an open set during a continuous path segment
exists. The path up to that time stays in the closure of the open set,
and its first exit lies on the boundary. -/
theorem first_exit_interval {γ : ℝ → X} {a b : ℝ} {U : Set X}
    (ab : a ≤ b) (ct : ContinuousOn γ (Icc a b)) (op : IsOpen U)
    (ha : γ a ∈ U) (hb : γ b ∉ U) :
    ∃ t ∈ Ioc a b, (∀ s ∈ Ico a t, γ s ∈ U) ∧
      γ t ∈ closure U ∧ γ t ∉ U := by
  let E := Icc a b ∩ γ ⁻¹' Uᶜ
  have ec : IsClosed E := ct.preimage_isClosed_of_isClosed isClosed_Icc op.isClosed_compl
  have ek : IsCompact E := isCompact_Icc.of_isClosed_subset ec inter_subset_left
  obtain ⟨t,ht,hmin⟩ := ek.exists_isLeast ⟨b,⟨ab,le_rfl⟩,hb⟩
  have hat : a < t := lt_of_le_of_ne ht.1.1 (fun e => ht.2 (e ▸ ha))
  have pre : ∀ s ∈ Ico a t, γ s ∈ U := by
    intro s hs
    by_contra ne
    have e : s ∈ E := ⟨⟨hs.1,hs.2.le.trans ht.1.2⟩,ne⟩
    exact (not_lt_of_ge (hmin e)) hs.2
  have tcl : t ∈ closure (Ico a t) := by rw [closure_Ico hat.ne]; exact ⟨hat.le,le_rfl⟩
  have maps : MapsTo γ (Ico a t) U := pre
  have clmap := maps.closure_of_continuousOn
    (by rw [closure_Ico hat.ne]; exact ct.mono (Icc_subset_Icc_right ht.1.2))
  exact ⟨t,⟨hat,ht.1.2⟩,pre,clmap tcl,ht.2⟩

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- A cone chart supplies arbitrarily small open neighborhoods with
compact closure in the cone chart and squared coordinate bounded away
from zero on their boundary. -/
theorem ConeCoordinate.compact_neighborhood {q : QuadraticDifferential P} {p : X}
    (C : ConeCoordinate q p) {N : Set X} (no : IsOpen N) (pn : p ∈ N) :
    ∃ U L : Set X, IsOpen U ∧ p ∈ U ∧ IsCompact L ∧ U ⊆ L ∧
      L ⊆ C.surfaceDomain ∧ L ⊆ N ∧
      ∃ η > 0, ∀ y ∈ L \ U, η ≤ ‖C.squaredCoord y‖ := by
  let a := C.e.val p
  have ct := C.e.val.continuousAt_symm (C.e.val.map_source C.source)
  have ev : ∀ᶠ w in 𝓝 a, w ∈ C.V ∧ C.e.val.symm w ∈ N :=
    (show ∀ᶠ w in 𝓝 a, w ∈ C.V from C.op.mem_nhds C.center).and
      (ct (no.mem_nhds (by rwa [C.e.val.left_inv C.source])))
  obtain ⟨r,hr,ball⟩ := Metric.eventually_nhds_iff.mp ev
  let B := Metric.closedBall a (r/2)
  let L := C.e.val.symm '' B
  let U := C.e.val.source ∩ C.e.val ⁻¹' Metric.ball a (r/2)
  have info (w : ℂ) (hw : w ∈ B) : w ∈ C.V ∧ C.e.val.symm w ∈ N :=
    ball ((Metric.mem_closedBall.mp hw).trans_lt (by linarith))
  have tar : B ⊆ C.e.val.target := fun w hw => C.target (info w hw).1
  have lo : IsCompact L := (isCompact_closedBall a (r/2)).image_of_continuousOn
    (C.e.val.symm.continuousOn.mono tar)
  have uo : IsOpen U :=
    C.e.val.continuousOn.isOpen_inter_preimage C.e.val.open_source Metric.isOpen_ball
  have pu : p ∈ U := ⟨C.source,Metric.mem_ball_self (by positivity)⟩
  have ul : U ⊆ L := by
    intro y hy
    exact ⟨C.e.val y,Metric.ball_subset_closedBall hy.2,C.e.val.left_inv hy.1⟩
  have ls : L ⊆ C.surfaceDomain := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨C.e.val.map_target (tar hw),by change C.e.val (C.e.val.symm w) ∈ C.V; rw [C.e.val.right_inv (tar hw)]; exact (info w hw).1⟩
  have ln : L ⊆ N := by rintro _ ⟨w,hw,rfl⟩; exact (info w hw).2
  obtain ⟨η,hη,hlo⟩ := (lo.diff uo).exists_forall_le'
    ((C.squaredCoord_continuousOn.mono ((fun _ h => ls h.1) : L \ U ⊆ C.surfaceDomain)).norm)
    (a := (0:ℝ)) (fun y hy =>
      norm_pos_iff.mpr (C.squaredCoord_ne_zero (ls hy.1) (fun e => hy.2 (e.symm ▸ pu))))
  exact ⟨U,L,uo,pu,lo,ul,ls,ln,η,hη,hlo⟩

/-- A natural vertical trajectory of finite parameter length which stays
in a compact subset of the compactified target has a unique endpoint.
The proof is local near a cluster point: a short tail cannot exit any
sufficiently small compact cone-coordinate neighborhood, because the
squared coordinate has bounded derivative there and a positive boundary
separation. No global singular-flat metric completeness axiom is used. -/
theorem finite_vertical_limit_of_cones {q : QuadraticDifferential P}
    (cones : ∀ p : X, Nonempty (ConeCoordinate q p))
    {D : Set ℂ} {f : ℂ → X} (op : IsOpen D) (nd : NaturalDevelopment q D f)
    {K : Set X} (kc : IsCompact K) {x T : ℝ} (hT : 0 < T)
    (seg : ∀ t ∈ Ioo 0 T, (x:ℂ)+(t:ℂ)*I ∈ D ∧ f ((x:ℂ)+(t:ℂ)*I) ∈ K) :
    ∃ p ∈ K, Tendsto (fun t : ℝ => f ((x:ℂ)+(t:ℂ)*I)) (𝓝[<] T) (𝓝 p) := by
  let γ := fun t : ℝ => f ((x:ℂ)+(t:ℂ)*I)
  have maps : ∀ᶠ t in 𝓝[<] T, γ t ∈ K :=
    (show ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T from Ioo_mem_nhdsLT hT).mono
      (fun t ht => (seg t ht).2)
  obtain ⟨p,hp,cl⟩ := kc.exists_mapClusterPt (u := γ) (f := 𝓝[<] T) (le_principal_iff.mpr maps)
  let C := Classical.choice (cones p)
  refine ⟨p,hp,?_⟩
  change Tendsto γ (𝓝[<] T) (𝓝 p)
  apply tendsto_nhds.mpr
  intro N no pn
  obtain ⟨U,L,uo,pu,lc,ul,ls,ln,η,hη,sep⟩ := C.compact_neighborhood no pn
  have lct := (C.squaredCoord_continuousOn.mono ls).norm
  obtain ⟨M,hM⟩ := lc.bddAbove_image lct
  let B := 2*(max M 0+1)
  have bp : 0 < B := by dsimp [B]; linarith [le_max_right M (0:ℝ)]
  have ct (t : ℝ) (ht : t ∈ Ioo 0 T) : ContinuousAt γ t := by
    have line : ContinuousAt (fun u : ℝ => (x:ℂ)+(u:ℂ)*I) t :=
      (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousAt
    exact (nd.hol.mdifferentiableAt (op.mem_nhds (seg t ht).1)).continuousAt.comp
      (f := fun u : ℝ => (x:ℂ)+(u:ℂ)*I) (g := f) line
  let h := C.squaredCoord ∘ γ
  have db (t : ℝ) (ht : t ∈ Ioo 0 T) (hl : γ t ∈ L) :
      DifferentiableAt ℝ h t ∧ ‖deriv h t‖ ≤ B := by
    obtain ⟨dd,eq⟩ := C.vertical_derivative op nd (seg t ht).1 (ls hl)
    have e := congrArg norm eq
    change ‖(deriv h t)^2‖ = ‖(-4:ℂ)*h t‖ at e
    rw [norm_pow,norm_mul,norm_neg,Complex.norm_ofNat] at e
    have mh : ‖h t‖ ≤ M := hM ⟨γ t,hl,rfl⟩
    have m0 : 0 ≤ max M 0 := le_max_right _ _
    have m1 : ‖h t‖ ≤ max M 0 := mh.trans (le_max_left _ _)
    refine ⟨dd,?_⟩
    by_contra! ne
    dsimp [B] at ne
    nlinarith [sq_nonneg (max M 0),mul_pos (show 0 < ‖deriv h t‖ - 2*(max M 0+1) by linarith)
      (show 0 < ‖deriv h t‖ + 2*(max M 0+1) by linarith [norm_nonneg (deriv h t)])]
  have ctC : ContinuousAt C.squaredCoord p :=
    C.squaredCoord_continuousOn.continuousAt (C.surfaceDomain_open.mem_nhds C.surfaceDomain_mem)
  have ev : ∀ᶠ y in 𝓝 p, y ∈ U ∧ ‖C.squaredCoord y‖ < η/2 := by
    refine (show ∀ᶠ y in 𝓝 p, y ∈ U from uo.mem_nhds pu).and ?_
    have near := ctC.norm (Iio_mem_nhds (show ‖C.squaredCoord p‖ < η/2 by
      rw [C.squaredCoord_zero,norm_zero]; positivity))
    exact near
  let d := min (T/2) (η/(2*B))
  have dp : 0 < d := lt_min (by positivity) (by positivity)
  have dt : d ≤ T/2 := min_le_left _ _
  have de : d ≤ η/(2*B) := min_le_right _ _
  have near : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo (T-d) T := Ioo_mem_nhdsLT (by linarith)
  obtain ⟨a,⟨hau,hsmall⟩,ha⟩ := ((cl.frequently ev).and_eventually near).exists
  have a0 : 0 < a := by linarith [ha.1]
  have aT := ha.2
  filter_upwards [Ioo_mem_nhdsLT aT] with b hb
  have b0 : 0 < b := a0.trans hb.1
  suffices γ b ∈ U from ln (ul this)
  by_contra exit
  have ct' : ContinuousOn γ (Icc a b) := fun t ht =>
    (ct t ⟨a0.trans_le ht.1,ht.2.trans_lt hb.2⟩).continuousWithinAt
  obtain ⟨t,ht,pre,edge,out⟩ := first_exit_interval hb.1.le ct' uo hau exit
  have tl : γ t ∈ L := closure_minimal ul lc.isClosed edge
  have map : MapsTo γ (Icc a t) L := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with lt|eq
    · exact ul (pre s ⟨hs.1,lt⟩)
    · exact eq.symm ▸ tl
  have bd : ‖h t - h a‖ ≤ B * ‖t-a‖ := by
    have reg (s : ℝ) (hs : s ∈ Icc a t) :=
      db s ⟨a0.trans_le hs.1,hs.2.trans_lt (ht.2.trans_lt hb.2)⟩ (map hs)
    exact Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc a t) (f := h)
      (fun s hs => (reg s hs).1) (fun s hs => (reg s hs).2) (convex_Icc a t)
      ⟨le_rfl,ht.1.le⟩ ⟨ht.1.le,le_rfl⟩
  have small : B*(t-a) < η/2 := by
    calc B*(t-a) < B*d := mul_lt_mul_of_pos_left (by linarith [ha.1,ht.2,hb.2]) bp
      _ ≤ B*(η/(2*B)) := mul_le_mul_of_nonneg_left de bp.le
      _ = η/2 := by field_simp
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at bd
  have low := sep (γ t) ⟨tl,out⟩
  have tri' : ‖h t‖ ≤ ‖h t-h a‖+‖h a‖ := by
    calc ‖h t‖ = ‖h t-h a+h a‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  change ‖h a‖ < η/2 at hsmall
  change η ≤ ‖h t‖ at low
  linarith

theorem finite_vertical_limit {q : QuadraticDifferential P}
    (closed : (Presentation.charts X).ClosedLeaves q)
    {D : Set ℂ} {f : ℂ → X} (op : IsOpen D) (nd : NaturalDevelopment q D f)
    {K : Set X} (kc : IsCompact K) {x T : ℝ} (hT : 0 < T)
    (seg : ∀ t ∈ Ioo 0 T, (x:ℂ)+(t:ℂ)*I ∈ D ∧ f ((x:ℂ)+(t:ℂ)*I) ∈ K) :
    ∃ p ∈ K, Tendsto (fun t : ℝ => f ((x:ℂ)+(t:ℂ)*I)) (𝓝[<] T) (𝓝 p) :=
  finite_vertical_limit_of_cones (coneCoordinate_nonempty q closed) op nd kc hT seg

end RiemannSurface.Flat
