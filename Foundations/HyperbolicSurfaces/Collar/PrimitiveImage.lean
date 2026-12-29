/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.CoveringLines

@[expose] public section

/-! # Primitive periods under filling

Lift a loop in the given free homotopy class to the strip of its
closed geodesic. Its full traversal lifts with translation by one.
Every other period induces a commuting deck transformation, hence
a translation. Its amount is determined by the periodic error of the
real part of the lift, and gives a period of the original geodesic. -/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval
noncomputable section
namespace Surface.Collar
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace ℂ X] [ChartedSpace ℂ Y]

open StripCover

/-- A deck transformation commuting with the unit shift is translation
by a real number. The inverse branches give holomorphicity. -/
private theorem deck_translation [IsManifold 𝓘(ℂ) ω X] {H : ℝ} (A : StripCover X H)
    (T : ContinuousMap (Strip H) (Strip H)) (deck : ∀ z, A.p (T z) = A.p z)
    (comm : ∀ z, T (shift 1 z) = shift 1 (T z)) :
    ∃ c : ℝ, ∀ z : Strip H, (T z).val = z.val + c := by
  classical
  let v := fun z : ℂ => if hz : z ∈ Strip H then (T ⟨z,hz⟩).val else 0
  have eq (z : ℂ) (hz : z ∈ Strip H) : v z = (T ⟨z,hz⟩).val := dite_eq_left hz
  have inside : MapsTo v (Strip H) (Strip H) :=
    fun z hz => (eq z hz).symm ▸ (T ⟨z,hz⟩).property
  have lifts (z : ℂ) (hz : z ∈ Strip H) : A.p (v z) = A.p z :=
    (congrArg _ (eq z hz)).trans (deck _)
  have rule (z : ℂ) (hz : z ∈ Strip H) : v (z+1) = v z + ((1:ℤ):ℂ) := by
    have hz' : z + 1 ∈ Strip H := by simpa using Strip.add_int hz 1
    rw [eq _ hz',eq _ hz]
    simpa [shift] using congrArg Subtype.val (comm ⟨z,hz⟩)
  have cv : ContinuousOn v (Strip H) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtypeVal.comp T.continuous).congr (fun z => (eq z z.property).symm)
  have dv : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) v (Strip H) := by
    intro z hz
    have nh := (Strip.isOpen H).mem_nhds hz
    obtain ⟨b,db,inv⟩ := A.inverse _ (inside hz)
    rw [lifts z hz] at db
    apply MDifferentiableAt.mdifferentiableWithinAt
    apply (db.comp z (A.holomorphic.mdifferentiableAt nh)).congr_of_eventuallyEq
    filter_upwards [nh,(cv.continuousAt nh).eventually inv] with w hw ih
    rw [comp_apply,← lifts _ hw,ih]
  obtain ⟨c,hc⟩ := StripEstimate.affine A.pos v inside dv 1 (Or.inl rfl) rule
  refine ⟨c,fun z => ?_⟩
  simpa using (eq _ z.property).symm.trans (hc _ z.property)

/-- If the displacement over a unit step is one, every other constant
displacement is also equal to its step. -/
private theorem displacement (f : ℝ → ℝ) (cf : Continuous f)
    (one : ∀ x, f (x+1) = f x + 1) {t c : ℝ} (step : ∀ x, f (x+t) = f x + c) :
    c = t := by
  let b (x : ℝ) := f x - x
  have per : Periodic b 1 := by intro x; unfold b; rw [one]; ring
  have cb : Continuous b := cf.sub continuous_id
  obtain ⟨x,_,mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) cb.continuousOn
  have bound (y : ℝ) : b y ≤ b x := by
    obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico (zero_lt_one : (0:ℝ) < 1) y 0
    rw [zero_add] at hm
    rw [← per.sub_zsmul_eq m]
    exact mx (Ico_subset_Icc_self hm)
  have u := bound (x+t)
  have v := bound (x-t)
  unfold b at u v
  rw [step] at u
  have e := step (x-t)
  rw [sub_add_cancel] at e
  linarith

/-- Transfer the periods of a loop to the axis of the covering strip
via a lifted loop with winding one. -/
private theorem period_on_axis [IsManifold 𝓘(ℂ) ω X] {H : ℝ} (A : StripCover X H)
    (β : ContinuousMap ℝ (Strip H)) (one : ∀ x, β (x+1) = shift 1 (β x))
    {t : ℝ} (per : ∀ x, A.p (β (x+t)) = A.p (β x)) :
    ∀ x : ℝ, A.p (↑(x+t) : ℂ) = A.p x := by
  let := (Strip.convex H).contractibleSpace ⟨_,(β 0).property⟩
  let := (Strip.isOpen H).locallyPathConnectedSpace
  let u : ContinuousMap (Strip H) X := ⟨_,A.covering.continuous⟩
  obtain ⟨T,⟨tz,lifted⟩,_⟩ := A.covering.existsUnique_continuousMap_lifts u
    (β 0) (β (0+t)) (per 0)
  have deck (z : Strip H) : A.p (T z) = A.p z := congrFun lifted z
  have step : ∀ x, T (β x) = β (x+t) := by
    refine congrFun (A.covering.eq_of_comp_eq (T.continuous.comp β.continuous)
      (β.continuous.comp (continuous_id.add continuous_const)) ?_ 0 tz)
    exact funext fun x => (deck (β x)).trans (per x).symm
  have comm : ∀ z, T (shift 1 z) = shift 1 (T z) := by
    refine congrFun (A.covering.eq_of_comp_eq (T.continuous.comp (continuous_shift 1))
      ((continuous_shift 1).comp T.continuous) ?_ (β 0) ?_)
    · exact funext fun z => (deck (shift 1 z)).trans ((A.period _ z.property 1).trans
        ((deck z).symm.trans (A.period _ (T z).property 1).symm))
    · rw [← one,step,step,← one,add_right_comm]
  obtain ⟨c,hc⟩ := deck_translation A T deck comm
  have e : c = t := by
    refine displacement (fun x => (β x).val.re)
      (Complex.continuous_re.comp (continuous_subtypeVal.comp β.continuous)) ?_ ?_
    · intro x
      simp [one,shift]
    · intro x
      simp [← step,hc]
  subst c
  intro x
  let z : Strip H := ⟨x,Strip.real A.pos x⟩
  rw [Complex.ofReal_add]
  exact (congrArg A.p (hc z).symm).trans (deck z)

/-- The primitive period of the geodesic downstairs precludes a
proper multiple traversal upstairs in the same free homotopy class. -/
theorem primitive_image [T2Space X] [IsManifold 𝓘(ℂ) ω X]
    {C : Cover X} {D : Cover Y} {P : Finset X} (j : Filling Y P)
    (g : ClosedGeodesic C) (l : GeodesicLine) {a : ℝ} (pos : 0 < a)
    (per : Periodic (D.proj ∘ l.point) a)
    (same : ∃ H : ContinuousMap (I × I) X, (∀ t, H (t, 0) = H (t, 1)) ∧
      (∀ s, H (0, s) = g.path (g.length * (s : ℝ))) ∧
      ∀ s, H (1, s) = j.incl (D.proj (l.point (a*(s:ℝ))))) :
    ∀ t : ℝ, 0 < t → Periodic (D.proj ∘ l.point) t → a ≤ t := by
  obtain ⟨H,A,_,core⟩ := External.cyclic_strip inferInstance inferInstance g
  obtain ⟨B,loop,first,last⟩ := same
  let α : ContinuousMap I (Strip H) :=
    ⟨fun s => ⟨((s : ℝ) : ℂ), Strip.real A.pos _⟩, by fun_prop⟩
  have base (s : I) : B (0,s) = A.p (α s) := (first s).trans (core s).symm
  have wind : α 1 = shift 1 (α 0) := by apply Subtype.ext; simp [α,shift]
  obtain ⟨γ,ends,w⟩ := A.move_loop B loop α base wind
  let f : ContinuousMap ℝ X :=
    ⟨fun x => j.incl (D.proj (l.point (a*x))),j.embedding.continuous.comp
      ((LiftLines.line_cont D l).comp (continuous_const.mul continuous_id))⟩
  have line (s : I) : A.p (γ s) = f s := (ends s).trans (last s)
  obtain ⟨β,⟨hz,lift⟩,_⟩ := A.covering.existsUnique_continuousMap_lifts f 0 (γ 0) (line 0)
  have check (x : ℝ) : A.p (β x) = f x := congrFun lift x
  have axis : ∀ s : I, β (s:ℝ) = γ s := by
    refine congrFun (A.covering.eq_of_comp_eq (β.continuous.comp continuous_subtypeVal)
      γ.continuous ?_ 0 hz)
    exact funext fun s => (check s).trans (line s).symm
  have one : ∀ x : ℝ, β (x+1) = shift 1 (β x) := by
    refine congrFun (A.covering.eq_of_comp_eq (β.continuous.comp (continuous_id.add continuous_const))
      ((continuous_shift 1).comp β.continuous) ?_ 0 ?_)
    · funext x
      have eq : f (x+1) = f x := by
        change j.incl (D.proj (l.point (a*(x+1)))) = _
        rw [mul_add,mul_one]
        exact congrArg j.incl (per _)
      exact (check (x+1)).trans (eq.trans ((check x).symm.trans
        (A.period _ (β x).property 1).symm))
    · simp only [zero_add,hz]
      exact (axis 1).trans w
  intro t ht pt
  have step (x : ℝ) : A.p (β (x+t/a)) = A.p (β x) := by
    rw [check,check]
    change j.incl (D.proj (l.point (a*(x+t/a)))) = _
    rw [mul_add,mul_div_cancel₀ _ pos.ne']
    exact congrArg j.incl (pt _)
  have induced : Periodic g.path (g.length * (t/a)) := by
    intro x
    have e := period_on_axis A β one step (x/g.length)
    rw [core,core,mul_add,mul_div_cancel₀ _ g.pos.ne'] at e
    exact e
  have bound := g.primitive _ (mul_pos g.pos (div_pos ht pos)) induced
  exact (one_le_div pos).mp ((le_mul_iff_one_le_right g.pos).mp bound)

end Surface.Collar
