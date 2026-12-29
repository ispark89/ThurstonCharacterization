/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Automorphism
public import TeichmullerSpace.Criterion

@[expose] public section
/-! # Rigidity at a fixed point of the pullback

For two realizing squares representing the same Teichmüller point, the
biholomorphic identification on targets lifts to a holomorphic identification
on sources. The two identifications agree at all marked points, so three
marks suffice to conclude that they give a single conjugacy.
-/
open Surface Set
open scoped Manifold
namespace Thurston
open Sphere
open scoped Thurston.Sphere

theorem eqOn_of_isotopic {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {a b : X ≃ₜ Z} {P : Set X}
    (h : SurfaceIsotopicRel a.toContinuousMap b.toContinuousMap P) : Set.EqOn a b P := by
  obtain ⟨H, _⟩ := h
  exact fun _ hx => (H.eq_fst 0 hx).symm.trans (H.eq_snd 0 hx)

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S] {F : ThurstonMap S}

theorem ThurstonMap.three_marks (hyp : F.HyperbolicOrbifold) : 2 < F.P.ncard := by
  have le : (2 : ℝ) < (F.P.ncard : ℝ) := by
    have h : (2 : ℝ) < ∑ y ∈ F.pcf.toFinset,
        (1 - if F.weight y = 0 then (0 : ℝ) else 1 / (F.weight y : ℝ)) :=
      sub_neg.mp hyp
    apply h.trans_le
    rw [Set.ncard_eq_toFinset_card F.P F.pcf]
    calc
      _ ≤ ∑ _y ∈ F.pcf.toFinset, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro y _
        apply sub_le_self
        split <;> positivity
      _ = _ := by simp; rfl
  exact_mod_cast le

/-- A conjugacy in the sense used by the rigidity statement. -/
def MobiusConjugate (R T : Y → Y) : Prop :=
  ∃ h : Y ≃ₜ Y, RationalOnSphere h ∧ ∀ z, h (R z) = T (h z)

variable [T2Space S] [CompactSpace S]

/-- A target isomorphism matching the markings up to isotopy already
conjugates the maps when there are at least three marks. -/
theorem conjugates_of_isotopy (marks : 2 < F.P.ncard)
    {a b c d : S ≃ₜ Y} {R T : Y → Y}
    (r : RationalOnSphere R) (s : RationalOnSphere T)
    (ab : SurfaceIsotopicRel b.toContinuousMap a.toContinuousMap F.P)
    (cd : SurfaceIsotopicRel d.toContinuousMap c.toContinuousMap F.P)
    (e : ∀ x, R (b x) = a (F.f x)) (g : ∀ x, T (d x) = c (F.f x))
    {h : Y ≃ₜ Y} (dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (ac : SurfaceIsotopicRel (a.trans h).toContinuousMap c.toContinuousMap F.P) :
    ∀ z, h (R z) = T (h z) := by
  let u := (a.trans h).trans c.symm
  have hu : SurfaceIsotopicRel u.toContinuousMap (Homeomorph.refl S).toContinuousMap F.P := by
    have t := ac.postcomp c.symm
    have eq : c.symm.toContinuousMap.comp c.toContinuousMap = (Homeomorph.refl S).toContinuousMap := by
      ext x
      exact c.symm_apply_apply x
    rw [eq] at t
    exact t
  obtain ⟨v, hv, comm⟩ := F.liftsIsotopies u hu
  let k := (b.symm.trans v).trans d
  have kb (x : S) : k (b x) = d (v x) := by simp [k]
  have lift (z : Y) : T (k z) = h (R z) := by
    obtain ⟨x, rfl⟩ := b.surjective z
    rw [kb, g, comm, e]
    exact c.apply_symm_apply _
  have fin (z : Y) : ((h ∘ R) ⁻¹' {z}).Finite := by
    apply ((F.fiber_finite (a.symm (h.symm z))).image b).subset
    intro y hy
    obtain ⟨x, rfl⟩ := b.surjective y
    refine ⟨x, ?_, rfl⟩
    change h (R (b x)) = z at hy
    rw [e] at hy
    exact (a.symm_apply_eq.mpr (h.symm_apply_eq.mpr hy.symm)).symm
  have dk := mdiff_of_lift k (dh.comp r.mdifferentiable) s.mdifferentiable lift fin
  have agree (x : S) (hx : x ∈ F.P) : k (b x) = h (b x) := by
    have vx : v x = x := eqOn_of_isotopic hv hx
    rw [kb, vx, eqOn_of_isotopic cd hx, eqOn_of_isotopic ab hx]
    exact (eqOn_of_isotopic ac hx).symm
  obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := (Set.two_lt_ncard_iff F.pcf).mp marks
  have kh := eq_of_three dk dh (b.injective.ne xy) (b.injective.ne xz) (b.injective.ne yz)
    (agree x hx) (agree y hy) (agree z hz)
  intro z
  rw [← lift, kh]

variable [SecondCountableTopology S] [ConnectedSpace S] [OrientedSurface S]

/-- Equality of the two target Teichmüller classes suffices. -/
theorem conjugate_of_same_class (marks : 2 < F.P.ncard)
    {a b c d : S ≃ₜ Y} {R T : Y → Y} (ha : PositiveMarking a) (hc : PositiveMarking c)
    (r : RationalOnSphere R) (s : RationalOnSphere T)
    (ab : SurfaceIsotopicRel b.toContinuousMap a.toContinuousMap F.P)
    (cd : SurfaceIsotopicRel d.toContinuousMap c.toContinuousMap F.P)
    (e : ∀ x, R (b x) = a (F.f x)) (g : ∀ x, T (d x) = c (F.f x))
    (eq : TeichmullerSpace.mk (ha.marked F.P) = TeichmullerSpace.mk (hc.marked F.P)) :
    MobiusConjugate R T := by
  obtain ⟨h, dh, _, hi⟩ := TeichmullerSpace.mk_eq_mk.mp eq
  exact ⟨h, automorphism_rational (h := h) dh,
    conjugates_of_isotopy marks r s ab cd e g (h := h) dh hi⟩

/-- Only uniqueness among the sphere representatives is needed. -/
theorem ThurstonMap.rigidity_of_unique_sphere_fixedPoint (hyp : F.HyperbolicOrbifold)
    (unique : ∀ (a c : S ≃ₜ Y) (ha : PositiveMarking a) (hc : PositiveMarking c),
      Function.IsFixedPt F.sigma (TeichmullerSpace.mk (ha.marked F.P)) →
      Function.IsFixedPt F.sigma (TeichmullerSpace.mk (hc.marked F.P)) →
      TeichmullerSpace.mk (ha.marked F.P) = TeichmullerSpace.mk (hc.marked F.P))
    {R T : Y → Y} (hr : Realizes F R) (ht : Realizes F T) : MobiusConjugate R T := by
  obtain ⟨a, b, ha, _, r, ab, e⟩ := hr
  obtain ⟨c, d, hc, _, s, cd, g⟩ := ht
  exact conjugate_of_same_class (ThurstonMap.three_marks hyp) ha hc r s ab cd e g
    (unique a c ha hc (ha.fixedPoint r ab e) (hc.fixedPoint s cd g))

theorem ThurstonMap.rigidity_of_unique_fixedPoint (hyp : F.HyperbolicOrbifold)
    (unique : ∀ x y, Function.IsFixedPt F.sigma x → Function.IsFixedPt F.sigma y → x = y)
    {R T : Y → Y} (hr : Realizes F R) (ht : Realizes F T) : MobiusConjugate R T :=
  rigidity_of_unique_sphere_fixedPoint hyp (fun _ _ _ _ => unique _ _) hr ht

end Thurston
