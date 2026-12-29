/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.IterationBasics
public import Foundations.SurfaceTopology.Covering.CircleLift
public import Foundations.SurfaceTopology.Covering.Peripheral

@[expose] public section
open HyperbolicSurface.Representatives

/-! # The multicurve composition formula, DH §1

The intermediate curve is a component of a finite covering over a
circle. The peripheral-curve argument shows that the intermediate circle
is essential whenever the composite lift is essential. -/
open Surface Thurston Set
open scoped Thurston.Sphere OnePoint
namespace Surface
variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]

/-- The intermediate curve is always an embedded circle and disjoint from
the original marks, even if the second lift is not essential. -/
theorem intermediate_circle (G : ThurstonMap S) {C E : Set S}
    (hc : EssentialCurve G.P C)
    (he : ∃ z ∈ G.f ⁻¹' C, connectedComponentIn (G.f ⁻¹' C) z = E) :
    Nonempty (E ≃ₜ Circle) ∧ Disjoint E G.P :=
  Peripheral.circle_preimage G hc.1 hc.2.1 he

/-- An essential lift of the composite necessarily passes through
an essential intermediate curve. -/
theorem External.essential_intermediate (F G : ThurstonMap S) (marks : G.P = F.P)
    {C E D : Set S} (hc : EssentialCurve G.P C)
    (he : ∃ z ∈ G.f ⁻¹' C, connectedComponentIn (G.f ⁻¹' C) z = E)
    (hd : EssentialLift F E D) :
    EssentialCurve G.P E := by
  obtain ⟨h, dis⟩ := intermediate_circle G hc he
  refine ⟨h, dis, fun x hx => ?_⟩
  by_contra bad
  rw [marks] at bad dis
  refine Peripheral.no_lift F h dis hx ?_ hd
  intro a ha b hb
  exact by_contra fun ne => bad ⟨a,ha.1,b,hb.1,ne,ha.2,hb.2⟩

namespace Composition
variable {F G H : ThurstonMap S} {n : ℕ}

/-- The essential components of the composite are precisely the iterated
essential components. The only topological input discards inessential
intermediate curves. -/
theorem lift_iff (map : H.f = G.f ∘ F.f) (marks : G.P = F.P) (ph : H.P = F.P)
    {C D : Set S} (hc : EssentialCurve G.P C) :
    EssentialLift H C D ↔ ∃ E, EssentialLift G C E ∧ EssentialLift F E D := by
  unfold EssentialLift
  rw [map, ph, Set.preimage_comp]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hd⟩
    let E := connectedComponentIn (G.f ⁻¹' C) (F.f x)
    have he : ∃ z ∈ G.f ⁻¹' C, connectedComponentIn (G.f ⁻¹' C) z = E := ⟨_, hx, rfl⟩
    have lift : EssentialLift F E (connectedComponentIn (F.f ⁻¹' G.f ⁻¹' C) x) :=
      ⟨⟨x, mem_connectedComponentIn (show F.f x ∈ G.f ⁻¹' C from hx),
        (nested_component (F := F) (A := G.f ⁻¹' C) hx).symm⟩, hd⟩
    exact ⟨E, ⟨he, External.essential_intermediate F G marks hc he lift⟩, lift⟩
  · rintro ⟨_, ⟨⟨z, _, rfl⟩, _⟩, ⟨⟨x, hx, rfl⟩, hd⟩⟩
    have h : F.f x ∈ connectedComponentIn (G.f ⁻¹' C) z := hx
    have h' := connectedComponentIn_subset _ _ h
    exact ⟨⟨x, h', by rw [connectedComponentIn_eq h]; exact nested_component h'⟩, hd⟩

theorem intermediate_unique {C D E B : Set S}
    (hE : EssentialLift G C E) (hB : EssentialLift G C B)
    (dE : EssentialLift F E D) (dB : EssentialLift F B D) : E = B := by
  obtain ⟨x, hx, rfl⟩ := dE.1
  obtain ⟨y, _, ey⟩ := dB.1
  have hy : F.f x ∈ B :=
    connectedComponentIn_subset (F.f ⁻¹' B) y (ey.symm ▸ mem_connectedComponentIn hx)
  obtain ⟨a, _, rfl⟩ := hE.1
  obtain ⟨b, _, rfl⟩ := hB.1
  exact (connectedComponentIn_eq (show F.f x ∈ connectedComponentIn _ a from hx)).trans
    (connectedComponentIn_eq hy).symm

/-- The sheets of a lift of E multiply the sheets of E over C. -/
theorem sheets (F G : ThurstonMap S) {D E : Set S} {d : ℕ}
    (hd : EssentialLift F E D)
    (fib : ∀ z ∈ E, (D ∩ F.f ⁻¹' {z}).ncard = d) (y : S) :
    (D ∩ (G.f ∘ F.f) ⁻¹' {y}).ncard = d * (E ∩ G.f ⁻¹' {y}).ncard := by
  classical
  have into : D ⊆ F.f ⁻¹' E := by
    obtain ⟨x, _, rfl⟩ := hd.1
    exact connectedComponentIn_subset _ _
  have hA : (D ∩ (G.f ∘ F.f) ⁻¹' {y}).Finite :=
    ((G.fiber_finite y).preimage' (f := F.f) (fun z _ => F.fiber_finite z)).inter_of_right D
  have hB := (G.fiber_finite y).inter_of_right E
  have maps : MapsTo F.f (↑hA.toFinset : Set S) ↑hB.toFinset := by
    intro x hx
    obtain ⟨h1,h2⟩ := hA.mem_toFinset.mp hx
    exact hB.mem_toFinset.mpr ⟨into h1,h2⟩
  rw [Set.ncard_eq_toFinset_card _ hA, Set.ncard_eq_toFinset_card _ hB,
    Finset.card_eq_sum_card_fiberwise maps, Nat.mul_comm]
  apply Finset.sum_const_nat
  intro z hz
  obtain ⟨hzE, hzG⟩ := hB.mem_toFinset.mp hz
  rw [← fib z hzE, ← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext x
  rw [Finset.mem_coe, Finset.mem_filter, hA.mem_toFinset]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
  change G.f (F.f x) = y
  rw [show F.f x = z from h.2]
  exact hzG

variable [T2Space S] [CompactSpace S]

open scoped Classical

/-- All essential two-stage lifts are stable on the same list. -/
theorem stable (Γ : StableMulticurve F n) (Δ : StableMulticurve G n)
    (map : H.f = G.f ∘ F.f) (marks : G.P = F.P) (ph : H.P = F.P)
    (same : Δ.curve = Γ.curve) :
    ∃ Ψ : StableMulticurve H n, Ψ.curve = Γ.curve := by
  let A : Multicurve H.P n :=
    { nonempty := Γ.nonempty
      curve := Γ.curve
      essential := fun i => by rw [ph]; exact Γ.essential i
      disjoint := Γ.disjoint
      distinct := fun i j ne => by rw [ph]; exact Γ.distinct i j ne }
  have hA : A.IsStable := by
    intro j D hd
    have input : EssentialLift H (Δ.curve j) D := by rw [same]; exact hd
    obtain ⟨E, he, lift⟩ := (lift_iff map marks ph (Δ.essential j)).mp input
    obtain ⟨k, hk⟩ := Δ.isStable j E he
    change CurveIsotopic G.P E (Δ.curve k) at hk
    rw [same, marks] at hk
    obtain ⟨_, v, _, iso, matchLift, _⟩ := hk.lift_components
    obtain ⟨i, hi⟩ := Γ.isStable k _ ((matchLift D).mp lift)
    refine ⟨i, ?_⟩
    change CurveIsotopic H.P D (Γ.curve i)
    rw [ph]
    exact (iso D).trans hi
  exact ⟨A.bundle hA, rfl⟩

/-- Contribution of the components over one fixed intermediate component.
An ambient isotopy of that component transports the entire fiber to the
chosen multicurve representative. Distinct parallel lifts stay distinct. -/
theorem over_component (Γ : StableMulticurve F n) (Δ : StableMulticurve G n)
    (Ψ : StableMulticurve H n) (map : H.f = G.f ∘ F.f) (marks : G.P = F.P)
    (ph : H.P = F.P) (same : Ψ.curve = Δ.curve)
    (i j k : Fin n) {E : Set S} (he : E ∈ Δ.lifts j)
    (hk : CurveIsotopic F.P E (Γ.curve k)) :
    (∑ D ∈ (Ψ.lifts j).filter (fun D =>
      CurveIsotopic F.P D (Γ.curve i) ∧ EssentialLift F E D),
      (1 : ℝ) / (Ψ.degree j D : ℝ)) =
      Γ.matrix i k * (1 / (Δ.degree j E : ℝ)) := by
  obtain ⟨u, v, hu, iso, matchLift, card⟩ := hk.lift_components
  have good (D : Set S) : CurveIsotopic F.P D (Γ.curve i) ↔
      CurveIsotopic F.P (v '' D) (Γ.curve i) :=
    ⟨fun h => (iso D).symm.trans h, fun h => (iso D).trans h⟩
  have mem (D : Set S) : EssentialLift F E D ↔ v '' D ∈ Γ.lifts k := by
    rw [Γ.mem_lifts, matchLift D]
  have above (D : Set S) (h : EssentialLift F E D) : D ∈ Ψ.lifts j := by
    rw [Ψ.mem_lifts, same]
    exact (lift_iff map marks ph (Δ.essential j)).mpr ⟨E, (Δ.mem_lifts j E).mp he, h⟩
  unfold StableMulticurve.matrix
  rw [Finset.sum_mul]
  apply Finset.sum_bij (fun D _ => v '' D)
  · intro D hd
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨(mem D).mp h2, (good D).mp h1⟩
  · exact fun _ _ _ _ eq => v.injective.image_injective eq
  · intro B hb
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hb
    have e : v '' (v.symm '' B) = B := by rw [Set.image_image]; simp
    have hd := (mem (v.symm '' B)).mpr (by rw [e]; exact h1)
    refine ⟨v.symm '' B, Finset.mem_filter.mpr ⟨above _ hd, ?_, hd⟩, e⟩
    exact (good _).mpr (by rw [e]; exact h2)
  · intro D hd
    obtain ⟨hD, _, hlift⟩ := Finset.mem_filter.mp hd
    have hcard (z : S) (hz : z ∈ E) :
        (D ∩ F.f ⁻¹' {z}).ncard = Γ.degree k (v '' D) := by
      rw [card D z]
      exact Γ.fiber_card k _ ((mem D).mp hlift) _ (hu ▸ Set.mem_image_of_mem _ hz)
    let y := (Δ.essential j).1.some.symm 1
    have hy : y.val ∈ Ψ.curve j := by rw [same]; exact y.property
    have deg : Ψ.degree j D = Γ.degree k (v '' D) * Δ.degree j E := by
      rw [← Ψ.fiber_card j D hD y.val hy, map, sheets F G hlift hcard,
        Δ.fiber_card j E he y.val y.property]
    rw [deg, Nat.cast_mul, one_div_mul_one_div]

/-- Partition the composite lifts first by actual intermediate component
and only then by its isotopy class. -/
theorem matrix (Γ : StableMulticurve F n) (Δ : StableMulticurve G n)
    (Ψ : StableMulticurve H n) (map : H.f = G.f ∘ F.f) (marks : G.P = F.P)
    (ph : H.P = F.P) (same : Δ.curve = Γ.curve) (same' : Ψ.curve = Γ.curve) :
    Ψ.matrix = Γ.matrix * Δ.matrix := by
  ext i j
  have matchCurves := same'.trans same.symm
  let t := (Ψ.lifts j).filter (fun D => CurveIsotopic F.P D (Γ.curve i))
  have decomp (D : Set S) (hd : D ∈ t) : ∃ E, E ∈ Δ.lifts j ∧ EssentialLift F E D := by
    have h := (Ψ.mem_lifts j D).mp (Finset.mem_filter.mp hd).1
    rw [matchCurves] at h
    obtain ⟨E, he, lift⟩ := (lift_iff map marks ph (Δ.essential j)).mp h
    exact ⟨E, (Δ.mem_lifts j E).mpr he, lift⟩
  let mid (D : Set S) := if hd : D ∈ t then (decomp D hd).choose else ∅
  have mid_spec (D : Set S) (hd : D ∈ t) :
      mid D ∈ Δ.lifts j ∧ EssentialLift F (mid D) D := by
    rw [show mid D = (decomp D hd).choose from dite_eq_left hd]
    exact (decomp D hd).choose_spec
  let index (E : Set S) :=
    if h : E ∈ Δ.lifts j then (Δ.stable j E h).choose else j
  have rep (E : Set S) (he : E ∈ Δ.lifts j) :
      CurveIsotopic G.P E (Δ.curve (index E)) := by
    rw [show index E = (Δ.stable j E he).choose from dite_eq_left he]
    exact (Δ.stable j E he).choose_spec
  calc
    Ψ.matrix i j = ∑ D ∈ t, (1 : ℝ) / Ψ.degree j D := by
      unfold StableMulticurve.matrix
      rw [same', ph]
    _ = ∑ E ∈ Δ.lifts j, Γ.matrix i (index E) * (1 / (Δ.degree j E : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun D hd => (mid_spec D hd).1)]
      apply Finset.sum_congr rfl
      intro E he
      have hk := rep E he
      rw [same, marks] at hk
      rw [← over_component Γ Δ Ψ map marks ph matchCurves i j _ he hk]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext D
      simp only [Finset.mem_filter, t]
      constructor
      · rintro ⟨⟨hd, hi⟩, rfl⟩
        exact ⟨hd, hi, (mid_spec D (Finset.mem_filter.mpr ⟨hd, hi⟩)).2⟩
      · rintro ⟨hd, hi, lift⟩
        have ht : D ∈ t := Finset.mem_filter.mpr ⟨hd, hi⟩
        obtain ⟨h1, h2⟩ := mid_spec D ht
        exact ⟨⟨hd, hi⟩, intermediate_unique ((Δ.mem_lifts j _).mp h1)
          ((Δ.mem_lifts j _).mp he) h2 lift⟩
    _ = (Γ.matrix * Δ.matrix) i j := by
      rw [← Finset.sum_fiberwise (Δ.lifts j) index, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      unfold StableMulticurve.matrix
      rw [Finset.mul_sum]
      apply Finset.sum_congr
      · ext E
        rw [Finset.mem_filter, Finset.mem_filter]
        exact and_congr_right fun he =>
          ⟨fun eq => eq ▸ rep E he, fun h => by_contra fun ne =>
            Δ.distinct _ _ ne ((rep E he).symm.trans h)⟩
      · intro E h
        have he := Finset.mem_filter.mp h
        have eq : index E = k := by
          by_contra ne
          exact Δ.distinct _ _ ne ((rep E he.1).symm.trans he.2)
        rw [eq]

end Composition

/-- Lemma 1.1, p. 265. This includes stability for the iterate and constructs
a genuine v3 Thurston map for that iterate. Matching the *ordered* lists
of curves fixes the indexing in the matrix equality. -/
theorem lemma_1_1 (F : ThurstonMap S) {n k : ℕ} (Γ : StableMulticurve F n) (hk : 0 < k) :
    ∃ (G : ThurstonMap S) (Δ : StableMulticurve G n),
      G.f = F.f^[k] ∧ G.localDegree = (fun x => F.iterateDegree x k) ∧
      G.degree = F.degree ^ k ∧ G.P = F.P ∧ Δ.curve = Γ.curve ∧
      Δ.matrix = Γ.matrix ^ k := by
  let : T2Space S := F.sphere.some.symm.t2Space
  let : CompactSpace S := F.sphere.some.symm.compactSpace
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases first : k = 0
    · subst k
      refine ⟨F, Γ, ?_, ?_, ?_, rfl, rfl, ?_⟩
      · simp
      · funext x
        simp [ThurstonMap.iterateDegree]
      · simp
      · simp
    obtain ⟨G, Δ, map, loc, deg, marks, same, mat⟩ := ih (Nat.pos_of_ne_zero first)
    obtain ⟨H, comp, loc', deg', ph⟩ := Composition.next_map F G map loc
    obtain ⟨Ψ, same'⟩ := Composition.stable Γ Δ comp marks ph same
    refine ⟨H, Ψ, ?_, loc', ?_, ph, same', ?_⟩
    · rw [comp, map, Function.iterate_succ]
    · rw [deg', deg, pow_succ]
    · rw [Composition.matrix Γ Δ Ψ comp marks ph same same', mat, pow_succ']

end Surface
