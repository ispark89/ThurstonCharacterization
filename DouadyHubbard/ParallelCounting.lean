/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import DouadyHubbard.Section01
public import DouadyHubbard.ShortCurves

@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon
/-! # DH §7.1 on a marked sphere

After filling, disjoint representatives of one essential class determine
a strict chain of subsets of the filled marks. Counting this chain gives
the sharp bound without constructing annuli on arbitrary surfaces. -/

open Surface Thurston Set
open scoped Manifold ContDiff
noncomputable section
namespace DouadyHubbard
open Surface
open Collar
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

attribute [local instance] GeodesicModel.topology GeodesicModel.hausdorff
  GeodesicModel.charted GeodesicModel.analytic

namespace Pants
open Surface.Pants
open Thurston.Sphere
open scoped Thurston.Sphere OnePoint

/-- An isotopy relative to P preserves the partition of P into sides. -/
theorem cluster_isotopic {P C D : Set Y} {p : Y} (hC : EssentialCurve P C)
    (hp : p ∈ P) (iso : CurveIsotopic P C D) :
    cluster P C p = cluster P D p := by
  obtain ⟨a,ha,rfl⟩ := iso
  have fix {y : Y} (hy : y ∈ P) : a y = y := (eqOn_of_isotopic ha hy).symm
  have eq : a '' side C p = side (a '' C) p := by
    rw [side,a.image_connectedComponentIn (away hC hp),a.image_compl,fix hp]
  ext y
  by_cases hy : y ∈ P
  · have mem := a.injective.mem_set_image (s := side C p) (a := y)
    rw [eq,fix hy] at mem
    simp only [cluster,mem_sdiff,mem]
  · simp [cluster,hy]

/-- All curves surviving in one class have the same partition of the old
marks. Looking away from p, the sets of additional marks form a strict chain.
Their cardinalities therefore give an injection into the interval 0,…,r. -/
theorem parallel_count {P Q C : Set Y} (M : Straightening Q) (fin : Q.Finite) (sub : P ⊆ Q)
    (hC : EssentialCurve P C) {n : ℕ} (Γ : Multicurve Q n)
    (iso : ∀ i, CurveIsotopic P C (Γ.curve i)) : n ≤ (Q \ P).ncard + 1 := by
  have card := hC.four_le (Homeomorph.refl _) (fin.subset sub)
  obtain ⟨p,hp⟩ := (Set.ncard_pos (fin.subset sub)).mp (by omega)
  obtain ⟨x,hx,_⟩ := cluster_size hC hp
  let A (i) := cluster Q (Γ.curve i) p
  let R (i) := A i \ P
  have old (i) {z} (hz : z ∈ P) : z ∈ A i ↔ z ∈ cluster P C p := by
    rw [cluster_isotopic hC hp (iso i)]
    simp [A,cluster,hz,sub hz]
  have common (i) : x ∈ A i := (old i hx.1).mpr hx
  have rem (i) : R i ⊆ Q \ P := Set.sdiff_subset_sdiff_left Set.sdiff_subset
  have strict (i j) (ne : i ≠ j) (out : Disjoint (side (Γ.curve i) p) (Γ.curve j)) :
      (R j).ncard < (R i).ncard := by
    have inc : A j ⊆ A i :=
      nested (Γ.essential i) (Γ.essential j) (Γ.disjoint i j ne) (sub hp) out
    apply Set.ncard_lt_ncard _ (fin.subset ((rem i).trans Set.sdiff_subset))
    refine ⟨Set.sdiff_subset_sdiff_left inc,fun rev => ?_⟩
    apply Γ.distinct i j ne
    apply isotopic M fin (Γ.essential i) (Γ.essential j) (Γ.disjoint i j ne) (sub hp) out
    refine Set.Subset.antisymm ?_ inc
    intro z hz
    by_cases h : z ∈ P
    · exact (old j h).mpr ((old i h).mp hz)
    · exact (rev ⟨hz,h⟩).1
  let rank (i : Fin n) : Fin ((Q \ P).ncard + 1) :=
    ⟨(R i).ncard, Nat.lt_succ_of_le (Set.ncard_le_ncard (rem i) (fin.subset Set.sdiff_subset))⟩
  have inj : Function.Injective rank := by
    intro i j eq
    have same : (R i).ncard = (R j).ncard := congrArg Fin.val eq
    by_contra ne
    rcases both (Γ.essential i) (Γ.essential j) (Γ.disjoint i j ne) (sub hp)
        ⟨x,common i,common j⟩ with out | out
    · exact (strict i j ne out).ne same.symm
    · exact (strict j i (Ne.symm ne) out).ne same
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective rank inj

end Pants

/-- Parallel simple geodesics form a multicurve upstairs and represent one
essential class after filling. Each additional trace requires a new puncture. -/
theorem parallel_count_on_sphere {Q : Set S} (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : Q.Finite) (sub : P ⊆ Q) {x : TeichmullerSpace S Q} {y : TeichmullerSpace S P}
    (A : GeodesicModel y) (B : GeodesicModel x)
    {R : Finset A.X} {j : Filling B.X R}
    (classes : ∀ (g : ClosedGeodesic A.cover) (h : ClosedGeodesic B.cover),
      g.Simple → h.Simple → (j.SameClass g h ↔ CurveIsotopic P (A.curve g) (B.curve h)))
    (class_of_iso : ∀ h k : ClosedGeodesic B.cover, h.Simple → k.Simple →
      CurveIsotopic Q (B.curve h) (B.curve k) → ClassImage id h k)
    {g : ClosedGeodesic A.cover} (hg : g.Simple)
    {t : Finset (ClosedGeodesic B.cover)} (ht : Parallel j g t) :
    t.card ≤ (Q \ P).ncard + 1 := by
  classical
  rcases t.card.eq_zero_or_pos with hz | hp
  · exact hz ▸ Nat.zero_le _
  let e : Fin t.card ≃ ↥t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let a := fun i => (e i).val
  have simple (i) : (a i).Simple := ht.simple _ (e i).property
  have dis (i k) (ne : i ≠ k) : Disjoint (a i).trace (a k).trace :=
    ht.separate _ (e i).property _ (e k).property (fun eq => ne (e.injective (Subtype.ext eq)))
  let Γ : Multicurve Q t.card := {
    nonempty := hp
    curve := fun i => B.curve (a i)
    essential := fun i => (B.realizes _ (simple i)).1
    disjoint := fun i k ne => Set.disjoint_image_of_injective
      (Subtype.val_injective.comp B.mark.injective) (dis i k ne)
    distinct := by
      intro i k ne iso
      have eq := External.geodesic_unique inferInstance inferInstance _ _
        (class_of_iso _ _ (simple i) (simple k) iso)
      have d := dis i k ne
      rw [← eq] at d
      exact Set.disjoint_left.mp d (show (a i).path 0 ∈ (a i).trace from ⟨0,rfl⟩) ⟨0,rfl⟩ }
  obtain ⟨u⟩ := sphere
  have key := Pants.parallel_count (Pants.of_model u B) (fin.image u) (Set.image_mono sub)
    ((A.realizes _ hg).1.image u rfl) (Γ.transport u rfl)
    (fun i => ((classes _ _ hg (simple i)).mp (ht.same _ (e i).property)).image u rfl)
  rwa [← Set.image_sdiff u.injective,Set.ncard_image_of_injective _ u.injective] at key

end DouadyHubbard
end
