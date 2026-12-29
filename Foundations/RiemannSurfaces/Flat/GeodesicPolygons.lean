/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section
/-! # The angle calculation in Teichmüller's polygon lemma

The angles are measured in units of π. The data below describe the
incidence and Euclidean angles of a finite triangulation of a region.
Euler characteristic and the fact that the boundary is a union of cycles
are recorded as hypotheses on this data, not as assumptions about an
arbitrary quadratic differential.

Strebel, Quadratic Differentials (1984), §14.1: the interior angle at a
zero of order k in a natural coordinate is (k+2)/2 times the ordinary
coordinate angle. The formula for polygonal regions follows by summing
the triangle angles. The no-bigon and flat annulus consequences require
no curvature axiom. Constructing such a triangulation for an arbitrary
region of a singular flat Riemann surface is a separate geometric step.
-/
open Finset BigOperators
open scoped EuclideanGeometry
namespace RiemannSurface.Flat

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  [DecidableEq V] [DecidableEq E]

/-- The angle data of a finite collection of Euclidean triangles
with glued sides and a boundary. The incidence of each directed face
corner/side is recorded by its vertex/edge in the quotient. -/
structure PolygonTriangulation (V E F : Type*) [Fintype V] [Fintype E]
    [Fintype F] [DecidableEq V] [DecidableEq E] where
  vertex : F × Fin 3 → V
  edge : F × Fin 3 → E
  boundaryV : Finset V
  boundaryE : Finset E
  point : F → Fin 3 → ℂ
  distinct : ∀ f, point f 1 ≠ point f 0
  incidence : ∀ e : E,
    (Finset.univ.filter (fun p : F × Fin 3 => edge p = e)).card =
      if e ∈ boundaryE then 1 else 2
  boundary_cycle : boundaryV.card = boundaryE.card

namespace PolygonTriangulation

variable (T : PolygonTriangulation V E F)

/-- Angle at the i-th corner in the model Euclidean triangle. -/
noncomputable def angle (p : F × Fin 3) : ℝ :=
  EuclideanGeometry.angle (T.point p.1 (p.2+1)) (T.point p.1 p.2)
    (T.point p.1 (p.2+2)) / Real.pi

theorem triangle_angle_sum (f : F) : ∑ i : Fin 3, T.angle (f,i) = 1 := by
  have hp := Real.pi_pos
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi
    (T.point f 2) (T.distinct f)
  rw [Fin.sum_univ_three]
  unfold angle
  norm_num at *
  rw [← add_div, ← add_div]
  apply (div_eq_iff hp.ne').mpr
  rw [one_mul]
  simp only [EuclideanGeometry.angle_comm (T.point f 1) (T.point f 0) (T.point f 2),
    EuclideanGeometry.angle_comm (T.point f 2) (T.point f 1) (T.point f 0),
    EuclideanGeometry.angle_comm (T.point f 0) (T.point f 2) (T.point f 1)]
  linarith

/-- All angles incident to a vertex, in units of π. -/
noncomputable def totalAngle (v : V) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p => T.vertex p = v), T.angle p

/-- Interior defects are 2π minus the total angle; boundary defects are
π minus the angle on the side of the region. Units are π. -/
noncomputable def defect (v : V) : ℝ :=
  (if v ∈ T.boundaryV then 1 else 2) - T.totalAngle v

/-- Double counting the triangle sides (boundary edges counted once,
interior edges twice). -/
theorem count_edges :
    3 * Fintype.card F + T.boundaryV.card = 2 * Fintype.card E := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (F × Fin 3))) (t := (Finset.univ : Finset E))
    (f := T.edge) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
  simp_rw [T.incidence] at h
  have he : ∑ e : E, (if e ∈ T.boundaryE then 1 else 2 : ℕ) +
        T.boundaryE.card = 2 * Fintype.card E := by
    have hcard : T.boundaryE.card =
        ∑ e : E, (if e ∈ T.boundaryE then 1 else 0 : ℕ) := by
      rw [← Finset.sum_filter]
      simp
    rw [hcard]
    rw [← Finset.sum_add_distrib]
    have e : ∀ e : E, (if e ∈ T.boundaryE then 1 else 2 : ℕ) +
          (if e ∈ T.boundaryE then 1 else 0) = 2 := by
      intro e
      by_cases he : e ∈ T.boundaryE <;> simp [he]
    simp_rw [e]
    simp [Nat.mul_comm]
  rw [← T.boundary_cycle, ← h] at he
  omega

theorem total_angle_sum : ∑ v : V, T.totalAngle v = (Fintype.card F : ℝ) := by
  classical
  unfold totalAngle
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) T.angle]
  rw [Fintype.sum_prod_type]
  simp_rw [T.triangle_angle_sum]
  simp

/-- Discrete Gauss-Bonnet for the triangulated polygonal region.
Here χ is computed from the numbers of cells. -/
theorem defect_sum :
    ∑ v : V, T.defect v =
      2 * ((Fintype.card V : ℝ) - Fintype.card E + Fintype.card F) := by
  classical
  have hcount := T.count_edges
  have hc : 3 * (Fintype.card F : ℝ) + T.boundaryV.card = 2 * Fintype.card E := by
    exact_mod_cast hcount
  unfold defect
  rw [Finset.sum_sub_distrib, T.total_angle_sum]
  have he : ∑ v : V, (if v ∈ T.boundaryV then 1 else 2 : ℝ) =
      2 * (Fintype.card V : ℝ) - T.boundaryV.card := by
    have eq (v : V) : (if v ∈ T.boundaryV then 1 else 2 : ℝ) =
        2 - (if v ∈ T.boundaryV then 1 else 0) := by
      by_cases h : v ∈ T.boundaryV <;> norm_num [h]
    simp_rw [eq]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
    simp [mul_comm]
  rw [he]
  linarith

/-- No geodesic digon (or monogon) in a triangulated disk with
nonpositive interior curvature. Away from the at most two corners,
the boundary has angle ≥ π. At the corners it has strictly positive
angle. The same statement allows reflex corners and singular boundary
vertices. -/
theorem no_geodesic_digon
    (disk : (Fintype.card V : ℝ) - Fintype.card E + Fintype.card F = 1)
    (corners : Finset V) (hc : corners.card ≤ 2)
    (cb : corners ⊆ T.boundaryV)
    (interior : ∀ v ∉ T.boundaryV, 2 ≤ T.totalAngle v)
    (side : ∀ v ∈ T.boundaryV, v ∉ corners → 1 ≤ T.totalAngle v)
    (positive : ∀ v ∈ corners, 0 < T.totalAngle v) : False := by
  classical
  have hsum := T.defect_sum
  rw [disk, mul_one] at hsum
  have bound (v : V) : T.defect v ≤ (if v ∈ corners then 1 else 0 : ℝ) := by
    unfold defect
    by_cases h : v ∈ corners
    · simp [h, cb h]
      linarith [positive v h]
    · by_cases hb : v ∈ T.boundaryV
      · simp [h,hb]
        linarith [side v hb h]
      · simp [h,hb]
        linarith [interior v hb]
  by_cases hn : corners.Nonempty
  · obtain ⟨v,hv⟩ := hn
    have strict : T.defect v < (if v ∈ corners then 1 else 0 : ℝ) := by
      unfold defect
      simp [hv, cb hv]
      linarith [positive v hv]
    have ineq := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
      (fun v _ => bound v) ⟨v,Finset.mem_univ v,strict⟩
    rw [hsum, ← Finset.sum_filter] at ineq
    simp at ineq
    omega
  · have hnil : corners = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have ineq := Finset.sum_le_sum (s := (Finset.univ : Finset V))
      (fun v _ => bound v)
    rw [hsum, hnil] at ineq
    simp at ineq
    norm_num at ineq

/-- The equality side of the same angle identity: a triangulated annulus
with geodesic boundary and nonpositive interior curvature has zero
defect at every vertex. In particular, an interior zero of a
quadratic differential (angle ≥ 3π) is impossible. -/
theorem annulus_defect_zero
    (annulus : (Fintype.card V : ℝ) - Fintype.card E + Fintype.card F = 0)
    (interior : ∀ v ∉ T.boundaryV, 2 ≤ T.totalAngle v)
    (boundary : ∀ v ∈ T.boundaryV, 1 ≤ T.totalAngle v) :
    ∀ v : V, T.defect v = 0 := by
  classical
  have hsum := T.defect_sum
  rw [annulus, mul_zero] at hsum
  have nonpos (v : V) : T.defect v ≤ 0 := by
    unfold defect
    by_cases hb : v ∈ T.boundaryV
    · simp [hb]
      linarith [boundary v hb]
    · simp [hb]
      linarith [interior v hb]
  intro v
  apply le_antisymm (nonpos v)
  by_contra! hn
  have lt := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (g := fun _ => (0:ℝ)) (fun w _ => nonpos w) ⟨v,Finset.mem_univ v,hn⟩
  simp [hsum] at lt

/-- Classical Teichmüller polygon formula with the orders of the
differential written explicitly. Here θ is the ordinary boundary
angle in units of π and k is the order at an interior or boundary
vertex. The natural angle at a boundary zero of order k is
(k+2)θ/2 in these units. -/
theorem teichmuller_polygon_formula (χ : ℝ) (k : V → ℕ) (θ : V → ℝ)
    (euler : (Fintype.card V : ℝ) - Fintype.card E + Fintype.card F = χ)
    (inn : ∀ v ∉ T.boundaryV, T.totalAngle v = (k v : ℝ)+2)
    (bd : ∀ v ∈ T.boundaryV, T.totalAngle v = ((k v : ℝ)+2)*θ v/2) :
    ∑ v ∈ T.boundaryV, (1-((k v : ℝ)+2)*θ v/2) =
      2*χ + ∑ v ∈ Finset.univ \ T.boundaryV, (k v : ℝ) := by
  classical
  have hs := T.defect_sum
  rw [euler] at hs
  have hf := Finset.sum_sdiff (Finset.subset_univ T.boundaryV) (f := T.defect)
  rw [hs] at hf
  have hd : ∀ v ∈ T.boundaryV, T.defect v = 1-((k v : ℝ)+2)*θ v/2 := by
    intro v hv
    simp [defect,hv,bd v hv]
  have hi : ∀ v ∈ Finset.univ \ T.boundaryV, T.defect v = -(k v : ℝ) := by
    intro v hv
    have nv := (Finset.mem_sdiff.mp hv).2
    simp [defect,nv,inn v nv]
  rw [Finset.sum_congr rfl hi, Finset.sum_congr rfl hd, Finset.sum_neg_distrib] at hf
  linarith

end PolygonTriangulation
end RiemannSurface.Flat
