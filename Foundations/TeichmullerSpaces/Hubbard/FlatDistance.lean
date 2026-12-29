/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.ConeDistance

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat Teichmuller.Extremal
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {D : Set ℂ} {f : ℂ → X}
  {p : X}

/-- Dual distance from bounded test functions. Its unit cutoff is immaterial
for the resulting lengths, since sufficiently short chords are realized. -/
def flatDist (q : QuadraticDifferential P) (K : ℝ) (x y : X) : ℝ :=
  ⨆ φ : FlatTest q K, dist (φ.val x) (φ.val y)

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem test_le_flatDist (φ : FlatTest q K) (x y : X) :
    dist (φ.val x) (φ.val y) ≤ flatDist q K x y := by
  apply le_ciSup _ φ
  refine ⟨1,?_⟩
  rintro _ ⟨ψ,rfl⟩
  change dist (ψ.val x) (ψ.val y) ≤ 1
  rw [Real.dist_eq,abs_le]
  obtain ⟨x₀,x₁⟩ := ψ.range x
  obtain ⟨y₀,y₁⟩ := ψ.range y
  constructor <;> linarith

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem flatDist_chord (K : ℝ) (op : IsOpen D) (nf : NaturalDevelopment q D f)
    (u v : ℂ) (seg : segment ℝ u v ⊆ D) :
    flatDist q K (f u) (f v) ≤ ‖stretch 1 (1/K) (v-u)‖ :=
  ciSup_le (fun φ : FlatTest q K => φ.chord op nf u v seg)

variable [CompactSpace X] [ConnectedSpace X]

theorem flatDist_topology (nz : ∃ x, x ∉ q.zeroLocus) (pos : 0 < K) (S : Set X) :
    IsOpen S ↔ ∀ x ∈ S, ∃ ε > 0, ∀ y, flatDist q K x y < ε → y ∈ S := by
  constructor
  · intro o x hx
    obtain ⟨B⟩ := coneCoordinate_of_nonzero nz x
    obtain ⟨φ,ph,ne⟩ := cone_bump B pos o hx
    refine ⟨φ.val x,ph,?_⟩
    intro y h
    by_contra out
    have l := (test_le_flatDist φ x y).trans_lt h
    simp [ne y out,abs_of_pos ph] at l
  intro h
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨ε,ep,b⟩ := h x hx
  obtain ⟨B⟩ := coneCoordinate_of_nonzero nz x
  have c := (coneRadius_cont B).continuousAt (B.surfaceDomain_open.mem_nhds B.surfaceDomain_mem)
  have ct : ContinuousAt (fun y => (‖stretch 1 (1/K)‖+1) * coneRadius B y) x :=
    continuousAt_const.mul c
  filter_upwards [cone_test_bound nz B K,ct (gt_mem_nhds (by simpa [coneRadius_zero] using ep))] with y u v
  exact b y ((ciSup_le u).trans_lt v)

@[instance_reducible]
def flatMetric (nz : ∃ x, x ∉ q.zeroLocus) (pos : 0 < K) : MetricSpace X :=
  MetricSpace.ofDistTopology (flatDist q K)
    (by intro x; simp [flatDist])
    (by intro x y; unfold flatDist; exact iSup_congr fun _ => dist_comm _ _)
    (by
      intro x y z
      exact ciSup_le fun φ : FlatTest q K =>
        (dist_triangle _ (φ.val y) _).trans
          (add_le_add (test_le_flatDist φ x y) (test_le_flatDist φ y z)))
    (flatDist_topology nz pos)
    (by
      intro x y e
      by_contra bad
      obtain ⟨r,rp,b⟩ := (flatDist_topology nz pos {y}ᶜ).mp isClosed_singleton.isOpen_compl x bad
      exact b y (e.trans_lt rp) rfl)

def canonicalModel (nz : ∃ x, x ∉ q.zeroLocus) (pos : 0 < K) : FlatModel q K where
  space := X
  metric := flatMetric nz pos
  e := Homeomorph.refl X
  chord := fun op nf u v h => flatDist_chord K op nf u v h

theorem flat_distance (nz : ∃ x, x ∉ q.zeroLocus) (pos : 0 < K) :
    Nonempty (FlatModel q K) := ⟨canonicalModel nz pos⟩

end Teichmuller.Hubbard
