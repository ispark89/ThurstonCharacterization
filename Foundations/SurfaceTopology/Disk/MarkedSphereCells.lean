/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.MarkedDiskCover
public import Foundations.TeichmullerSpaces.FiniteMove
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section
open Set Function Surface Thurston Thurston.Sphere Topology Metric
open scoped OnePoint Thurston.Sphere
noncomputable section
namespace Surface.Disk

/-- Two hemispherical disks give an actual cellular decomposition of the
sphere. Their intersection is their common boundary. -/
theorem sphere_two_cells :
    ∃ D : Bool → IsotopyCell Y,
      (∀ z : Y, ∃ i, z ∈ (D i).A) ∧
      (∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A) ∧
      ∀ z : Circle, ∀ i, (z.val : Y) ∈ frontier (D i).A := by
  have subS : (UnitDisk : Set ℂ) ⊆ south.target := by
    intro z _
    exact south.map_source (show (z:Y) ∈ south.source from by
      rw [south_source]; exact OnePoint.coe_ne_infty _)
  obtain ⟨A,ea,fa,ia⟩ := chart_isotopyCell south subS
  obtain ⟨B,eb,fb,ib⟩ := chart_isotopyCell north (subset_univ _)
  have inA (z : ℂ) : (z : Y) ∈ A.A ↔ ‖z‖ ≤ 1 := by
    rw [ea]
    constructor
    · rintro ⟨w,hw,e⟩
      exact OnePoint.coe_injective e ▸ mem_closedBall_zero_iff.mp hw
    · intro h
      exact ⟨z,mem_closedBall_zero_iff.mpr h,rfl⟩
  have notA : (∞:Y) ∉ A.A := by
    rw [ea]
    rintro ⟨z,_,eq⟩
    exact OnePoint.coe_ne_infty z eq
  have inB (z : ℂ) : (z : Y) ∈ B.A ↔ 1 ≤ ‖z‖ := by
    rw [eb]
    constructor
    · rintro ⟨w,hw,e⟩
      have nz : z ≠ 0 := by
        intro h
        exact (north.map_target (mem_univ w)) (by rw [e,h]; exact mem_singleton _)
      have inv : north (z:Y) = w := by rw [← e,north.right_inv (mem_univ _)]
      rw [north_coe] at inv
      have b := mem_closedBall_zero_iff.mp hw
      rw [← inv,norm_inv,inv_le_one₀ (norm_pos_iff.mpr nz)] at b
      exact b
    · intro h
      have nz : z ≠ 0 := by intro e; simp [e] at h; linarith
      refine ⟨z⁻¹,mem_closedBall_zero_iff.mpr ?_,?_⟩
      · rw [norm_inv,inv_le_one₀ (norm_pos_iff.mpr nz)]; exact h
      · change fromNorth z⁻¹ = (z:Y)
        simp [fromNorth,nz]
  have infB : (∞:Y) ∈ B.A := by
    rw [eb]
    exact ⟨0,Metric.mem_closedBall_self zero_le_one,north_symm_zero⟩
  have onA (z : Circle) : (z.val:Y) ∈ frontier A.A := by
    let w : UnitDisk := ⟨z.val,Metric.sphere_subset_closedBall z.property⟩
    have e := (A.boundary w).mpr (Circle.norm_coe z)
    rwa [fa w,south_symm] at e
  have onB (z : Circle) : (z.val:Y) ∈ frontier B.A := by
    have nz : z.val ≠ 0 := by
      intro e
      have norm := Circle.norm_coe z
      rw [e,norm_zero] at norm
      exact zero_ne_one norm
    let w : UnitDisk := ⟨z.val⁻¹,mem_closedBall_zero_iff.mpr (by
      rw [norm_inv,Circle.norm_coe,inv_one])⟩
    have e := (B.boundary w).mpr (by change ‖z.val⁻¹‖ = 1; rw [norm_inv,Circle.norm_coe,inv_one])
    rw [fb w] at e
    change fromNorth z.val⁻¹ ∈ frontier B.A at e
    simpa [fromNorth,nz] using e
  let D : Bool → IsotopyCell Y := fun i => if i then B else A
  refine ⟨D,?_,?_,?_⟩
  · intro z
    induction z using OnePoint.rec with
    | infty => exact ⟨true,infB⟩
    | coe z =>
      rcases le_total ‖z‖ 1 with hz|hz
      · exact ⟨false,(inA z).mpr hz⟩
      · exact ⟨true,(inB z).mpr hz⟩
  · intro i j ne z hz
    cases i <;> cases j <;> try contradiction
    all_goals
      induction z using OnePoint.rec with
      | infty => exact (notA (by first | exact hz.1 | exact hz.2)).elim
      | coe z =>
        have hn : ‖z‖ = 1 := by
          first | exact le_antisymm ((inA z).mp hz.1) ((inB z).mp hz.2)
                | exact le_antisymm ((inA z).mp hz.2) ((inB z).mp hz.1)
        let w : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr hn⟩
        first | exact ⟨onA w,onB w⟩ | exact ⟨onB w,onA w⟩
  · intro z i
    cases i
    · exact onA z
    · exact onB z

variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- Pull a cellular disk back along a homeomorphism. -/
def IsotopyCell.pull (D : IsotopyCell Y) (h : S ≃ₜ Y) : IsotopyCell S where
  A := h.symm '' D.A
  e := D.e.trans (h.symm.image D.A)
  boundary := fun z => by
    change h.symm (D.e z).val ∈ frontier (h.symm '' D.A) ↔ _
    rw [← h.symm.image_frontier,h.symm.injective.mem_set_image]
    exact D.boundary z

omit [T2Space S] in
/-- Any finite marked genus-zero surface (specified by a sphere
homeomorphism) has a two-cell decomposition with every marked point on
the common boundary. The finite matching theorem moves the prescribed
finite set onto the equator before pulling back the cells. -/
theorem marked_sphere_cell_decomposition {P : Set S} (fin : P.Finite)
    (sphere : Nonempty (S ≃ₜ Y)) :
    ∃ D : Bool → IsotopyCell S,
      (∀ x : S, ∃ i, x ∈ (D i).A) ∧
      (∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A) ∧
      ∀ i, P ⊆ frontier (D i).A := by
  classical
  let := fin.fintype
  let h := sphere.some
  let e := Fintype.equivFin P
  let t (i : P) : ℝ := ((e i).val : ℝ) / (Fintype.card P + 1)
  have tn (i : P) : t i ∈ Icc (0:ℝ) 1 := by
    have cp : 0 < (Fintype.card P : ℝ) + 1 := by positivity
    refine ⟨div_nonneg (by positivity) cp.le, (div_le_one cp).mpr ?_⟩
    have lt : ((e i).val : ℝ) < Fintype.card P := by exact_mod_cast (e i).isLt
    linarith
  have ti : Injective t := by
    intro i j eq
    apply e.injective
    apply Fin.ext
    exact_mod_cast (div_left_inj₀ (show (Fintype.card P : ℝ) + 1 ≠ 0 by positivity)).mp eq
  let v (i : P) : Y := ((Circle.exp (Real.pi * t i)).val : Y)
  have vi : Injective v := by
    intro i j eq
    apply ti
    apply (mul_left_cancel₀ Real.pi_ne_zero)
    have tm (k : P) : Real.pi * t k ∈ Icc (0:ℝ) Real.pi :=
      ⟨mul_nonneg Real.pi_pos.le (tn k).1,mul_le_of_le_one_right Real.pi_pos.le (tn k).2⟩
    apply Circle.exp_injOn_Icc (by linarith [Real.pi_pos]) (tm i) (tm j)
    exact Subtype.ext (OnePoint.coe_injective eq)
  obtain ⟨k,_,place⟩ := positive_matching (fun i : P => h i.val) v
    (h.injective.comp Subtype.val_injective) vi
  let f := h.trans k
  obtain ⟨C,cover,overlap,bd⟩ := sphere_two_cells
  let D (i : Bool) := (C i).pull f
  have me (x : S) (i : Bool) : x ∈ (D i).A ↔ f x ∈ (C i).A := by
    change x ∈ f.symm '' (C i).A ↔ _
    rw [Homeomorph.image_symm]
    rfl
  have fr (x : S) (i : Bool) : x ∈ frontier (D i).A ↔ f x ∈ frontier (C i).A := by
    change x ∈ frontier (f.symm '' (C i).A) ↔ _
    rw [← f.symm.image_frontier,Homeomorph.image_symm]
    rfl
  refine ⟨D,?_,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := cover (f x)
    exact ⟨i,(me x i).mpr hi⟩
  · rintro i j ne x ⟨hi,hj⟩
    have b := overlap i j ne ⟨(me x i).mp hi,(me x j).mp hj⟩
    exact ⟨(fr x i).mpr b.1,(fr x j).mpr b.2⟩
  · intro i x hx
    apply (fr x i).mpr
    change k (h x) ∈ _
    rw [show k (h x) = v ⟨x,hx⟩ from place ⟨x,hx⟩]
    exact bd (Circle.exp (Real.pi * t ⟨x,hx⟩)) i

end Surface.Disk
end
