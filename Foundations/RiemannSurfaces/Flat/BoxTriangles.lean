/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.FlatPartition
public import Foundations.RiemannSurfaces.Flat.ConeFan

@[expose] public section
/-! # Dissection of each rectangular cell into two right triangles

We take the diagonal from (a,d) to (b,c). The false face is the
southwest triangle and the true face is the northeast triangle. -/
open Complex Set Filter Topology
noncomputable section
namespace RiemannSurface.Flat.Mesh

def boxDiagonal (a b c d : ℝ) (z : ℂ) : ℝ :=
  (z.re-a)*(d-c) - (b-a)*(d-z.im)

def boxSign (a b c d : ℝ) (i : Bool) (z : ℂ) : ℝ :=
  if i then -boxDiagonal a b c d z else boxDiagonal a b c d z

def boxTriangle (a b c d : ℝ) (i : Bool) : Set ℂ :=
  box a b c d ∩ {z | boxSign a b c d i z < 0}

def boxTriangleClosed (a b c d : ℝ) (i : Bool) : Set ℂ :=
  {z | z.re ∈ Icc a b ∧ z.im ∈ Icc c d ∧ boxSign a b c d i z ≤ 0}

theorem boxSign_continuous (a b c d : ℝ) (i : Bool) :
    Continuous (boxSign a b c d i) := by
  unfold boxSign boxDiagonal
  cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem boxTriangle_open (a b c d : ℝ) (i : Bool) :
    IsOpen (boxTriangle a b c d i) :=
  (box_open _ _ _ _).inter (isOpen_lt (boxSign_continuous a b c d i) continuous_const)

theorem boxTriangle_closed (a b c d : ℝ) (i : Bool) :
    IsClosed (boxTriangleClosed a b c d i) :=
  (isClosed_Icc.preimage continuous_re).inter
    ((isClosed_Icc.preimage continuous_im).inter
      (isClosed_le (boxSign_continuous a b c d i) continuous_const))

theorem boxTriangle_subset (a b c d : ℝ) (i : Bool) :
    boxTriangle a b c d i ⊆ box a b c d := inter_subset_left

theorem boxTriangle_disjoint (a b c d : ℝ) :
    Disjoint (boxTriangle a b c d false) (boxTriangle a b c d true) := by
  apply Set.disjoint_left.mpr
  intro z h g
  have p : boxDiagonal a b c d z < 0 := h.2
  have q : -boxDiagonal a b c d z < 0 := g.2
  linarith

theorem boxTriangle_pairwise (a b c d : ℝ) :
    Pairwise (fun i j => Disjoint (boxTriangle a b c d i) (boxTriangle a b c d j)) := by
  intro i j h
  cases i <;> cases j
  · exact (h rfl).elim
  · exact boxTriangle_disjoint _ _ _ _
  · exact (boxTriangle_disjoint _ _ _ _).symm
  · exact (h rfl).elim

variable {a b c d : ℝ}

/-- Strict interior points have barycentric coordinates (1/2,1/4,1/4)
with the right-angle vertex first. -/
theorem boxTriangle_nonempty (ab : a < b) (cd : c < d) (i : Bool) :
    (boxTriangle a b c d i).Nonempty := by
  have area := mul_pos (sub_pos.mpr ab) (sub_pos.mpr cd)
  cases i
  · refine ⟨⟨(3*a+b)/4,(3*c+d)/4⟩,⟨?_,?_,?_,?_⟩,?_⟩
    all_goals (simp [boxSign,boxDiagonal]; nlinarith)
  · refine ⟨⟨(a+3*b)/4,(c+3*d)/4⟩,⟨?_,?_,?_,?_⟩,?_⟩
    all_goals (simp [boxSign,boxDiagonal]; nlinarith)

private theorem open_bound {u v x y s t : ℝ} (up : 0 < u) (vp : 0 < v) (sum : u+v=1)
    (hx : x ∈ Icc s t) (hy : y ∈ Ioo s t) : u*x+v*y ∈ Ioo s t := by
  constructor
  · calc s = u*s+v*s := by rw [← add_mul,sum,one_mul]
         _ < u*x+v*y := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.1 up.le)
           (mul_lt_mul_of_pos_left hy.1 vp)
  · calc u*x+v*y < u*t+v*t := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.2 up.le)
           (mul_lt_mul_of_pos_left hy.2 vp)
         _ = t := by rw [← add_mul,sum,one_mul]

theorem boxSign_affine (a b c d : ℝ) (i : Bool) (z w : ℂ)
    {u v : ℝ} (sum : u+v = 1) :
    boxSign a b c d i (u • z + v • w) =
      u*boxSign a b c d i z + v*boxSign a b c d i w := by
  have h : v = 1-u := by linarith
  cases i <;> simp [boxSign,boxDiagonal,real_smul,h] <;> ring

theorem boxTriangle_segment (i : Bool) {z w : ℂ}
    (hz : z ∈ boxTriangleClosed a b c d i) (hw : w ∈ boxTriangle a b c d i) :
    openSegment ℝ z w ⊆ boxTriangle a b c d i := by
  rintro _ ⟨u,v,up,vp,sum,rfl⟩
  have x := open_bound up vp sum hz.1 (show w.re ∈ Ioo a b from ⟨hw.1.1,hw.1.2.1⟩)
  have y := open_bound up vp sum hz.2.1 (show w.im ∈ Ioo c d from hw.1.2.2)
  refine ⟨?_,?_⟩
  · change a < (u • z + v • w).re ∧ (u • z + v • w).re < b ∧
      c < (u • z + v • w).im ∧ (u • z + v • w).im < d
    simp only [add_re,add_im,real_smul,mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero]
    exact ⟨x.1,x.2,y⟩
  · change boxSign a b c d i (u • z + v • w) < 0
    rw [boxSign_affine _ _ _ _ _ _ _ sum]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos up.le hz.2.2)
      (mul_neg_of_pos_of_neg vp hw.2)

theorem boxTriangle_closure (ab : a < b) (cd : c < d) (i : Bool) :
    closure (boxTriangle a b c d i) = boxTriangleClosed a b c d i := by
  refine Subset.antisymm (closure_minimal ?_ (boxTriangle_closed _ _ _ _ _)) ?_
  · intro z hz
    exact ⟨⟨hz.1.1.le,hz.1.2.1.le⟩,⟨hz.1.2.2.1.le,hz.1.2.2.2.le⟩,
      (show boxSign a b c d i z < 0 from hz.2).le⟩
  · obtain ⟨w,hw⟩ := boxTriangle_nonempty ab cd i
    intro z hz
    exact closure_mono (boxTriangle_segment i hz hw)
      (segment_subset_closure_openSegment (left_mem_segment ..))

theorem boxTriangle_cover (ab : a < b) (cd : c < d) :
    (⋃ i : Bool, closure (boxTriangle a b c d i)) = closure (box a b c d) := by
  refine Subset.antisymm (iUnion_subset (fun i => closure_mono (boxTriangle_subset _ _ _ _ i))) ?_
  intro z hz
  rw [box_closure ab cd] at hz
  change z.re ∈ Icc a b ∧ z.im ∈ Icc c d at hz
  rcases le_total (boxDiagonal a b c d z) 0 with h|h
  · apply mem_iUnion.mpr
    exact ⟨false,by rw [boxTriangle_closure ab cd]; exact ⟨hz.1,hz.2,h⟩⟩
  · apply mem_iUnion.mpr
    exact ⟨true,by rw [boxTriangle_closure ab cd]; exact ⟨hz.1,hz.2,neg_nonpos.mpr h⟩⟩

theorem boxTriangle_common_edge (ab : a < b) (cd : c < d) :
    closure (boxTriangle a b c d false) ∩ closure (boxTriangle a b c d true) =
      {z : ℂ | z.re ∈ Icc a b ∧ z.im ∈ Icc c d ∧ (z.re-a)*(d-c) = (b-a)*(d-z.im)} := by
  rw [boxTriangle_closure ab cd,boxTriangle_closure ab cd]
  ext z
  simp only [boxTriangleClosed,mem_inter_iff,mem_ofPred_eq,boxSign,Bool.false_eq_true,
    ite_false,ite_true,neg_nonpos,boxDiagonal,sub_nonpos,sub_nonneg]
  constructor
  · rintro ⟨⟨u,v,h⟩,⟨_,_,k⟩⟩
    exact ⟨u,v,le_antisymm h k⟩
  · rintro ⟨u,v,h⟩
    exact ⟨⟨u,v,h.le⟩,⟨u,v,h.ge⟩⟩

theorem boxTriangle_dense (ab : a < b) (cd : c < d) :
    closure (⋃ i : Bool, boxTriangle a b c d i) = closure (box a b c d) := by
  rw [closure_iUnion_of_finite,boxTriangle_cover ab cd]


theorem boxTriangle_interior (ab : a < b) (cd : c < d) (i : Bool) :
    interior (boxTriangleClosed a b c d i) = boxTriangle a b c d i := by
  refine Subset.antisymm ?_ (interior_maximal (by rw [← boxTriangle_closure ab cd]; exact subset_closure)
    (boxTriangle_open _ _ _ _ _))
  intro z hz
  have ins : z ∈ interior (closure (box a b c d)) := by
    rw [← boxTriangle_closure ab cd] at hz
    exact interior_mono (closure_mono (boxTriangle_subset _ _ _ _ i)) hz
  rw [box_closure ab cd] at ins
  change z ∈ interior (equivRealProdCLM.toHomeomorph ⁻¹' (Icc a b ×ˢ Icc c d)) at ins
  rw [← equivRealProdCLM.toHomeomorph.preimage_interior,interior_prod_eq,interior_Icc,interior_Icc] at ins
  have boxmem : z ∈ box a b c d := by rw [box_prod]; exact ins
  have h := (interior_subset hz).2.2
  refine ⟨boxmem,lt_of_le_of_ne h ?_⟩
  intro he
  have hother : z ∈ closure (boxTriangle a b c d (!i)) := by
    rw [boxTriangle_closure ab cd]
    refine ⟨(interior_subset hz).1,(interior_subset hz).2.1,?_⟩
    cases i <;> simp [boxSign] at he ⊢ <;> linarith
  obtain ⟨w,hw,ho⟩ := mem_closure_iff_nhds.mp hother _ (mem_interior_iff_mem_nhds.mp hz)
  have h₁ := hw.2.2
  have h₂ : boxSign a b c d (!i) w < 0 := ho.2
  cases i <;> simp [boxSign] at h₁ h₂ <;> linarith

theorem boxTriangle_compact (ab : a < b) (cd : c < d) (i : Bool) :
    IsCompact (closure (boxTriangle a b c d i)) :=
  (box_compact ab cd).of_isClosed_subset isClosed_closure
    (closure_mono (boxTriangle_subset _ _ _ _ _))

theorem square_triangle_cover {r : ℝ} (hr : 0 < r) :
    (⋃ i : Bool, closure (boxTriangle 0 r 0 r i)) = ConeFan.square r := by
  rw [boxTriangle_cover hr hr,box_closure hr hr]
  rfl


/-- The corner opposite the cut diagonal. -/
def boxCorner (a b c d : ℝ) (i : Bool) : ℂ :=
  if i then ⟨b,d⟩ else ⟨a,c⟩

theorem boxTriangle_corners (ab : a < b) (cd : c < d) (i : Bool) :
    (⟨a,d⟩ : ℂ) ∈ boxTriangleClosed a b c d i ∧
    (⟨b,c⟩ : ℂ) ∈ boxTriangleClosed a b c d i ∧
    boxCorner a b c d i ∈ boxTriangleClosed a b c d i := by
  cases i <;> simp [boxTriangleClosed,boxCorner,boxSign,boxDiagonal,ab.le,cd.le]
    <;> nlinarith [mul_pos (sub_pos.mpr ab) (sub_pos.mpr cd)]

theorem boxTriangle_right_angle (a b c d : ℝ) (i : Bool) :
    EuclideanGeometry.angle (⟨a,d⟩ : ℂ) (boxCorner a b c d i) (⟨b,c⟩ : ℂ) = Real.pi/2 := by
  rw [EuclideanGeometry.angle,← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  cases i <;> simp [Complex.inner,boxCorner]

end RiemannSurface.Flat.Mesh
