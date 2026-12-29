/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Bigon.BigonRemoval

@[expose] public section
open Surface.Curves
/-! # A bigon chart from five matching cell maps

The reference pair consists of the tent arc with endpoint heights
1/4 and peak 3/4 and the horizontal arc at height 1/2. The five
closed cells are cut out by these arcs in the unit square. We paste
maps of the cells agreeing on their common edges and vertices to
produce the chart needed for empty-bigon removal. Existence of the
individual cell parametrizations is not claimed here.
-/
open Set Function Surface Thurston Topology
open scoped unitInterval
noncomputable section
namespace Surface.Bigon.BigonModel

def tent (x : I) : I :=
  ⟨min (1/4 + (x : ℝ)) (5/4 - (x : ℝ)), by
    constructor
    · exact le_min (by linarith [x.property.1]) (by linarith [x.property.2])
    · rcases le_total (x : ℝ) (1/2) with h | h
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)⟩

def mid : I := ⟨1/2, by constructor <;> norm_num⟩
def west : I := ⟨1/4, by constructor <;> norm_num⟩
def east : I := ⟨3/4, by constructor <;> norm_num⟩

theorem continuous_tent : Continuous tent := by
  apply Continuous.subtype_mk
  exact (continuous_const.add continuous_subtypeVal).min
    (continuous_const.sub continuous_subtypeVal)

theorem tent_interior (x : I) : 0 < (tent x : ℝ) ∧ (tent x : ℝ) < 1 := by
  unfold tent
  dsimp
  constructor
  · exact lt_min (by linarith [x.property.1]) (by linarith [x.property.2])
  · rcases le_total (x : ℝ) (1/2) with h | h
    · exact (min_le_left _ _).trans_lt (by linarith)
    · exact (min_le_right _ _).trans_lt (by linarith)

theorem tent_meets (x : I) : tent x = mid ↔ x = west ∨ x = east := by
  constructor
  · intro h
    have e := congrArg Subtype.val h
    change min (1/4 + (x : ℝ)) (5/4 - (x : ℝ)) = 1/2 at e
    rcases le_total (1/4 + (x : ℝ)) (5/4 - (x : ℝ)) with h | h
    · rw [min_eq_left h] at e
      exact Or.inl (Subtype.ext (show (x : ℝ) = 1/4 by linarith))
    · rw [min_eq_right h] at e
      exact Or.inr (Subtype.ext (show (x : ℝ) = 3/4 by linarith))
  · rintro (rfl|rfl) <;> apply Subtype.ext <;> norm_num [tent, west, east, mid, min_def]

inductive Region
  | lower | upper | middle | left | right

open Region

/-- The regions include all their boundary points. In particular the
two vertices of the middle region occur in four closed cells each. -/
def cell : Region → Set (I × I)
  | lower => {z | z.2 ≤ tent z.1} ∩ {z | z.2 ≤ mid}
  | upper => {z | tent z.1 ≤ z.2} ∩ {z | mid ≤ z.2}
  | middle => {z | z.2 ≤ tent z.1} ∩ {z | mid ≤ z.2}
  | left => {z | tent z.1 ≤ z.2} ∩ {z | z.2 ≤ mid} ∩ {z | z.1 ≤ mid}
  | right => {z | tent z.1 ≤ z.2} ∩ {z | z.2 ≤ mid} ∩ {z | mid ≤ z.1}

theorem closed_cell (i : Region) : IsClosed (cell i) := by
  have ta := continuous_tent.comp (continuous_fst : Continuous (Prod.fst : I × I → I))
  cases i <;> simp only [cell] <;>
    repeat' first | apply IsClosed.inter | apply isClosed_le | exact ta |
      exact continuous_snd | exact continuous_fst | exact continuous_const

theorem cells_cover (z : I × I) : ∃ i, z ∈ cell i := by
  rcases le_total z.2 (tent z.1) with h | h
  · rcases le_total z.2 mid with k | k
    · exact ⟨lower,h,k⟩
    · exact ⟨middle,h,k⟩
  · rcases le_total mid z.2 with k | k
    · exact ⟨upper,h,k⟩
    · rcases le_total z.1 mid with l | l
      · exact ⟨left,⟨h,k⟩,l⟩
      · exact ⟨right,⟨h,k⟩,l⟩

variable {S : Type} [TopologicalSpace S]

private theorem continuous_cells {f : I × I → S} (h : ∀ i, ContinuousOn f (cell i)) :
    Continuous f := by
  have full : cell lower ∪ cell upper ∪ cell middle ∪ cell left ∪ cell right = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨i,hz⟩ := cells_cover z
    cases i <;> simp only [mem_union] <;> tauto
  have pair := (h lower).union_of_isClosed (h upper) (closed_cell _) (closed_cell _)
  have cp := (closed_cell lower).union (closed_cell upper)
  have triple := pair.union_of_isClosed (h middle) cp (closed_cell _)
  have ct := cp.union (closed_cell middle)
  have four := triple.union_of_isClosed (h left) ct (closed_cell _)
  have final := four.union_of_isClosed (h right) (ct.union (closed_cell left)) (closed_cell _)
  rw [full] at final
  exact continuousOn_univ.mp final

/-- The matching condition includes injectivity on each cell. For
different cells it requires exactly the prescribed common edges and
vertices, with identical parametrizations. -/
theorem paste_cells [T2Space S] (φ : ∀ i, ContinuousMap (cell i) S)
    (matchCells : ∀ i j x y, φ i x = φ j y ↔ x.val = y.val) :
    ∃ e : I × I ≃ₜ ↥(⋃ i, range (φ i)), ∀ i (x : cell i), (e x.val).val = φ i x := by
  choose idx useCell using cells_cover
  let f (z : I × I) := φ (idx z) ⟨z,useCell z⟩
  have agrees (i) (x : cell i) : f x.val = φ i x :=
    (matchCells _ i _ x).mpr rfl
  have hf : Continuous f := by
    apply continuous_cells
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    rw [show (cell i).domRestrict f = ⇑(φ i) from funext (agrees i)]
    exact (φ i).continuous
  let A := ⋃ i, range (φ i)
  have mem (z) : f z ∈ A := mem_iUnion.mpr ⟨idx z,⟨⟨z,useCell z⟩,rfl⟩⟩
  let g (z) : A := ⟨f z,mem z⟩
  have bg : Bijective g := by
    constructor
    · intro z w h
      exact (matchCells (idx z) (idx w) ⟨z,useCell z⟩ ⟨w,useCell w⟩).mp
        (congrArg Subtype.val h)
    · rintro ⟨z,hz⟩
      obtain ⟨i,x,rfl⟩ := mem_iUnion.mp hz
      exact ⟨x.val,Subtype.ext (agrees i x)⟩
  let e := Equiv.ofBijective g bg
  have ce : Continuous e := hf.subtype_mk mem
  exact ⟨ce.homeoOfEquivCompactToT2,agrees⟩

end Surface.Bigon.BigonModel

namespace Surface.Bigon
open BigonModel

variable {S : Type} [TopologicalSpace S]

/-- Five marked-free parametrized cells. The chart is not part of the
data. The two curves are specified cell by cell and the outside edge
condition concerns the frontier of the union. -/
structure BigonCells (P C D : Set S) where
  φ : ∀ i, ContinuousMap (cell i) S
  matching : ∀ i j x y, φ i x = φ j y ↔ x.val = y.val
  unmarked : ∀ i x, φ i x ∉ P
  outside : ∀ i x, φ i x ∈ frontier (⋃ j, range (φ j)) →
    x.val.1 = 0 ∨ x.val.1 = 1 ∨ x.val.2 = 0 ∨ x.val.2 = 1
  first : ∀ i x, φ i x ∈ C ↔ x.val.2 = tent x.val.1
  second : ∀ i x, φ i x ∈ D ↔ x.val.2 = mid

namespace BigonCells
variable [T2Space S] {P C D : Set S} (F : BigonCells P C D)

include F in
/-- Glue the five given cells and straighten their two crossing arcs. -/
theorem chart : Nonempty (BigonChart P C D) := by
  obtain ⟨e,he⟩ := paste_cells F.φ F.matching
  refine ⟨{ A := ⋃ i, range (F.φ i)
            e := e
            unmarked := ?_
            edge := ?_
            a := tent
            b := fun _ => mid
            ca := continuous_tent
            cb := continuous_const
            ia := tent_interior
            ib := by intro x; norm_num [mid]
            starts := by norm_num [tent,mid,min_def]
            ends := by norm_num [tent,mid,min_def]
            first := ?_
            second := ?_
            p := west
            q := east
            ordered := by change (1:ℝ)/4 < 3/4; norm_num
            meetings := tent_meets }⟩
  · refine disjoint_left.mpr ?_
    intro z hz
    obtain ⟨i,x,rfl⟩ := mem_iUnion.mp hz
    exact F.unmarked i x
  · intro z hz
    obtain ⟨i,hi⟩ := cells_cover (e.symm z)
    apply F.outside i ⟨e.symm z,hi⟩
    rw [← he]
    simpa only [e.apply_symm_apply] using hz
  · intro x y
    obtain ⟨i,hi⟩ := cells_cover (x,y)
    exact (he i ⟨(x,y),hi⟩).symm ▸ F.first i ⟨(x,y),hi⟩
  · intro x y
    obtain ⟨i,hi⟩ := cells_cover (x,y)
    exact (he i ⟨(x,y),hi⟩).symm ▸ F.second i ⟨(x,y),hi⟩

end BigonCells
end Surface.Bigon
end
