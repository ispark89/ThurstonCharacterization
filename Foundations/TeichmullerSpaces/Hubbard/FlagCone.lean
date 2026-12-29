/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FlatIsometry

@[expose] public section
open Set
noncomputable section
namespace Teichmuller.Hubbard

/-- The union of nonnegative coordinate orthants with pairwise compatible
positive coordinates. A related pair of axes cannot both be positive. -/
@[ext] structure FlagCone {ι : Type} (R : ι → ι → Prop) where
  val : ι → ℝ
  nonneg : ∀ i, 0 ≤ val i
  flag : ∀ i j, R i j → val i = 0 ∨ val j = 0

namespace FlagCone
variable {ι : Type} [Fintype ι] {R : ι → ι → Prop} (x y : FlagCone R)

def entries (i : ι) :=
  insert (x.val i) ((fun j => x.val i - x.val j) '' {j | R i j ∨ R j i})

/-- Subtract the largest incompatible coordinate. Use the symmetric closure
of the relation so the construction also handles oriented input edges. -/
def signed (i : ι) : ℝ := sInf (x.entries i)

private theorem entries_bdd (i : ι) : BddBelow (x.entries i) :=
  (((Set.toFinite _).image _).insert _).bddBelow

theorem signed_le (i : ι) : x.signed i ≤ x.val i :=
  csInf_le (x.entries_bdd i) (mem_insert _ _)

theorem signed_le_sub (i j : ι) (h : R i j ∨ R j i) :
    x.signed i ≤ x.val i - x.val j :=
  csInf_le (x.entries_bdd i) (Or.inr ⟨j,h,rfl⟩)

omit [Fintype ι] in
theorem le_signed {i : ι} {a : ℝ} (hi : a ≤ x.val i)
    (h : ∀ j, R i j ∨ R j i → a ≤ x.val i - x.val j) : a ≤ x.signed i := by
  refine le_csInf ⟨_,mem_insert _ _⟩ ?_
  rintro _ (rfl|⟨j,hj,rfl⟩)
  · exact hi
  exact h j hj

theorem signed_add_nonpos (i j : ι) (h : R i j) : x.signed i + x.signed j ≤ 0 := by
  linarith [x.signed_le_sub i j (Or.inl h),x.signed_le_sub j i (Or.inr h)]

theorem signed_of_compatible (i : ι) (h : ∀ j, R i j ∨ R j i → x.val j = 0) :
    x.signed i = x.val i := by
  refine le_antisymm (x.signed_le i) (x.le_signed le_rfl ?_)
  intro j hj; rw [h j hj,sub_zero]

theorem signed_of_pos (i : ι) (h : 0 < x.val i) : x.signed i = x.val i := by
  apply x.signed_of_compatible
  rintro j (m|m)
  · exact (x.flag i j m).resolve_left h.ne'
  exact (x.flag j i m).resolve_right h.ne'

theorem recover (i : ι) : max 0 (x.signed i) = x.val i := by
  rcases (x.nonneg i).eq_or_lt with e|e
  · exact le_antisymm (max_le (x.nonneg i) (x.signed_le i)) (e.symm ▸ le_max_left _ _)
  rw [x.signed_of_pos i e,max_eq_right e.le]

theorem injective_signed : Function.Injective (signed (R := R)) := by
  intro a b h
  apply FlagCone.ext
  funext i
  rw [← a.recover i,← b.recover i,h]

instance : MetricSpace (FlagCone R) := MetricSpace.induced signed injective_signed inferInstance

theorem dist_le_signed {D : ℝ} (hp : 0 ≤ D) :
    dist x y ≤ D ↔ ∀ i, |x.signed i - y.signed i| ≤ D := by
  change dist x.signed y.signed ≤ D ↔ _
  simp only [dist_pi_le_iff hp,Real.dist_eq]

theorem signed_dist (i : ι) : |x.signed i - y.signed i| ≤ dist x y :=
  (x.dist_le_signed y dist_nonneg).mp le_rfl i

private theorem max_sub (a b D : ℝ) (hp : 0 ≤ D) (h : a-b ≤ D) :
    max 0 a - max 0 b ≤ D := by
  rw [sub_le_iff_le_add]
  exact max_le (add_nonneg hp (le_max_left _ _))
    ((sub_le_iff_le_add.mp h).trans (add_le_add_right (le_max_right _ _) _))


theorem val_dist (i : ι) : |x.val i - y.val i| ≤ dist x y := by
  rw [← x.recover i,← y.recover i,abs_sub_le_iff]
  have h := abs_sub_le_iff.mp (x.signed_dist y i)
  exact ⟨max_sub _ _ _ dist_nonneg h.1,max_sub _ _ _ dist_nonneg h.2⟩

theorem cross_dist {i j : ι} (h : R i j ∨ R j i)
    (hi : 0 < x.val i) (hj : 0 < y.val j) : x.val i + y.val j ≤ dist x y := by
  have m := (abs_sub_le_iff.mp (x.signed_dist y i)).1
  have n : y.signed i + y.signed j ≤ 0 := h.elim (y.signed_add_nonpos i j)
    (fun a => by rw [add_comm]; exact y.signed_add_nonpos j i a)
  rw [x.signed_of_pos _ hi] at m
  rw [y.signed_of_pos _ hj] at n
  linarith

private theorem signed_lower {D : ℝ}
    (a : ∀ i, |x.val i-y.val i| ≤ D)
    (b : ∀ i j, R i j ∨ R j i → 0 < x.val i → 0 < y.val j → x.val i + y.val j ≤ D)
    (i : ι) : x.signed i - y.signed i ≤ D := by
  apply sub_le_comm.mp
  refine y.le_signed (by linarith [x.signed_le i,(abs_sub_le_iff.mp (a i)).1]) ?_
  intro j h
  rcases (y.nonneg j).eq_or_lt with hy|hy
  · linarith [x.signed_le i,(abs_sub_le_iff.mp (a i)).1]
  rcases (x.nonneg i).eq_or_lt with hx|hx
  · linarith [x.signed_le_sub i j h,(abs_sub_le_iff.mp (a j)).2,y.nonneg i]
  linarith [x.signed_le i,b i j h hx hy,y.nonneg i]

theorem dist_le_iff {D : ℝ} (hp : 0 ≤ D) :
    dist x y ≤ D ↔ (∀ i, |x.val i-y.val i| ≤ D) ∧
      (∀ i j, R i j ∨ R j i → 0 < x.val i → 0 < y.val j → x.val i + y.val j ≤ D) := by
  refine ⟨fun h => ⟨fun i => (x.val_dist y i).trans h,
    fun _ _ m a b => (x.cross_dist y m a b).trans h⟩,?_⟩
  rintro ⟨a,b⟩
  apply (x.dist_le_signed y hp).mpr
  intro i
  rw [abs_sub_le_iff]
  exact ⟨x.signed_lower y a b i,y.signed_lower x
    (fun j => by rw [abs_sub_comm]; exact a j)
    (fun j k h hy hx => by rw [add_comm]; exact b k j h.symm hx hy) i⟩

/-- The positive part of a system of coordinates satisfying the linear
incompatibility inequalities. -/
def project (a : ι → ℝ) (good : ∀ i j, R i j → a i + a j ≤ 0) : FlagCone R where
  val i := max 0 (a i)
  nonneg _ := le_max_left _ _
  flag i j h := by
    by_cases hi : a i ≤ 0
    · exact Or.inl (max_eq_left hi)
    exact Or.inr (max_eq_left (by linarith [good i j h]))

theorem project_le {a b : ι → ℝ} (ha : ∀ i j, R i j → a i + a j ≤ 0)
    (hb : ∀ i j, R i j → b i + b j ≤ 0) {D : ℝ} (hp : 0 ≤ D)
    (h : ∀ i, |a i - b i| ≤ D) : dist (project a ha) (project b hb) ≤ D := by
  apply (dist_le_iff _ _ hp).mpr
  constructor
  · intro i
    exact abs_sub_le_iff.mpr ⟨max_sub _ _ _ hp (abs_sub_le_iff.mp (h i)).1,
      max_sub _ _ _ hp (abs_sub_le_iff.mp (h i)).2⟩
  intro i j r hi hj
  change 0 < max 0 (a i) at hi
  change 0 < max 0 (b j) at hj
  change max 0 (a i) + max 0 (b j) ≤ D
  rw [max_eq_right (by exact le_of_lt (by simpa using hi) : 0 ≤ a i),
    max_eq_right (by exact le_of_lt (by simpa using hj) : 0 ≤ b j)]
  rcases r with r|r
  · linarith [hb i j r,(abs_sub_le_iff.mp (h i)).1]
  linarith [hb j i r,(abs_sub_le_iff.mp (h i)).1]

def mid : FlagCone R :=
  project (fun i => (x.signed i + y.signed i) / 2)
    (fun i j h => by linarith [x.signed_add_nonpos i j h,y.signed_add_nonpos i j h])

theorem mid_val (i : ι) : (mid x y).val i = max 0 ((x.signed i + y.signed i) / 2) := rfl

@[simp] theorem mid_self : mid x x = x := by
  ext i
  rw [mid_val,add_self_div_two,x.recover]

theorem mid_comm : mid x y = mid y x := by
  ext i; simp only [mid_val,add_comm]

theorem mid_dist_le (z w : FlagCone R) :
    dist (mid x y) (mid z w) ≤ (dist x z + dist y w) / 2 := by
  refine project_le _ _ (by positivity) ?_
  intro i
  obtain ⟨a,b⟩ := abs_sub_le_iff.mp (x.signed_dist z i)
  obtain ⟨c,d⟩ := abs_sub_le_iff.mp (y.signed_dist w i)
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem mid_dist_left (z : FlagCone R) :
    dist (mid x y) (mid x z) ≤ dist y z / 2 := by simpa using mid_dist_le x y x z

theorem mid_dist_right (z : FlagCone R) :
    dist (mid x z) (mid y z) ≤ dist x y / 2 := by simpa using mid_dist_le x z y z

@[simp] theorem dist_mid_left : dist x (mid x y) = dist x y / 2 := by
  have a := mid_dist_left x x y
  have b := mid_dist_right x y y
  rw [mid_self] at a b
  linarith [dist_triangle x (mid x y) y]

@[simp] theorem dist_mid_right : dist (mid x y) y = dist x y / 2 := by
  rw [mid_comm,dist_comm,dist_mid_left,dist_comm]

theorem continuous_mid : Continuous (fun p : FlagCone R × FlagCone R => mid p.1 p.2) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul ?_)
  rintro ⟨x,y⟩ ⟨z,w⟩
  simp only [Prod.dist_eq,NNReal.coe_one,one_mul]
  apply (mid_dist_le x y z w).trans
  linarith [le_max_left (dist x z) (dist y w),le_max_right (dist x z) (dist y w)]

theorem mid_zero (i : ι) (hx : x.val i = 0) (hy : y.val i = 0) : (mid x y).val i = 0 := by
  rw [mid_val]
  exact max_eq_left (by linarith [x.signed_le i,y.signed_le i])
end FlagCone
end Teichmuller.Hubbard
