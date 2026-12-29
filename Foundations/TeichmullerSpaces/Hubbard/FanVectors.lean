/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FanRays
public import Foundations.TeichmullerSpaces.Hubbard.FlagCone

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat RiemannSurface.Flat.ConeFan
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
namespace Fan

abbrev Axis (m : ℕ) := Fin (2*(m+2))
variable {m : ℕ} {K : ℝ}
def conflict (i j : Axis m) : Prop := i ≠ j ∧ i+1 ≠ j ∧ j+1 ≠ i
abbrev Model (m : ℕ) := FlagCone (conflict (m := m))

theorem next_ne (j : Axis m) : j+1 ≠ j := by
  simp [Axis]

theorem two_ne (j : Axis m) : j+1+1 ≠ j := by
  intro e
  have h := add_left_cancel (show j+(1+1) = j+0 by rw [← add_assoc,e,add_zero])
  have a : (1 : Axis m).val = 1 := by simp; exact Nat.mod_eq_of_lt (by omega)
  have b : (1+1 : Axis m).val = 2 := by rw [Fin.val_add,a]; exact Nat.mod_eq_of_lt (by omega)
  rw [h] at b; contradiction

theorem ok {i j k : Axis m} (a : i = k ∨ i = k+1) (b : j = k ∨ j = k+1) :
    ¬ conflict i j := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp [conflict]

def weight (K : ℝ) (i : Axis m) : ℝ := if Even i.val then 1 else 1/K
theorem weight_pos (kp : 0 < K) (i : Axis m) : 0 < weight K i := by
  unfold weight; split <;> positivity

def vector (i : Axis m) (u v : ℝ) : Model m where
  val j := if j = i then max 0 u else if j = i+1 then max 0 v else 0
  nonneg j := by split_ifs <;> simp
  flag j k h := by
    by_cases a : j = i ∨ j = i+1
    · have b := mt (ok a) (not_not.mpr h)
      exact Or.inr (by simp [not_or.mp b |>.1,not_or.mp b |>.2])
    exact Or.inl (by simp [not_or.mp a |>.1,not_or.mp a |>.2])

theorem vector_support {i j : Axis m} {u v : ℝ} (h : 0 < (vector i u v).val j) :
    j = i ∨ j = i+1 := by
  by_contra n
  simp [vector,(not_or.mp n).1,(not_or.mp n).2] at h

theorem vector_dist (i : Axis m) (u v a b : ℝ) :
    dist (vector i u v) (vector i a b) ≤
      max (dist (max 0 u) (max 0 a)) (dist (max 0 v) (max 0 b)) := by
  have n := dist_nonneg.trans (le_max_left (dist (max 0 u) (max 0 a)) (dist (max 0 v) (max 0 b)))
  apply (FlagCone.dist_le_iff _ _ n).mpr
  constructor
  · intro j
    simp only [vector,← Real.dist_eq]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
    simp
  intro j k h jpos kpos
  have x := vector_support jpos
  have y := vector_support kpos
  exact (h.elim (ok x y) (ok y x)).elim

def faceVec (K : ℝ) (i : Axis m) (w : ℂ) := vector i (weight K i * w.re) (weight K (i+1) * w.im)

theorem faceVec_continuous (K : ℝ) (i : Axis m) : Continuous (faceVec K i) := by
  rw [continuous_iff_continuousAt]
  intro z
  have ca : Continuous (fun w : ℂ => max 0 (weight K i * w.re)) := by fun_prop
  have cb : Continuous (fun w : ℂ => max 0 (weight K (i+1) * w.im)) := by fun_prop
  apply Metric.continuousAt_iff.mpr
  intro ε ep
  obtain ⟨r,rp,a⟩ := Metric.continuousAt_iff.mp (ca.continuousAt (x := z)) ε ep
  obtain ⟨s,sp,b⟩ := Metric.continuousAt_iff.mp (cb.continuousAt (x := z)) ε ep
  exact ⟨min r s,lt_min rp sp,fun {_} h => (vector_dist i _ _ _ _).trans_lt
    (max_lt (a (lt_min_iff.mp h).1) (b (lt_min_iff.mp h).2))⟩

theorem vec_axis (i : Axis m) (r : ℝ) : faceVec K i (I*r) = faceVec K (i+1) r := by
  apply FlagCone.ext
  funext j
  by_cases e : j = i+1
  · subst j; simp [faceVec,vector]
  simp [faceVec,vector,e]

theorem vec_re (kp : 0 < K) (i : Axis m) {w : ℂ} (hw : 0 ≤ w.re) :
    (faceVec K i w).val i = weight K i * w.re := by
  simp [faceVec,vector,max_eq_right (mul_nonneg (weight_pos kp i).le hw)]

theorem vec_im (kp : 0 < K) (i : Axis m) {w : ℂ} (hw : 0 ≤ w.im) :
    (faceVec K i w).val (i+1) = weight K (i+1) * w.im := by
  simp [faceVec,vector,max_eq_right (mul_nonneg (weight_pos kp (i+1)).le hw)]

theorem vec_distinct (kp : 0 < K) (i j : Axis m) {w z : ℂ}
    (a : 0 < w.re) (b : 0 ≤ w.im) (c : 0 < z.re) (d : 0 ≤ z.im)
    (e : faceVec K i w = faceVec K j z) : i = j ∧ w = z := by
  have first : 0 < (faceVec K j z).val i := by
    rw [← e,vec_re kp i a.le]; exact mul_pos (weight_pos kp _) a
  have last : 0 < (faceVec K i w).val j := by
    rw [e,vec_re kp j c.le]; exact mul_pos (weight_pos kp _) c
  have ij : i = j := by
    by_contra ne
    have h := (vector_support first).resolve_left ne
    have k := (vector_support last).resolve_left (Ne.symm ne)
    exact two_ne i (by rw [← k,← h])
  subst j
  refine ⟨rfl,Complex.ext ?_ ?_⟩
  · apply mul_left_cancel₀ (weight_pos kp i).ne'
    rw [← vec_re kp i a.le,← vec_re kp i c.le,e]
  apply mul_left_cancel₀ (weight_pos kp (i+1)).ne'
  rw [← vec_im kp i b,← vec_im kp i d,e]

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {P : Set X} {q : QuadraticDifferential P} {p : X} (L : LocalFan q p) {r : ℝ}

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem normalize (K : ℝ) (i : Axis L.order) {z : ℂ} (hz : z ∈ square r) :
    ∃ (j : Axis L.order) (w : ℂ), w ∈ square r ∧ (w = 0 ∨ 0 < w.re) ∧
      L.g i z = L.g j w ∧ faceVec K i z = faceVec K j w := by
  rcases hz.1.1.eq_or_lt with e|e
  · have eq : z = I*z.im := by apply Complex.ext <;> simp [← e]
    refine ⟨i+1,z.im,?_,?_,?_,?_⟩
    · simpa [square,hz.1.1.trans hz.1.2] using hz.2
    · rcases hz.2.1.eq_or_lt with h|h
      · exact Or.inl (by simp [← h])
      exact Or.inr (by simpa using h)
    · exact (congrArg (L.g i) eq).trans (L.cyclic i z.im hz.2.1)
    exact (congrArg (faceVec K i) eq).trans (vec_axis _ _)
  exact ⟨i,z,hz,Or.inr e,rfl,rfl⟩

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem g_distinct (lt : 2*r < L.R) (i j : Axis L.order) {w z : ℂ}
    (a : w ∈ square r) (b : z ∈ square r) (c : 0 < w.re) (d : 0 < z.re)
    (e : L.g i w = L.g j z) : i = j ∧ w = z := by
  have at' := square_subset_triangle lt.le a
  have bt := square_subset_triangle lt.le b
  rcases a.2.1.eq_or_lt with h|h
  · rcases b.2.1.eq_or_lt with k|k
    · have we : (w.re:ℂ) = w := by apply Complex.ext <;> simp [← h]
      have ze : (z.re:ℂ) = z := by apply Complex.ext <;> simp [← k]
      obtain ⟨ij,wz⟩ := ray_unique L i j c d (by linarith [a.1.2]) (by linarith [b.1.2])
        (by rw [we,ze,e])
      exact ⟨ij,by rw [← we,wz,ze]⟩
    obtain ⟨ij,wz⟩ := L.disjoint _ _ _ _ bt at' d k e.symm
    exact ⟨ij.symm,wz.symm⟩
  exact L.disjoint _ _ _ _ at' bt c h e

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem face_iff (kp : 0 < K) (lt : 2*r < L.R) (i j : Axis L.order) {w z : ℂ}
    (a : w ∈ square r) (b : z ∈ square r) :
    L.g i w = L.g j z ↔ faceVec K i w = faceVec K j z := by
  obtain ⟨u,x,xh,xn,ex,fx⟩ := normalize L K i a
  obtain ⟨v,y,yh,yn,ey,fy⟩ := normalize L K j b
  rw [ex,fx,ey,fy]
  rcases xn with rfl|xp <;> rcases yn with rfl|yp
  · simp only [L.apex,true_iff]
    apply FlagCone.ext; funext k; simp [faceVec,vector]
  · constructor
    · intro e
      have e := (L.apex v).trans ((L.apex u).symm.trans e)
      have eq := L.inj v (square_subset_triangle lt.le xh) (square_subset_triangle lt.le yh) e
      simp [← eq] at yp
    intro e
    have h := vec_re kp v yp.le
    rw [← e] at h
    have pos := mul_pos (weight_pos kp v) yp
    rw [← h] at pos
    simp [faceVec,vector] at pos
  · constructor
    · intro e
      have e := e.trans ((L.apex v).trans (L.apex u).symm)
      have eq := L.inj u (square_subset_triangle lt.le xh) (square_subset_triangle lt.le yh) e
      simp [eq] at xp
    intro e
    have h := vec_re kp u xp.le
    rw [e] at h
    have pos := mul_pos (weight_pos kp u) xp
    rw [← h] at pos
    simp [faceVec,vector] at pos
  constructor
  · intro e
    obtain ⟨rfl,rfl⟩ := g_distinct L lt _ _ xh yh xp yp e
    rfl
  intro e
  obtain ⟨rfl,rfl⟩ := vec_distinct kp _ _ xp xh.2.1 yp yh.2.1 e
  rfl
end Fan
end Teichmuller.Hubbard
