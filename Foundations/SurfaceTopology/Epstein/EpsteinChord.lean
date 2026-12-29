/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinTiles
@[expose] public section
open Surface.Disk
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.ModTwo
open Surface.Curves
def boundarySet := {z : UnitDisk | ‖z.val‖ = 1}
structure Axis where
  L : ℂ →L[ℝ] ℝ
  small : ∀ z, |L z| ≤ ‖z‖
  ends : ∀ a : ℝ, |a| = 1 → ∃ z ∈ boundarySet, L z.val = a
  two : ∀ x ∈ boundarySet, ∀ y ∈ boundarySet, ∀ z ∈ boundarySet,
    L x.val = L y.val → L x.val = L z.val → x ≠ y → z = x ∨ z = y

theorem axis_exists {p q : UnitDisk} (ne : p ≠ q) : ∃ A : Axis, A.L p.val ≠ A.L q.val := by
  have sq (x : UnitDisk) (h : x ∈ boundarySet) : x.val.re*x.val.re+x.val.im*x.val.im = 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,show ‖x.val‖ = 1 from h,one_pow]
  have aux (x y z : ℝ) (a : x^2 = y^2) (b : x^2 = z^2) (n : x ≠ y) :
      z = x ∨ z = y := by
    have e : x = -y := (sq_eq_sq_iff_eq_or_eq_neg.mp a).resolve_left n
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp b with k|k
    · exact Or.inl k.symm
    · exact Or.inr (by linarith)
  by_cases re : p.val.re ≠ q.val.re
  · refine ⟨⟨Complex.reCLM,Complex.abs_re_le_norm,?_,?_⟩,re⟩
    · intro a h
      have n : ‖(a:ℂ)‖ = 1 := by simpa using h
      exact ⟨⟨a,by simpa [UnitDisk,Metric.mem_closedBall] using n.le⟩,n,Complex.ofReal_re _⟩
    · intro x hx y hy z hz e d n
      change x.val.re = y.val.re at e
      change x.val.re = z.val.re at d
      have k := aux x.val.im y.val.im z.val.im
        (by have a := sq x hx; rw [e] at a; nlinarith [sq y hy]) (by have a := sq x hx; rw [d] at a; nlinarith [sq z hz])
        (fun h => n (Subtype.ext (Complex.ext e h)))
      exact k.imp (fun h => Subtype.ext (Complex.ext d.symm h))
        (fun h => Subtype.ext (Complex.ext (d.symm.trans e) h))
  · refine ⟨⟨Complex.imCLM,Complex.abs_im_le_norm,?_,?_⟩,
      fun e => ne (Subtype.ext (Complex.ext (not_not.mp re) e))⟩
    · intro a h
      have n : ‖(a:ℂ)*Complex.I‖ = 1 := by simp [h]
      exact ⟨⟨_,by simpa [UnitDisk,Metric.mem_closedBall] using n.le⟩,n,
        show ((a:ℂ)*Complex.I).im = a by simp⟩
    · intro x hx y hy z hz e d n
      change x.val.im = y.val.im at e
      change x.val.im = z.val.im at d
      have k := aux x.val.re y.val.re z.val.re
        (by have a := sq x hx; rw [e] at a; nlinarith [sq y hy]) (by have a := sq x hx; rw [d] at a; nlinarith [sq z hz])
        (fun h => n (Subtype.ext (Complex.ext h e)))
      exact k.imp (fun h => Subtype.ext (Complex.ext h d.symm))
        (fun h => Subtype.ext (Complex.ext h (d.symm.trans e)))

theorem chord (γ : ℝ → UnitDisk) (hg : Simple γ) (onto : range γ = boundarySet)
    (A : Axis) (c : ℝ) (small : |c| < 1) :
    ∃ (s : ℝ) (m : I) (L : ℂ →L[ℝ] ℝ) (d : ℝ),
      (L = A.L ∧ d = c ∨ L = -A.L ∧ d = -c) ∧
      L (γ s).val = d ∧ L (γ (s+m.val)).val = d ∧
      (∀ t : I, t ≤ m → L (γ (s+t.val)).val ≤ d) ∧
      (∀ t : I, m ≤ t → d ≤ L (γ (s+t.val)).val) := by
  let F (t : ℝ) := A.L (γ t).val
  have cf : Continuous F := A.L.continuous.comp (continuous_subtypeVal.comp hg.cont)
  have all (a : ℝ) (ha : |a| = 1) : ∃ t, F t = a := by
    obtain ⟨z,hz,e⟩ := A.ends a ha
    rw [← onto] at hz
    obtain ⟨t,rfl⟩ := hz
    exact ⟨t,e⟩
  obtain ⟨a,ha⟩ := all (-1) (by norm_num)
  obtain ⟨b,hb⟩ := all 1 (by norm_num)
  obtain ⟨s,hs⟩ := intermediate_value_univ a b cf (show c ∈ Icc (F a) (F b) by
    rw [ha,hb]; exact ⟨(abs_lt.mp small).1.le,(abs_lt.mp small).2.le⟩)
  let f (t : I) := F (s+t.val)
  have ct : Continuous f := cf.comp (continuous_const.add continuous_subtypeVal)
  have zero : f 0 = c := by simpa [f] using hs
  have one : f 1 = c := by change A.L (γ (s+1)).val = c; rw [hg.period]; exact hs
  have rep (t : ℝ) : ∃ u : I, f u = F t := by
    obtain ⟨u,hu⟩ := covers_I hg.period (t-s)
    obtain ⟨n,hn⟩ := hg.inj _ _ hu
    have e : s+u.val = t+n • (1:ℝ) := by rw [zsmul_eq_mul,mul_one]; linarith
    exact ⟨u,by unfold f F; rw [e,hg.period.zsmul]⟩
  obtain ⟨x,hx⟩ := rep a
  obtain ⟨y,hy⟩ := rep b
  have lo : f x < c := by rw [hx,ha]; exact (abs_lt.mp small).1
  have hi : c < f y := by rw [hy,hb]; exact (abs_lt.mp small).2
  have inj : InjOn (fun t : I => γ (s+t.val)) (Ico 0 1) := by
    intro t ht u hu e
    obtain ⟨n,hn⟩ := hg.inj _ _ e
    have h1 : t.val < 1 := ht.2
    have h2 : u.val < 1 := hu.2
    have r : (-1:ℤ) < n := by
      exact_mod_cast (show (-1:ℝ) < n by linarith [t.property.1])
    have l : n < 1 := by
      exact_mod_cast (show (n:ℝ) < 1 by linarith [u.property.1])
    rw [show n = 0 by omega,Int.cast_zero] at hn
    exact Subtype.ext (by linarith)
  have between : ∃ m : I, f m = c ∧ (x < m ∧ m < y ∨ y < m ∧ m < x) := by
    rcases le_total x y with h|h
    · obtain ⟨m,hm,e⟩ := intermediate_value_Ioo h ct.continuousOn (show c ∈ Ioo (f x) (f y) from ⟨lo,hi⟩)
      exact ⟨m,e,Or.inl hm⟩
    · obtain ⟨m,hm,e⟩ := intermediate_value_Ioo' h ct.continuousOn (show c ∈ Ioo (f x) (f y) from ⟨lo,hi⟩)
      exact ⟨m,e,Or.inr hm⟩
  obtain ⟨m,hm,order⟩ := between
  have ml : 0 < m := by rcases order with h|h; exact lt_of_le_of_lt x.property.1 h.1; exact lt_of_le_of_lt y.property.1 h.1
  have mr : m < 1 := by rcases order with h|h; exact h.2.trans_le y.property.2; exact h.2.trans_le x.property.2
  have unique (t : I) (l : 0 < t) (r : t < 1) (e : f t = c) : t = m := by
    have bd (u : I) : γ (s+u.val) ∈ boundarySet := by rw [← onto]; exact mem_range_self _
    have z : (0:I) ∈ Ico (0:I) 1 := ⟨le_rfl,zero_lt_one⟩
    have j : m ∈ Ico (0:I) 1 := ⟨ml.le,mr⟩
    have k : t ∈ Ico (0:I) 1 := ⟨l.le,r⟩
    rcases A.two _ (bd 0) _ (bd m) _ (bd t) (zero.trans hm.symm) (zero.trans e.symm)
      (fun eq => ml.ne (inj z j eq)) with h|h
    · exact (l.ne (inj z k h.symm)).elim
    · exact inj k j h
  have no (u v : I) (hu : f u < c) (hv : c < f v)
      (side : u ≤ m ∧ v ≤ m ∨ m ≤ u ∧ m ≤ v) : False := by
    have aux (t : I) (e : f t = c) (ord : u < t ∧ t < v ∨ v < t ∧ t < u) : False := by
      have l : 0 < t := by rcases ord with h|h; exact lt_of_le_of_lt u.property.1 h.1; exact lt_of_le_of_lt v.property.1 h.1
      have r : t < 1 := by rcases ord with h|h; exact h.2.trans_le v.property.2; exact h.2.trans_le u.property.2
      rw [unique t l r e] at ord
      rcases ord with h|h <;> rcases side with k|k <;> order
    rcases le_total u v with h|h
    · obtain ⟨t,ht,e⟩ := intermediate_value_Ioo h ct.continuousOn (show c ∈ Ioo (f u) (f v) from ⟨hu,hv⟩)
      exact aux t e (Or.inl ht)
    · obtain ⟨t,ht,e⟩ := intermediate_value_Ioo' h ct.continuousOn (show c ∈ Ioo (f u) (f v) from ⟨hu,hv⟩)
      exact aux t e (Or.inr ht)
  rcases order with h|h
  · exact ⟨s,m,A.L,c,Or.inl ⟨rfl,rfl⟩,hs,hm,
      fun t ht => le_of_not_gt (fun k => no x t lo k (Or.inl ⟨h.1.le,ht⟩)),
      fun t ht => le_of_not_gt (fun k => no t y k hi (Or.inr ⟨ht,h.2.le⟩))⟩
  · exact ⟨s,m,-A.L,-c,Or.inr ⟨rfl,rfl⟩,congrArg Neg.neg hs,congrArg Neg.neg hm,
      fun t ht => neg_le_neg (le_of_not_gt (fun k => no t y k hi (Or.inl ⟨ht,h.1.le⟩))),
      fun t ht => neg_le_neg (le_of_not_gt (fun k => no x t lo k (Or.inr ⟨h.2.le,ht⟩)))⟩
end Surface.Epstein.ModTwo
end
