/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinPairing
public import Foundations.SurfaceTopology.Intersection.CrossingParity
@[expose] public section
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.ModTwo
open Surface.Curves

def zeros (f : ℝ → ℝ) (a b : ℝ) := Ioo a b ∩ f ⁻¹' {0}

/-- Local, unsigned transversality: every interval about a zero contains
both signs. No smoothness or local monotonicity is needed. -/
def ChangesSign (f : ℝ → ℝ) : Prop :=
  ∀ x, f x = 0 → ∀ a b, a < x → x < b →
    (∃ u ∈ Ioo a b, f u < 0) ∧ ∃ v ∈ Ioo a b, 0 < f v

variable {f : ℝ → ℝ} {a b : ℝ}
theorem sign_constant (cf : Continuous f) (ab : a ≤ b)
    (safe : ∀ t ∈ Icc a b, f t ≠ 0) : 0 < f a ↔ 0 < f b := by
  constructor
  · intro h
    by_contra! k
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc' ab cf.continuousOn (show (0:ℝ) ∈ Icc (f b) (f a) from ⟨k,h.le⟩)
    exact safe t ht e
  · intro h
    by_contra! k
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc ab cf.continuousOn (show (0:ℝ) ∈ Icc (f a) (f b) from ⟨k,h.le⟩)
    exact safe t ht e

theorem single_flip (cf : Continuous f) (cross : ChangesSign f)
    (ha : f a ≠ 0) (hb : f b ≠ 0) (one : (zeros f a b).ncard = 1) : ¬ (0 < f a ↔ 0 < f b) := by
  obtain ⟨x,eq⟩ := ncard_eq_one.mp one
  have hit : x ∈ zeros f a b := eq.symm ▸ mem_singleton x
  obtain ⟨⟨u,hu,neg⟩,⟨v,hv,pos⟩⟩ := cross x hit.2 a b hit.1.1 hit.1.2
  intro same
  have aux (t) (ht : t ∈ Ioo a b) (nz : f t ≠ 0) : 0 < f t ↔ 0 < f a := by
    have unique (s) (h : s ∈ Ioo a b) (z : f s = 0) : s = x :=
      show s ∈ ({x}:Set ℝ) from eq ▸ (show s ∈ zeros f a b from ⟨h,z⟩)
    rcases lt_trichotomy t x with l|l|l
    · apply Iff.symm
      apply sign_constant cf ht.1.le
      intro s h e
      rcases h.1.eq_or_lt with rfl|k
      · exact ha e
      exact (h.2.trans_lt l).ne (unique s ⟨k,h.2.trans_lt ht.2⟩ e)
    · exact (nz (l.symm ▸ (show f x = 0 from hit.2))).elim
    · apply Iff.trans _ same.symm
      apply sign_constant cf ht.2.le
      intro s h e
      rcases h.2.eq_or_lt with rfl|k
      · exact hb e
      exact (l.trans_le h.1).ne' (unique s ⟨ht.1.trans_le h.1,k⟩ e)
  exact neg.not_gt ((aux u hu neg.ne).mpr ((aux v hv pos.ne').mp pos))

theorem sign_parity (cf : Continuous f) (cross : ChangesSign f)
    (ab : a ≤ b) (ha : f a ≠ 0) (hb : f b ≠ 0) (fin : (zeros f a b).Finite) :
    Even (zeros f a b).ncard ↔ (0 < f a ↔ 0 < f b) := by
  suffices step : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b → f a ≠ 0 → f b ≠ 0 →
      (zeros f a b).Finite → (zeros f a b).ncard = n →
      (Even n ↔ (0 < f a ↔ 0 < f b)) from step _ a b ab ha hb fin rfl
  clear ab ha hb fin
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b ab ha hb fin num
    rcases lt_trichotomy n 1 with h|h|h
    · have nz : n = 0 := by omega
      have emp := (ncard_eq_zero fin).mp (num.trans nz)
      have safe : ∀ t ∈ Icc a b, f t ≠ 0 := by
        intro t ht
        rcases ht.1.eq_or_lt with e|e
        · rwa [← e]
        rcases ht.2.eq_or_lt with d|d
        · rwa [d]
        intro ht'
        exact (show t ∉ zeros f a b by simp [emp]) ⟨⟨e,d⟩,ht'⟩
      rw [nz]
      exact iff_of_true (by simp) (sign_constant cf ab safe)
    · rw [h]
      exact iff_of_false (by simp) (single_flip cf cross ha hb (num.trans h))
    · obtain ⟨s,t,hs,ht,st⟩ := (one_lt_ncard_iff fin).mp (num.symm ▸ h)
      obtain ⟨u,v,hu,hv,uv⟩ : ∃ u v, u ∈ zeros f a b ∧ v ∈ zeros f a b ∧ u < v := by
        rcases st.lt_or_gt with hst|hst
        · exact ⟨s,t,hs,ht,hst⟩
        · exact ⟨t,s,ht,hs,hst⟩
      obtain ⟨c,hc,nc⟩ := (Ioo_infinite uv).exists_notMem_finite fin
      have ac := hu.1.1.trans hc.1
      have cb := hc.2.trans hv.1.2
      have fc : f c ≠ 0 := fun h => nc ⟨⟨ac,cb⟩,h⟩
      have fl : (zeros f a c).Finite := fin.subset
        (fun _ h => ⟨⟨h.1.1,h.1.2.trans cb⟩,h.2⟩)
      have fr : (zeros f c b).Finite := fin.subset
        (fun _ h => ⟨⟨ac.trans h.1.1,h.1.2⟩,h.2⟩)
      have lp := (ncard_pos fl).mpr ⟨u,⟨hu.1.1,hc.1⟩,hu.2⟩
      have rp := (ncard_pos fr).mpr ⟨v,⟨hc.2,hv.1.2⟩,hv.2⟩
      have dis : Disjoint (zeros f a c) (zeros f c b) :=
        disjoint_left.mpr fun _ l r => l.1.2.not_ge r.1.1.le
      have split : zeros f a b = zeros f a c ∪ zeros f c b := by
        ext w
        constructor
        · intro hw
          rcases lt_trichotomy w c with h|h|h
          · exact Or.inl ⟨⟨hw.1.1,h⟩,hw.2⟩
          · exact (nc (h ▸ hw)).elim
          · exact Or.inr ⟨⟨h,hw.1.2⟩,hw.2⟩
        · rintro (hw|hw)
          · exact ⟨⟨hw.1.1,hw.1.2.trans cb⟩,hw.2⟩
          · exact ⟨⟨ac.trans hw.1.1,hw.1.2⟩,hw.2⟩
      rw [split,ncard_union_eq dis fl fr] at num
      have l := ih _ (show (zeros f a c).ncard < n by omega) a c ac.le ha fc fl rfl
      have r := ih _ (show (zeros f c b).ncard < n by omega) c b cb.le fc hb fr rfl
      rw [← num,Nat.even_add,l,r]
      tauto

end Surface.Epstein.ModTwo
end
