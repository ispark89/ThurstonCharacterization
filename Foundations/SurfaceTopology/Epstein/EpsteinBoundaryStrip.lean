/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinBordered

/-! Exhaustion argument for a globally positive-width collar on a possibly
noncompact boundary. At each stage protect the whole previously constructed
compact subcollar, so the resulting collar is locally eventually constant. -/
@[expose] public section
open Set Function Filter Topology Surface Thurston Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] [T2Space S] {B : Set S}

def Strip.band (u : Strip B Bᶜ) (z : B × I) : S :=
  u.f (z.1,u.w z.1 * z.2.val)

omit [T2Space S] in
theorem Strip.continuous_band (u : Strip B Bᶜ) : Continuous u.band :=
  u.cf.comp (continuous_fst.prodMk
    ((u.cw.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)))

def Strip.Agree (u v : Strip B Bᶜ) (K : Set B) : Prop :=
  ∀ x ∈ K, u.w x = v.w x ∧ ∀ t : I, u.band (x,t) = v.band (x,t)

omit [T2Space S] in
theorem Strip.Agree.trans {u v w : Strip B Bᶜ} {K : Set B}
    (e : u.Agree v K) (f : v.Agree w K) : u.Agree w K :=
  fun x m => ⟨(e x m).1.trans (f x m).1,fun t => ((e x m).2 t).trans ((f x m).2 t)⟩

omit [T2Space S] in
theorem Strip.Agree.mono {u v : Strip B Bᶜ} {K L : Set B}
    (e : u.Agree v L) (s : K ⊆ L) : u.Agree v K := fun x m => e x (s m)

/-- Extend a strip to be positive on another compact set without changing
the entire strip over the protected compact set. -/
theorem BoundaryCharts.extend_strip (h : BoundaryCharts B)
    (u : Strip B Bᶜ) {K L : Set B} (kc : IsCompact K) (lc : IsCompact L)
    (pos : ∀ x ∈ K, 0 < u.w x) :
    ∃ v : Strip B Bᶜ, (∀ x ∈ L, 0 < v.w x) ∧ u.Agree v K := by
  classical
  let D : Set S := u.band '' (K ×ˢ (univ : Set I))
  have dc : IsCompact D := (kc.prod isCompact_univ).image u.continuous_band
  have bd (x : B) (m : x.val ∈ D) : x ∈ K := by
    obtain ⟨⟨y,t⟩,⟨hy,_⟩,e⟩ := m
    change u.f (y,u.w y * t.val) = x.val at e
    by_cases z : u.w y * t.val = 0
    · rw [z,u.zero] at e
      exact (Subtype.ext e : y = x) ▸ hy
    have nn := mul_nonneg (u.nn y) t.property.1
    have inn := u.into y _ (lt_of_le_of_ne nn (Ne.symm z))
      (mul_le_of_le_one_right (u.nn y) t.property.2)
    exact (inn (e ▸ x.property)).elim
  have patches (x : B) : ∃ p : Patch B Bᶜ,
      (0 < u.w x ∨ 0 < p.w x) ∧
      (∀ y ∈ D, p.j y = y) ∧ (∀ z ∈ K, p.w z = 0) := by
    by_cases w : 0 < u.w x
    · exact ⟨Patch.idPatch _ _,Or.inl w,fun _ _ => rfl,fun _ _ => rfl⟩
    obtain ⟨p,hp,fix,z⟩ := h.patch x dc.isClosed.isOpen_compl
      (show x.val ∉ D from fun m => w (pos x (bd x m)))
    refine ⟨p,Or.inr hp,fun y m => fix y (show y ∉ Dᶜ from fun n => n m),fun y m => ?_⟩
    apply z y
    intro n
    apply n
    refine ⟨(y,0),⟨m,mem_univ _⟩,?_⟩
    simp [Strip.band,u.zero]
  choose p pp fix zw using patches
  let O (x : B) : Set B := {z | 0 < u.w z ∨ 0 < (p x).w z}
  obtain ⟨s,hs⟩ := lc.elim_finite_subcover O
    (fun x => (isOpen_lt continuous_const u.cw).union (isOpen_lt continuous_const (p x).cw))
    (fun y _ => mem_iUnion.mpr ⟨y,pp y⟩)
  have glue (s : Finset B) : ∃ v : Strip B Bᶜ, u.Agree v K ∧
      (∀ x, u.w x ≤ v.w x) ∧ (∀ x ∈ ⋃ i ∈ s, O i, 0 < v.w x) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨u,fun _ _ => ⟨rfl,fun _ => rfl⟩,fun _ => le_rfl,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨v,agr,le',pv⟩ := ih
      refine ⟨(p a).extend v,?_,fun x => (le' x).trans (le_add_of_nonneg_left ((p a).nn x)),?_⟩
      · apply agr.trans
        intro x m
        have zero := zw a x m
        have eq : ((p a).extend v).w x = v.w x := by change (p a).w x + v.w x = _; rw [zero,zero_add]
        refine ⟨eq.symm,fun t => ?_⟩
        have inD : v.band (x,t) ∈ D := by
          rw [← (agr x m).2 t]
          exact mem_image_of_mem _ ⟨m,mem_univ _⟩
        unfold Strip.band
        rw [eq]
        change v.f (x,v.w x * t.val) =
          (if (p a).w x ≤ v.w x * t.val then
            (p a).j (v.f (x,v.w x * t.val - (p a).w x)) else (p a).f (x,v.w x * t.val))
        rw [zero,ite_eq_left (mul_nonneg (v.nn x) t.property.1),sub_zero]
        exact (fix a _ inD).symm
      · intro x hx
        change 0 < (p a).w x + v.w x
        obtain ⟨i,hi,mi⟩ := mem_iUnion₂.mp hx
        rcases Finset.mem_insert.mp hi with rfl|hi
        · rcases mi with mi|mi
          · exact add_pos_of_nonneg_of_pos ((p i).nn x) (mi.trans_le (le' x))
          · exact add_pos_of_pos_of_nonneg mi (v.nn x)
        · exact add_pos_of_nonneg_of_pos ((p a).nn x) (pv x (mem_iUnion₂.mpr ⟨i,hi,mi⟩))
  obtain ⟨v,agr,_,pv⟩ := glue s
  exact ⟨v,fun x hx => pv x (hs hx),agr⟩

/-- A continuous injective normalized closed strip, without compactness
of the entire boundary. -/
theorem BoundaryCharts.exhaustion_strip (h : BoundaryCharts B) (E : CompactExhaustion B) :
    ∃ e : B × I → S, Continuous e ∧ Injective e ∧
      (∀ x, e (x,0) = x.val) ∧ ∀ x (t : I), 0 < (t : ℝ) → e (x,t) ∈ Bᶜ := by
  classical
  let next (n : ℕ) (u : {v : Strip B Bᶜ // ∀ x ∈ E n, 0 < v.w x}) :=
    h.extend_strip u.val (E.isCompact n) (E.isCompact (n+1)) u.property
  let init := h.extend_strip (Strip.empty B Bᶜ) isCompact_empty (E.isCompact 0)
    (by simp : ∀ x ∈ (∅ : Set B), 0 < (Strip.empty B Bᶜ).w x)
  let seq : (n : ℕ) → {v : Strip B Bᶜ // ∀ x ∈ E n, 0 < v.w x} :=
    Nat.rec ⟨init.choose,init.choose_spec.1⟩
      (fun n u => ⟨(next n u).choose,(next n u).choose_spec.1⟩)
  let u (n : ℕ) := (seq n).val
  have pos (n : ℕ) (x : B) (m : x ∈ E n) : 0 < (u n).w x := (seq n).property x m
  have step (n : ℕ) : (u n).Agree (u (n+1)) (E n) := (next n (seq n)).choose_spec.2
  have same (n m : ℕ) (l : n ≤ m) : (u n).Agree (u m) (E n) := by
    induction m, l using Nat.le_induction with
    | base => exact fun _ _ => ⟨rfl,fun _ => rfl⟩
    | succ m l ih => exact ih.trans ((step m).mono (E.subset l))
  let e (z : B × I) := (u (E.find z.1)).band z
  have eq (n : ℕ) (z : B × I) (m : z.1 ∈ E n) : e z = (u n).band z :=
    (same _ _ (E.mem_iff_find_le.mp m) _ (E.mem_find _)).2 _
  have ce : Continuous e := by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨n,m⟩ := E.exists_mem_nhds z.1
    apply (u n).continuous_band.continuousAt.congr
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds m] with y hy
    exact (eq n y hy).symm
  refine ⟨e,ce,?_,fun x => ?_,fun x t tp => ?_⟩
  · intro z y ey
    let n := max (E.find z.1) (E.find y.1)
    have zm : z.1 ∈ E n := E.mem_iff_find_le.mpr (le_max_left _ _)
    have ym : y.1 ∈ E n := E.mem_iff_find_le.mpr (le_max_right _ _)
    rw [eq n z zm,eq n y ym] at ey
    have within (a : B × I) : (u n).w a.1 * a.2.val ∈ Icc 0 ((u n).w a.1) :=
      ⟨mul_nonneg ((u n).nn _) a.2.property.1,mul_le_of_le_one_right ((u n).nn _) a.2.property.2⟩
    obtain ⟨h1,h2⟩ := (u n).inj _ _ _ _ (within z) (within y) ey
    rw [h1] at h2
    exact Prod.ext h1 (Subtype.ext (mul_left_cancel₀ (pos n _ ym).ne' h2))
  · simp [e,Strip.band,Strip.zero]
  · exact (u (E.find x)).into _ _ (mul_pos (pos _ x (E.mem_find x)) tp)
      (mul_le_of_le_one_right ((u (E.find x)).nn _) t.property.2)

end Surface.Epstein
end
