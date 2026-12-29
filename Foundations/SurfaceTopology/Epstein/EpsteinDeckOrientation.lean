/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Orientation

/-! # Deck transformations on a planar cover

On an oriented surface the sign of a local inverse is constant along
the covering plane. Comparing two such inverses over one point shows
that any deck transformation preserves orientation. Distinct powers of
a translation along a lifted line eventually separate compact sets.
-/
@[expose] public section
open Set Function Topology Surface Thurston Filter Metric
open scoped ComplexConjugate
noncomputable section
namespace Surface.Curves
end Surface.Curves
namespace Surface.Epstein
open Surface.Curves
open Surface.Orientation

variable {S : Type} [TopologicalSpace S] {p : ℂ → S}

private theorem inverse_at (l : IsLocalHomeomorph p) {x y : ℂ}
    (h : y ∈ (l.localInverseAt x).target) : l.localInverseAt x (p y) = y := by
  simpa only [IsLocalHomeomorph.localInverseAt_symm] using (l.localInverseAt x).right_inv h

private theorem inverse_germ (l : IsLocalHomeomorph p) {x y : ℂ}
    (h : y ∈ (l.localInverseAt x).target) :
    l.localInverseAt x =ᶠ[𝓝 (p y)] l.localInverseAt y := by
  let U := (l.localInverseAt x).target ∩ (l.localInverseAt y).target
  have m : y ∈ U := ⟨h,l.self_mem_localInverseAt_target⟩
  have o : IsOpen U := (l.localInverseAt x).open_target.inter (l.localInverseAt y).open_target
  filter_upwards [(l.isOpenMap _ o).mem_nhds (mem_image_of_mem p m)] with w hw
  obtain ⟨z,hz,rfl⟩ := hw
  exact (inverse_at l hz.1).trans (inverse_at l hz.2).symm

variable [T2Space S]

section
variable [SecondCountableTopology S] [ChartedSpace Plane S] [OrientedSurface S]

private theorem constant_sign (l : IsLocalHomeomorph p) (F : ℂ ≃ₜ ℂ) (x y : ℂ) :
    test (F ∘ l.localInverseAt x) (p x) ↔ test (F ∘ l.localInverseAt y) (p y) := by
  let Q (z : ℂ) := test (F ∘ l.localInverseAt z) (p z)
  refine isPreconnected_univ.induction₂ (fun a b => Q a ↔ Q b) ?_
    (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm)
    (mem_univ x) (mem_univ y)
  intro a _
  let v := (l.localInverseAt a).transHomeomorph F
  have src : p a ∈ v.source := l.apply_self_mem_localInverseAt_source
  have n := (l.continuous.tendsto a).eventually (nearby v (p a) src)
  filter_upwards [mem_nhdsWithin_of_mem_nhds n,
    mem_nhdsWithin_of_mem_nhds ((l.localInverseAt a).open_target.mem_nhds
      l.self_mem_localInverseAt_target)] with b eq hb
  have e : (F ∘ l.localInverseAt a) =ᶠ[𝓝 (p b)] (F ∘ l.localInverseAt b) :=
    (inverse_germ l hb).fun_comp F
  exact eq.trans ⟨fun i => SameOrientation.congr i .rfl e,
    fun i => SameOrientation.congr i .rfl e.symm⟩

private theorem deck_sign (cov : IsCoveringMap p) (r : ℂ ≃ₜ ℂ) (over : ∀ z, p (r z) = p z)
    (z : ℂ) (F : ℂ ≃ₜ ℂ) (pos : test (F ∘ cov.isLocalHomeomorph.localInverseAt z) (p z)) :
    SameOrientation z F (F ∘ r) := by
  let l := cov.isLocalHomeomorph
  have pos' := (constant_sign l F z (r z)).mp pos
  rw [over] at pos'
  have a : SameOrientation (p z) (F ∘ l.localInverseAt z) (F ∘ l.localInverseAt (r z)) :=
    (SameOrientation.symm pos).trans pos'
  have b := a.chart (l.localInverseAt z).symm
    l.self_mem_localInverseAt_target (congrFun (l.localInverseAt_symm z) z)
  rw [l.localInverseAt_symm] at b
  refine b.congr ?_ ?_
  · filter_upwards [(l.localInverseAt z).open_target.mem_nhds
      l.self_mem_localInverseAt_target] with w hw
    exact congrArg F (inverse_at l hw)
  · filter_upwards [r.continuous.continuousAt.preimage_mem_nhds
      ((l.localInverseAt (r z)).open_target.mem_nhds l.self_mem_localInverseAt_target)] with w hw
    exact congrArg F ((congrArg (l.localInverseAt (r z)) (over w).symm).trans
      (inverse_at l (show r w ∈ (l.localInverseAt (r z)).target from hw)))

/-- Deck transformations of the planar cover of an oriented surface
preserve the standard complex orientation, regardless of the sign of
the projection. -/
theorem deck_positive (cov : IsCoveringMap p) (r : ℂ ≃ₜ ℂ) (over : ∀ z, p (r z) = p z)
    (z : ℂ) : SameOrientation z id r := by
  let c := cov.isLocalHomeomorph.localInverseAt z
  let b := c.transHomeomorph (Homeomorph.addRight (-(c (p z))))
  have m : p z ∈ b.source := cov.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  rcases either b (p z) m (add_neg_cancel _) with h | h
  · apply deck_sign cov r over z (Homeomorph.refl ℂ)
    obtain ⟨L,hL⟩ := h
    refine ⟨L,?_⟩
    filter_upwards [hL] with y hy
    exact ⟨hy.1,(add_sub_add_right_eq_sub (c y) (c (p z)) (-(c (p z)))).symm.trans hy.2⟩
  · have s : test (conj ∘ c) (p z) := by
      obtain ⟨L,hL⟩ := h
      refine ⟨L,?_⟩
      filter_upwards [hL] with y hy
      refine ⟨hy.1,?_⟩
      rw [← hy.2]
      change conj (c y) - conj (c (p z)) =
        conj (c y + -c (p z)) - conj (c (p z) + -c (p z))
      rw [map_add,map_add,add_sub_add_right_eq_sub]
    have g : SameOrientation z conj (conj ∘ r) :=
      deck_sign cov r over z Complex.conjCLE.toHomeomorph s
    obtain ⟨L,hL⟩ := g
    refine ⟨conj ∘ L,?_⟩
    filter_upwards [hL] with y hy
    refine ⟨Complex.continuous_conj.continuousAt.comp hy.1,?_⟩
    simpa only [comp_apply,id_eq,Complex.exp_conj,map_sub,map_mul,starRingEnd_self_apply]
      using congrArg (conj : ℂ → ℂ) hy.2
end

/-- Distinct lifts of the projection eventually move a compact set off
any other compact set. A converging sequence of pairs of corresponding
points would force the lifts to agree on a small ball, hence everywhere. -/
theorem deck_escapes (cov : IsCoveringMap p) (g : ℕ → ℂ → ℂ) (ig : Injective g)
    (cg : ∀ n, Continuous (g n)) (og : ∀ n x, p (g n x) = p x)
    {K L : Set ℂ} (k : IsCompact K) (l : IsCompact L) :
    ∀ᶠ n in atTop, Disjoint L (g n '' K) := by
  by_contra no
  obtain ⟨a,ia,h⟩ := extraction_of_frequently_atTop (not_eventually.mp no)
  have pair (n : ℕ) : ∃ x ∈ K, g (a n) x ∈ L := by
    obtain ⟨_,b,x,m,rfl⟩ := not_disjoint_iff.mp (h n)
    exact ⟨x,m,b⟩
  choose x hx hy using pair
  let w (n : ℕ) := (x n,g (a n) (x n))
  obtain ⟨z,_,b,ib,t⟩ := (k.prod l).tendsto_subseq
    (show ∀ n, w n ∈ K ×ˢ L from fun n => ⟨hx n,hy n⟩)
  have eq : p z.1 = p z.2 := tendsto_nhds_unique_of_eventuallyEq
    ((cov.continuous.tendsto _).comp t.fst_nhds)
    ((cov.continuous.tendsto _).comp t.snd_nhds)
    (Eventually.of_forall fun n => (og (a (b n)) (x (b n))).symm)
  let v := cov.isLocalHomeomorph.localInverseAt z.2
  have m : p z.1 ∈ v.source := eq.symm ▸ cov.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (cov.continuous.continuousAt.preimage_mem_nhds (v.open_source.mem_nhds m))
  have cv : ContinuousOn (v ∘ p) (ball z.1 r) :=
    v.continuousOn.comp cov.continuous.continuousOn sub
  have same (n : ℕ) : EqOn (p ∘ g n) (p ∘ (v ∘ p)) (ball z.1 r) := by
    intro y b
    exact (og n y).trans (cov.isLocalHomeomorph.apply_localInverseAt_of_mem
      (x := z.2) (show p y ∈ v.source from sub b)).symm
  have limit : ∀ᶠ n in atTop, g (a (b n)) z.1 = v (p z.1) := by
    filter_upwards [t.fst_nhds.eventually (ball_mem_nhds _ hr),
      t.snd_nhds.eventually (v.open_target.mem_nhds
        cov.isLocalHomeomorph.self_mem_localInverseAt_target)] with n u s
    have val : g (a (b n)) (x (b n)) = v (p (x (b n))) := by
      rw [← og (a (b n)) (x (b n))]
      exact (inverse_at cov.isLocalHomeomorph
        (show g (a (b n)) (x (b n)) ∈ v.target from s)).symm
    exact cov.eqOn_of_comp_eqOn isPreconnected_ball (cg _).continuousOn cv
      (same (a (b n))) u val (mem_ball_self hr)
  obtain ⟨N,hn⟩ := eventually_atTop.mp limit
  have e := cov.eq_of_comp_eq (cg (a (b N))) (cg (a (b (N+1))))
    (funext fun y => (og _ y).trans (og _ y).symm) z.1
    ((hn N le_rfl).trans (hn (N+1) (Nat.le_succ _)).symm)
  exact (ia (ib (Nat.lt_succ_self N))).ne (ig e)

theorem eventually_disjoint_translate (cov : IsCoveringMap p) (d : ℂ ≃ₜ ℂ)
    (od : ∀ z, p (d z) = p z) (u : ℝ → ℂ) (hu : IsClosedEmbedding u)
    (step : ∀ t, d (u t) = u (t+1)) (K : Set ℂ) (k : IsCompact K) :
    ∀ᶠ n : ℕ in atTop, Disjoint K ((d^[n]) '' K) := by
  refine deck_escapes cov (fun n => d^[n]) ?_ (fun n => d.continuous.iterate n) ?_ k k
  · have it (n : ℕ) : d^[n] (u 0) = u n := by
      induction n with
      | zero => simp
      | succ n ih => rw [iterate_succ_apply',ih,step,Nat.cast_succ]
    intro a b h
    exact_mod_cast hu.isEmbedding.injective
      ((it a).symm.trans ((congrFun h (u 0)).trans (it b)))
  · intro n x
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',od,ih]

theorem disjoint_translate (cov : IsCoveringMap p) (d : ℂ ≃ₜ ℂ)
    (od : ∀ z, p (d z) = p z) (u : ℝ → ℂ) (hu : IsClosedEmbedding u)
    (step : ∀ t, d (u t) = u (t+1)) (K : Set ℂ) (k : IsCompact K) :
    ∃ n : ℕ, 0 < n ∧ Disjoint K ((d^[n]) '' K) :=
  ((eventually_gt_atTop 0).and (eventually_disjoint_translate cov d od u hu step K k)).exists

end Surface.Epstein
end
#print axioms Surface.Epstein.deck_positive
#print axioms Surface.Epstein.disjoint_translate

