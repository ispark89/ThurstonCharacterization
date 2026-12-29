/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Covering.HomotopyDeck
public import Foundations.SurfaceTopology.Covering.LiftLocalFiniteness
public import Foundations.SurfaceTopology.Bigon.PlanarReturnDisk

@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon Surface.Curves
/-! # Repeated lifted crossings from common deck monodromy

If every lifted reference line meets the moving lift at most once,
the lines in the deck orbit of a crossing are all distinct. The two
opposite translates of a compact connecting segment cannot both
avoid the crossing line, since together with the invariant reference
line they would connect opposite sides. This contradicts local
finiteness of the distinct lifted traces.
-/
open Set Function Topology Filter
noncomputable section
namespace Surface.Covering

/-- Integer deck iterates translate an equivariant parameter. -/
theorem deck_zpow_step {T : Type} [TopologicalSpace T] {u : ℝ → T}
    (d : T ≃ₜ T) (step : ∀ t, d (u t) = u (t+1)) (n : ℤ) (t : ℝ) :
    (d^n) (u t) = u (t+n) := by
  induction n using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one,Homeomorph.mul_apply,step,ih]
    push_cast
    congr 1
    ring
  | pred n ih =>
    have back (s : ℝ) : d⁻¹ (u s) = u (s-1) := by
      apply d.injective
      rw [Homeomorph.inv_apply,d.apply_symm_apply,step,sub_add_cancel]
    rw [zpow_sub_one,Homeomorph.mul_apply,back,ih]
    push_cast
    congr 1
    ring

/-- Iterates of a deck transformation remain over the same base point. -/
theorem deck_zpow_over {T S : Type} [TopologicalSpace T] {p : T → S}
    (d : T ≃ₜ T) (over : ∀ z, p (d z) = p z) (n : ℤ) (z : T) :
    p ((d^n) z) = p z := by
  induction n using Int.induction_on generalizing z with
  | zero => simp
  | succ n ih => rw [zpow_add_one,Homeomorph.mul_apply,ih,over]
  | pred n ih =>
    rw [zpow_sub_one,Homeomorph.mul_apply,ih,Homeomorph.inv_apply]
    simpa using (over (d.symm z)).symm

/-- A transverse meeting of two embedded periodic curves with common
deck monodromy forces a repeated meeting with a single lifted line.
The properness assumption is precisely the injectivity of reference
lifts in a planar covering; no hyperbolic structure is used. -/
theorem common_deck_repeat_hit {S : Type} [TopologicalSpace S] [T2Space S]
    {p : ℂ → S} (cov : IsCoveringMap p) {f g : ℝ → S}
    (hf : Simple f) (hg : Simple g) (cross : CrossesLocally (range f) (range g))
    {u v : ℝ → ℂ} (cu : Continuous u) (cv : Continuous v)
    (pu : ∀ t, p (u t) = f t) (pv : ∀ t, p (v t) = g t)
    (inj : ∀ w : ℝ → ℂ, Continuous w → (∀ t, p (w t) = g t) → Injective w)
    (d : ℂ ≃ₜ ℂ) (over : ∀ z, p (d z) = p z)
    (su : ∀ t, d (u t) = u (t+1)) (sv : ∀ t, d (v t) = v (t+1))
    (hit : (range f ∩ range g).Nonempty) :
    ∃ (w : ℝ → ℂ), Continuous w ∧ (∀ t, p (w t) = g t) ∧
      ∃ s t, s ≠ t ∧ u s ∈ range w ∧ u t ∈ range w := by
  classical
  by_contra! no
  obtain ⟨z,⟨t,ht⟩,r,hr⟩ := hit
  obtain ⟨W,⟨w0,wp⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    (⟨g,hg.cont⟩ : C(ℝ,S)) r (u t) (by change p (u t) = g r; rw [pu,ht,hr])
  let w : ℝ → ℂ := W
  have cw : Continuous w := W.continuous
  have pw (s : ℝ) : p (w s) = g s := congrFun wp s
  have tw : u t ∈ range w := ⟨r,w0⟩
  have unique {a b : ℝ} (ha : u a ∈ range w) (hb : u b ∈ range w) : a = b := by
    by_contra ne
    exact no w cw pw a b ne ha hb
  have apart : Disjoint (range v) (range w) := by
    rcases hg.lift_ranges_equal_or_disjoint cov cv cw pv pw with eq|dis
    · have hv : u t ∈ range v := eq.symm ▸ tw
      obtain ⟨s,hs⟩ := hv
      have hit' : u (t+1) ∈ range w := eq ▸ ⟨s+1,by rw [← sv,hs,su]⟩
      exact (by linarith [unique tw hit'] : False).elim
    · exact dis
  let L (n : ℤ) : ℝ → ℂ := fun s => (d^n) (w s)
  have cL (n : ℤ) : Continuous (L n) := (d^n).continuous.comp cw
  have pL (n : ℤ) (s : ℝ) : p (L n s) = g s := (deck_zpow_over d over n _).trans (pw s)
  have hL (n : ℤ) : u (t+n) ∈ range (L n) :=
    ⟨r,by change (d^n) (W r) = _; rw [w0,deck_zpow_step d su]⟩
  have injL : Injective (fun n : ℤ => range (L n)) := by
    intro a b eq
    have he : u (t+b) ∈ range (L a) := by change range (L a) = range (L b) at eq; rw [eq]; exact hL b
    by_contra ne
    exact no (L a) (cL a) (pL a) (t+a) (t+b)
      (by intro h; apply ne; exact_mod_cast (add_left_cancel h : (a:ℝ) = b)) (hL a) he
  let k (s : ℝ) := (1-s) • u t + s • v 0
  have ck : Continuous k := by unfold k; fun_prop
  let K := k '' Icc (0:ℝ) 1
  have kc : IsCompact K := isCompact_Icc.image ck
  have kcon : IsPreconnected K := isPreconnected_Icc.image k ck.continuousOn
  have ku : u t ∈ K := ⟨0,by norm_num,by simp [k]⟩
  have kv : v 0 ∈ K := ⟨1,by norm_num,by simp [k]⟩
  let A := {n : ℤ | (range (L n) ∩ K).Nonempty}
  have fin : A.Finite := by
    apply Set.Finite.of_finite_image _ injL.injOn
    exact (hg.finite_lift_traces cov L cL pL kc).subset (by rintro _ ⟨n,hn,rfl⟩; exact ⟨⟨n,rfl⟩,hn⟩)
  obtain ⟨n,hn⟩ := (fin.union (fin.image Neg.neg |>.union (finite_singleton 0))).exists_notMem
  have n0 : n ≠ 0 := fun e => hn (Or.inr (Or.inr e))
  have avoid (m : ℤ) (hm : -m ∉ A) :
      Disjoint ((d^m : ℂ ≃ₜ ℂ) '' K) (range w) := by
    apply disjoint_left.mpr
    rintro x ⟨y,hy,rfl⟩ ⟨s,hs⟩
    apply hm
    refine ⟨y,⟨s,?_⟩,hy⟩
    change (d^(-m)) (w s) = y
    rw [hs,zpow_neg,Homeomorph.inv_apply,(d^m).symm_apply_apply]
  have na : n ∉ A := fun h => hn (Or.inl h)
  have nna : -n ∉ A := fun h => hn (Or.inr (Or.inl ⟨-n,h,neg_neg n⟩))
  let H := ((d^n : ℂ ≃ₜ ℂ) '' K ∪ range v) ∪ (d^(-n) : ℂ ≃ₜ ℂ) '' K
  have off : Disjoint H (range w) :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨avoid n nna,apart⟩,avoid (-n) (by simpa using na)⟩
  have vmem (m : ℤ) : v (0+m) ∈ (d^m : ℂ ≃ₜ ℂ) '' K :=
    ⟨v 0,kv,deck_zpow_step d sv m 0⟩
  have hcon : IsPreconnected H := by
    apply IsPreconnected.union (v (0+(-n:ℤ)))
      (Or.inr (mem_range_self _)) (vmem (-n)) _ (kcon.image _ (d^(-n)).continuous.continuousOn)
    exact IsPreconnected.union (v (0+n)) (vmem n) (mem_range_self _)
      (kcon.image _ (d^n).continuous.continuousOn) (isPreconnected_range cv)
  have up : u (t+n) ∈ H := Or.inl (Or.inl ⟨u t,ku,deck_zpow_step d su n t⟩)
  have down : u (t+(-n:ℤ)) ∈ H := Or.inr ⟨u t,ku,deck_zpow_step d su (-n) t⟩
  obtain ⟨F,cf,fo,zero,_,_⟩ := proper_line_signed_coordinate (hg.lift_closed_embedding cov cw pw (inj w cw pw))
  have zt : F (u t) = 0 := (zero _).mp tw
  have signs := surface_lift_crossing_sign cov.isLocalHomeomorph hf cross cu pu cf fo
    (fun z hz => by obtain ⟨s,hs⟩ := (zero z).mpr hz; exact ⟨s,(pw s).symm.trans (congrArg p hs)⟩) zt
  have nonzero (z : ℂ) (hz : z ∈ H) : F z ≠ 0 := fun ez => disjoint_left.mp off hz ((zero z).mpr ez)
  have impossible {a b : ℝ} (ha : u a ∈ H) (hb : u b ∈ H) (ht : t ∈ Ioo a b) : False := by
    obtain ⟨s,_,ne,zs⟩ := surface_paired_interior cf cu hcon nonzero ha hb ht zt signs
    exact ne (unique tw ((zero _).mpr zs))
  rcases n0.lt_or_gt with neg|pos
  · have nr : (n:ℝ) < 0 := by exact_mod_cast neg
    exact impossible up down ⟨by linarith,by push_cast; linarith⟩
  · have nr : (0:ℝ) < n := by exact_mod_cast pos
    exact impossible down up ⟨by push_cast; linarith,by linarith⟩

/-- Freely homotopic parametrized simple curves with a transverse meeting
on a planar covering have a lift with a repeated crossing. -/
theorem _root_.Surface.Curves.Move.planar_repeat_hit {S : Type} [TopologicalSpace S] [T2Space S]
    {p : ℂ → S} (cov : IsCoveringMap p) (surj : Surjective p) {f g : ℝ → S}
    (hf : Simple f) (hg : Simple g) (cross : CrossesLocally (range f) (range g))
    (mv : Move ∅ f g)
    (inj : ∀ w : ℝ → ℂ, Continuous w → (∀ t, p (w t) = g t) → Injective w)
    (hit : (range f ∩ range g).Nonempty) :
    ∃ u w : ℝ → ℂ, Continuous u ∧ Continuous w ∧
      (∀ t, p (u t) = f t) ∧ (∀ t, p (w t) = g t) ∧
      ∃ s t, s ≠ t ∧ u s ∈ range w ∧ u t ∈ range w := by
  obtain ⟨z,⟨s,hs⟩,t,ht⟩ := hit
  obtain ⟨y,hy⟩ := surj (g t)
  obtain ⟨v,⟨_,pv⟩,_⟩ := cov.existsUnique_continuousMap_lifts (⟨g,hg.cont⟩ : C(ℝ,S)) t y hy
  have proj (t : ℝ) : p (v t) = g t := congrFun pv t
  obtain ⟨d,over,step⟩ := periodic_lift_deck cov hg.period v.continuous proj
  obtain ⟨u,_,pu,su⟩ := mv.common_deck cov hf.cont hf.period v.continuous proj d over step
  obtain ⟨w,cw,pw,a,b,ne,ha,hb⟩ := common_deck_repeat_hit cov hf hg cross
    u.continuous v.continuous pu proj inj d over su step ⟨z,⟨s,hs⟩,t,ht⟩
  exact ⟨u,w,u.continuous,cw,pu,pw,a,b,ne,ha,hb⟩

/-- The repeated-crossing conclusion also holds for unoriented free
homotopy: reversing the reference parameter never changes its trace. -/
theorem _root_.Surface.Curves.Free.planar_repeat_hit {S : Type} [TopologicalSpace S] [T2Space S]
    {p : ℂ → S} (cov : IsCoveringMap p) (surj : Surjective p) {f g : ℝ → S}
    (hf : Simple f) (hg : Simple g) (cross : CrossesLocally (range f) (range g))
    (free : Free ∅ f g)
    (inj : ∀ w : ℝ → ℂ, Continuous w → (∀ t, p (w t) = g t) → Injective w)
    (hit : (range f ∩ range g).Nonempty) :
    ∃ u w : ℝ → ℂ, Continuous u ∧ Continuous w ∧
      (∀ t, p (u t) = f t) ∧ (∀ t, p (w t) = g t) ∧
      ∃ s t, s ≠ t ∧ u s ∈ range w ∧ u t ∈ range w := by
  rcases free_iff.mp free with mv|mv
  · exact mv.planar_repeat_hit cov surj hf hg cross inj hit
  have gr : Simple (fun t => g (-t)) := ⟨hg.cont.comp continuous_neg,period_rev hg.period,by
    intro s t eq
    obtain ⟨n,hn⟩ := hg.inj (-s) (-t) eq
    exact ⟨-n,by push_cast; linarith⟩⟩
  have ran : ∀ {T : Type} (a : ℝ → T), range (fun t => a (-t)) = range a := by
    intro T a
    ext x
    constructor
    · rintro ⟨t,rfl⟩; exact ⟨-t,rfl⟩
    · rintro ⟨t,rfl⟩; exact ⟨-t,by simp⟩
  have inj' (w : ℝ → ℂ) (cw : Continuous w) (pw : ∀ t, p (w t) = g (-t)) : Injective w := by
    have i := inj (fun t => w (-t)) (cw.comp continuous_neg) (fun t => by simpa using pw (-t))
    intro a b he
    have ne : -a = -b := i (by simpa using he)
    linarith
  obtain ⟨u,w,cu,cw,pu,pw,a,b,ne,ha,hb⟩ := mv.planar_repeat_hit cov surj hf gr
    (by rwa [ran]) inj' (by rwa [ran])
  exact ⟨u,fun t => w (-t),cu,cw.comp continuous_neg,pu,fun t => by simpa using pw (-t),
    a,b,ne,by rwa [ran],by rwa [ran]⟩

/-- Among simple closed curves on a simply connected covering,
injectivity of lifts survives oriented free homotopy. -/
theorem _root_.Surface.Curves.Move.injective_lifts {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
    [SimplyConnectedSpace T] [LocallyPathConnectedSpace T] {p : T → S}
    (cov : IsCoveringMap p) {f g : ℝ → S} (hf : Simple f) (hg : Simple g)
    (mv : Move ∅ f g)
    (inj : ∀ w : ℝ → T, Continuous w → (∀ t, p (w t) = g t) → Injective w)
    {u : ℝ → T} (cu : Continuous u) (pu : ∀ t, p (u t) = f t) : Injective u := by
  obtain ⟨d,over,step⟩ := periodic_lift_deck cov hf.period cu pu
  obtain ⟨v,_,pv,sv⟩ := mv.symm.common_deck cov hg.cont hg.period cu pu d over step
  intro s t eq
  obtain ⟨n,nt⟩ := hf.inj s t ((pu s).symm.trans ((congrArg p eq).trans (pu t)))
  have fixed : (d^n) (u t) = u t := by rw [deck_zpow_step d step,← nt,eq]
  have ident := deck_eq_id_of_fixed cov (d^n) (deck_zpow_over d over n) fixed
  have z : v (0+n) = v 0 := (deck_zpow_step d sv n 0).symm.trans (ident _)
  have zn := inj v v.continuous pv z
  have n0 : (n:ℝ) = 0 := by linarith
  rwa [n0,add_zero] at nt

/-- Injectivity of lifts depends only on the unoriented free
homotopy class of a simple closed curve. -/
theorem _root_.Surface.Curves.Free.injective_lifts {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
    [SimplyConnectedSpace T] [LocallyPathConnectedSpace T] {p : T → S}
    (cov : IsCoveringMap p) {f g : ℝ → S} (hf : Simple f) (hg : Simple g)
    (free : Free ∅ f g)
    (inj : ∀ w : ℝ → T, Continuous w → (∀ t, p (w t) = g t) → Injective w)
    {u : ℝ → T} (cu : Continuous u) (pu : ∀ t, p (u t) = f t) : Injective u := by
  rcases free_iff.mp free with mv|mv
  · exact mv.injective_lifts cov hf hg inj cu pu
  have gr : Simple (fun t => g (-t)) := ⟨hg.cont.comp continuous_neg,period_rev hg.period,by
    intro s t eq
    obtain ⟨n,hn⟩ := hg.inj (-s) (-t) eq
    exact ⟨-n,by push_cast; linarith⟩⟩
  apply mv.injective_lifts cov hf gr _ cu pu
  intro w cw pw a b eq
  have i := inj (fun t => w (-t)) (cw.comp continuous_neg) (fun t => by simpa using pw (-t))
  have ne : -a = -b := i (by simpa using eq)
  linarith

end Surface.Covering
end
