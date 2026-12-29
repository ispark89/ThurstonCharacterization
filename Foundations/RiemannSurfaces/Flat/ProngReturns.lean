/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.GeneralEndpoints
public import Foundations.RiemannSurfaces.Flat.FirstReturn
public import Mathlib.Data.Set.Card

/-! First-return critical trajectories. Finite prong count, rather than
merely countability, follows by testing any finite family of terminal
rays at one common remaining time. -/

@[expose] public section
open Complex Surface Surface.FiniteType Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P J : Set X} {q : QuadraticDifferential P}
  {D : Set ℂ} {f : ℂ → X}

/-- A trajectory starting on the transversal, without a second hit, and
ending at a fixed singular point in finite time. -/
structure CriticalDeparture (D : Set ℂ) (f : ℂ → X) (J : Set X) (x : ℝ) (p : X) where
  T : ℝ
  pos : 0 < T
  domain : ∀ t ∈ Ico 0 T, verticalPoint x t ∈ D
  start : f (verticalPoint x 0) ∈ J
  free : ∀ t ∈ Ioo 0 T, f (verticalPoint x t) ∉ J
  limit : Tendsto (fun t => f (verticalPoint x t)) (𝓝[<] T) (𝓝 p)

namespace CriticalDeparture
variable {x y : ℝ} {p : X} (A : CriticalDeparture D f J x p)
  (B : CriticalDeparture D f J y p)

/-- At a regular collision with the same direction the germs propagate all
the way back to the first departure. No-return then identifies the starting
points and determines the time. -/
theorem same_start (od : IsOpen D) (nd : NaturalDevelopment q D f)
    {a b : ℝ} (ha : a ∈ Ioo 0 A.T) (hb : b ∈ Ioo 0 B.T)
    (ev : f =ᶠ[𝓝 (verticalPoint x a)] (f ∘ fun z =>
      verticalPoint y b+(z-verticalPoint x a))) :
    a = b ∧ f (verticalPoint x 0) = f (verticalPoint y 0) := by
  let τ := fun z : ℂ => verticalPoint y b+(1:ℂ)*(z-verticalPoint x a)
  have action (t : ℝ) : τ (verticalPoint x t) = verticalPoint y (b+(t-a)) := by
    simp [τ,verticalPoint]; ring
  let m := max 0 (a-b)
  have ma : m ≤ a := max_le ha.1.le (by linarith [hb.1])
  have m0 : 0 ≤ m := le_max_left _ _
  let E := verticalPoint x '' Icc m a
  have conn : IsPreconnected E := isPreconnected_Icc.image (verticalPoint x) (verticalPoint_continuous x).continuousOn
  have sub : E ⊆ D := by
    rintro _ ⟨t,ht,rfl⟩
    exact A.domain _ ⟨m0.trans ht.1,ht.2.trans_lt ha.2⟩
  have map : MapsTo τ E D := by
    rintro _ ⟨t,ht,rfl⟩
    rw [action]
    apply B.domain
    have lm := le_max_right (0:ℝ) (a-b)
    exact ⟨by linarith [ht.1, lm],by linarith [ht.2,hb.2]⟩
  have eq := (nd.propagate_affine_germ od (s := 1) (by simp)
    (by simpa only [one_mul] using ev) conn
    (show verticalPoint x a ∈ E from ⟨a,⟨ma,le_rfl⟩,rfl⟩) sub map
    (show verticalPoint x m ∈ E from ⟨m,⟨le_rfl,ma⟩,rfl⟩)).eq_of_nhds
  change f (verticalPoint x m) = f (τ (verticalPoint x m)) at eq
  rw [action] at eq
  rcases lt_trichotomy a b with ab|ab|ab
  · have mm : m = 0 := max_eq_left (by linarith)
    rw [mm,show b+(0-a) = b-a by ring] at eq
    exact (B.free _ ⟨by linarith,by linarith [ha.1,hb.2]⟩ (eq ▸ A.start)).elim
  · rw [show m = 0 by simp [m,ab],show b+(0-a) = 0 by linarith] at eq
    exact ⟨ab,eq⟩
  · have mm : m = a-b := max_eq_right (by linarith)
    rw [mm,show b+(a-b-a)=0 by ring] at eq
    exact (A.free _ ⟨by linarith,by linarith [ha.2,hb.1]⟩ (eq.symm ▸ B.start)).elim

omit [T2Space X] in
/-- A terminal ray eventually lies in a cone coordinate and satisfies the
exact squared-coordinate formula there. -/
theorem tail (C : ConeCoordinate q p) (od : IsOpen D) (nd : NaturalDevelopment q D f)
    (sing : p ∈ singularSet q) :
    ∃ a ∈ Ico 0 A.T, ∀ t ∈ Ioo a A.T,
      f (verticalPoint x t) ∈ C.surfaceDomain ∧
      C.squaredCoord (f (verticalPoint x t)) = -(((A.T-t:ℝ):ℂ)^2) := by
  have ev := A.limit (C.surfaceDomain_open.mem_nhds C.surfaceDomain_mem)
  obtain ⟨δ,dpos,ball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ev)
  let a := max 0 (A.T-δ/2)
  have aT : a < A.T := max_lt A.pos (by linarith)
  have a0 : 0 ≤ a := le_max_left _ _
  have seg (t : ℝ) (ht : t ∈ Ioo a A.T) :
      verticalPoint x t ∈ D ∧ f (verticalPoint x t) ∈ C.surfaceDomain ∧ f (verticalPoint x t) ≠ p := by
    have dom := A.domain t ⟨a0.trans ht.1.le,ht.2⟩
    have near : dist t A.T < δ := by
      rw [Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
      have := (le_max_right (0:ℝ) (A.T-δ/2)).trans_lt ht.1
      linarith
    exact ⟨dom,ball near ht.2,fun e => nd.avoids_singularSet dom (e.symm ▸ sing)⟩
  refine ⟨a,⟨a0,aT⟩,fun t ht => ⟨(seg t ht).2.1,?_⟩⟩
  exact C.terminal_power od nd aT seg A.limit t ht

/-- A meeting at the same positive remaining time on two terminal tails
has the positive sign: reversing the horizontal coordinate would give
opposite derivatives of the squared cone coordinate. -/
theorem terminal_hit (C : ConeCoordinate q p) (od : IsOpen D) (nd : NaturalDevelopment q D f)
    {a b r : ℝ} (rp : 0 < r) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a < A.T-r) (hb : b < B.T-r)
    (ea : ∀ t ∈ Ioo a A.T, C.squaredCoord (f (verticalPoint x t)) = -(((A.T-t:ℝ):ℂ)^2))
    (eb : ∀ t ∈ Ioo b B.T, C.squaredCoord (f (verticalPoint y t)) = -(((B.T-t:ℝ):ℂ)^2))
    (hit : f (verticalPoint x (A.T-r)) = f (verticalPoint y (B.T-r))) :
    f (verticalPoint x 0) = f (verticalPoint y 0) := by
  let u := A.T-r
  let v := B.T-r
  have ui : u ∈ Ioo 0 A.T := ⟨ha0.trans_lt ha,by dsimp [u]; linarith⟩
  have vi : v ∈ Ioo 0 B.T := ⟨hb0.trans_lt hb,by dsimp [v]; linarith⟩
  obtain ⟨s,ss,ev⟩ := nd.match_germs nd od od
    (A.domain u (Ioo_subset_Ico_self ui)) (B.domain v (Ioo_subset_Ico_self vi)) hit
  rcases sq_eq_one_iff.mp ss with hs|hs
  · exact (A.same_start B od nd ui vi (by simpa only [hs,one_mul] using ev)).2
  · let τ := fun z : ℂ => verticalPoint y v+s*(z-verticalPoint x u)
    have act (t : ℝ) : τ (verticalPoint x (u+t)) = verticalPoint y (v-t) := by
      simp [τ,hs,verticalPoint]; ring
    have ct : Continuous (fun t : ℝ => verticalPoint x (u+t)) :=
      (verticalPoint_continuous x).comp (continuous_const.add continuous_id)
    have near : ∀ᶠ t : ℝ in 𝓝 0, f (verticalPoint x (u+t)) = f (verticalPoint y (v-t)) := by
      have e : (fun t : ℝ => verticalPoint x (u+t)) 0 = verticalPoint x u := by simp
      filter_upwards [ct.continuousAt.tendsto (e.symm ▸ ev)] with t ht
      have eh : f (verticalPoint x (u+t)) = f (τ (verticalPoint x (u+t))) := by
        simp only [mem_preimage,mem_ofPred_eq,add_zero,Function.comp_apply] at ht
        exact ht
      exact eh.trans (congrArg f (act t))
    obtain ⟨δ,dp,ball⟩ := Metric.eventually_nhds_iff.mp near
    let t := min (δ/2) (min (r/2) ((v-b)/2))
    have tp : 0 < t := lt_min (by linarith) (lt_min (by linarith) (by dsimp [v] at *; linarith))
    have td : t ≤ δ/2 := min_le_left _ _
    have tr : t ≤ r/2 := (min_le_right _ _).trans (min_le_left _ _)
    have tb : t ≤ (v-b)/2 := (min_le_right _ _).trans (min_le_right _ _)
    have eq := ball (y := t) (by rw [Real.dist_eq,sub_zero,abs_of_pos tp]; linarith)
    have aa := ea (u+t) ⟨by linarith,by dsimp [u]; linarith⟩
    have bb := eb (v-t) ⟨by linarith,by linarith [vi.2]⟩
    rw [eq,bb] at aa
    have re := congrArg Complex.re aa
    simp only [neg_re,pow_two,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] at re
    dsimp [u,v] at re
    nlinarith

end CriticalDeparture


/-- At most finitely many distinct departures from an injective section
can arrive at one cone point before hitting the section again.
A common sampling time exists for any finite family, and the resulting
sample points inject into the roots of a polynomial of degree n. -/
theorem finite_critical_departures (od : IsOpen D) (nd : NaturalDevelopment q D f)
    {p : X} (C : ConeCoordinate q p) (sing : p ∈ singularSet q)
    {S : Set ℝ} (inj : InjOn (fun x => f (verticalPoint x 0)) S) :
    {x ∈ S | Nonempty (CriticalDeparture D f J x p)}.Finite := by
  classical
  by_contra! inf
  obtain ⟨s,sub,card⟩ := inf.exists_subset_card_eq (C.n+1)
  have ne : s.Nonempty := Finset.card_pos.mp (by omega)
  let A (x : s) : CriticalDeparture D f J x p :=
    Classical.choice (sub x.property).2
  choose a ai tail using fun x : s => (A x).tail C od nd sing
  obtain ⟨x,_,xmin⟩ := Finset.exists_min_image (Finset.univ : Finset s)
    (fun x => (A x).T - a x) (by
      obtain ⟨x,hx⟩ := ne
      exact ⟨⟨x,hx⟩,Finset.mem_univ _⟩)
  let r := ((A x).T-a x)/2
  have rp : 0 < r := by dsimp [r]; linarith [(ai x).2]
  have ar (y : s) : a y < (A y).T-r := by
    have low := xmin y (Finset.mem_univ y)
    dsimp [r] at *
    linarith [(ai x).2]
  let sample (y : s) : X := f (verticalPoint y ((A y).T-r))
  have sec (y : s) := tail y ((A y).T-r) ⟨ar y,by linarith⟩
  let v (y : s) : ℂ := C.ζ (C.e.val (sample y))
  have root (y : s) : v y ^ C.n = -((r:ℂ)^2) := by
    have h := (sec y).2
    simpa [v,sample,ConeCoordinate.squaredCoord] using h
  have vinj : Function.Injective v := by
    intro y z eq
    apply Subtype.ext
    apply inj (sub y.property).1 (sub z.property).1
    have meet := C.surfaceCoord_inj (sec y).1 (sec z).1 eq
    exact (A y).terminal_hit (A z) C od nd rp (ai y).1 (ai z).1 (ar y) (ar z)
      (fun t ht => (tail y t ht).2) (fun t ht => (tail z t ht).2) meet
  let poly : Polynomial ℂ := Polynomial.X^C.n - Polynomial.C (-((r:ℂ)^2))
  have pn : poly ≠ 0 := Polynomial.X_pow_sub_C_ne_zero C.pos _
  have subroot : (Finset.univ.image v) ⊆ poly.roots.toFinset := by
    intro w hw
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hw
    rw [Multiset.mem_toFinset,Polynomial.mem_roots pn]
    change Polynomial.eval (v y) poly = 0
    simp [poly,root]
  have cnt := (Finset.card_le_card subroot).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots_X_pow_sub_C C.pos (-((r:ℂ)^2))))
  rw [Finset.card_image_of_injective _ vinj,Finset.card_univ,Fintype.card_coe,card] at cnt
  omega

/-- Finite union over the zeros and marked points. -/
theorem finite_all_critical_departures [CompactSpace X] [ConnectedSpace X]
    (nz : ∃ x, x ∉ q.zeroLocus) (od : IsOpen D) (nd : NaturalDevelopment q D f)
    {S : Set ℝ} (inj : InjOn (fun x => f (verticalPoint x 0)) S) :
    {x ∈ S | ∃ p ∈ singularSet q, Nonempty (CriticalDeparture D f J x p)}.Finite := by
  classical
  have fin := singularSet_finite nz
  apply (fin.biUnion (fun p _ =>
    finite_critical_departures od nd (Classical.choice (coneCoordinate_of_nonzero nz p)) ‹p ∈ singularSet q› inj)).subset
  rintro x ⟨hx,p,hp,h⟩
  exact mem_iUnion₂.mpr ⟨p,hp,hx,h⟩

end RiemannSurface.Flat
