/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import DouadyHubbard.Section01
public import DouadyHubbard.ParallelCounting
public import Foundations.TeichmullerSpaces.Iterate
public import Foundations.TeichmullerSpaces.CommonPower
public import Foundations.TeichmullerSpaces.VectorEstimate
public import DouadyHubbard.Section05
public import Foundations.TeichmullerSpaces.MarkedPullback

@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon
/-!
# DH §8, pp. 286–288. Decay on the selected multicurve

The printed Proposition 8.2 omits the spectral hypothesis used both in
its proof and on p. 288. We state it explicitly, for the selected matrix
only. D is an upper bound for the one-step distance so that the same C
works later along the orbit. We use an extra gap width in the cutoff.
-/
open Surface Thurston Set Matrix
noncomputable section
namespace DouadyHubbard
open Surface

def gapWidth (d m : ℕ) (D : ℝ) : ℝ := m * (Real.log d + 2 * D)
def gapBound (p : ℕ) (J : ℝ) : ℝ := cutoff + (((p - 3 : ℕ) : ℝ) + 1) * J

/-- A relaxed uniform error. At most p d^m punctures are involved.
Taking half the lower bound for the length threshold avoids endpoint issues. -/
def fillingError (d p m : ℕ) (B : ℝ) : ℝ :=
  2 / Real.pi + ((p : ℝ) * (d : ℝ)^m + 1) / ((d : ℝ)^m * Real.exp (-B) / 2)

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [CompactSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} (F : ThurstonMap S)
local instance metricSection08 : MetricSpace (TeichmullerSpace S F.P) := teichMetric F

def curveMax {n : ℕ} (Γ : Multicurve P n) (x : TeichmullerSpace S P) : ℝ :=
  sSup (range fun i => logWeight x (Γ.curve i))

omit [CompactSpace S] in
theorem le_curveMax {n : ℕ} (Γ : Multicurve P n) (x : TeichmullerSpace S P) (i : Fin n) :
    logWeight x (Γ.curve i) ≤ curveMax Γ x :=
  le_csSup (finite_range _).bddAbove ⟨i, rfl⟩

omit [CompactSpace S] in
theorem curveMax_lt {n : ℕ} (Γ : Multicurve P n) (x : TeichmullerSpace S P) {a : ℝ}
    (h : ∀ i, logWeight x (Γ.curve i) < a) : curveMax Γ x < a := by
  let v := fun i => logWeight x (Γ.curve i)
  have hn : (range v).Nonempty := ⟨_, ⟨0, Γ.nonempty⟩, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (finite_range v).exists_maximalFor id _ hn
  refine lt_of_le_of_lt (csSup_le hn ?_) (h i)
  intro y hy
  exact le_of_not_gt fun lt => lt.not_ge (hi hy lt.le)

omit [CompactSpace S] in
theorem selected_max (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P)
    {n : ℕ} {b : ℝ} (Γ : Multicurve F.P n) (sel : Selected x b Γ) :
    curveMax Γ x = W x := by
  let i : Fin n := ⟨0, Γ.nonempty⟩
  apply le_antisymm
  · apply csSup_le (show (range fun j => logWeight x (Γ.curve j)).Nonempty from ⟨_, i, rfl⟩)
    rintro _ ⟨j, rfl⟩
    exact weight_le_W F.sphere F.pcf hp (Γ.essential j) x
  · apply csSup_le (show (spectrumW x).Nonempty from ⟨_, Γ.curve i, Γ.essential i, rfl⟩)
    rintro _ ⟨C, hc, rfl⟩
    rcases le_total b (logWeight x C) with h|h
    · obtain ⟨j, hj⟩ := sel.2 C hc h
      exact (isotopic_weight hj x).le.trans (le_curveMax Γ x j)
    · exact h.trans ((sel.1 i).trans (le_curveMax Γ x i))

omit [CompactSpace S] in
theorem above_threshold (x : TeichmullerSpace S P) {b : ℝ}
    (pos : 0 ≤ b) (h : b < W x) : (spectrumW x ∩ Ici b).Nonempty := by
  rcases (spectrumW x).eq_empty_or_nonempty with e|ne
  · rw [W, e, Real.sSup_empty] at h
    exact (h.not_ge pos).elim
  by_contra hn
  exact h.not_ge (csSup_le ne fun w hw => le_of_not_gt fun hw' => hn ⟨w, hw, hw'.le⟩)

def invLengths {n : ℕ} (Γ : Multicurve P n) (x : TeichmullerSpace S P) (i : Fin n) : ℝ :=
  Real.exp (logWeight x (Γ.curve i))

open Collar
open scoped Manifold ContDiff

/-- Keep the finite bound on the particular family of disjoint curves
upstairs. Here N is allowed to overestimate the number of filled points. -/
def FillingControl (L v row : ℝ) (N : ℕ) : Prop :=
  0 < L ∧ L < shortLimit ∧
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : T2Space X) (_ : T2Space Y) (_ : ChartedSpace ℂ X) (_ : ChartedSpace ℂ Y)
      (_ : IsManifold 𝓘(ℂ) ω X) (_ : IsManifold 𝓘(ℂ) ω Y)
      (P : Finset X) (j : Filling Y P) (C : Cover X) (D : Cover Y)
      (g : ClosedGeodesic C),
      0 < P.card ∧ P.card ≤ N ∧ g.Simple ∧ v = 1 / g.length ∧
      (∀ t : Finset (ClosedGeodesic D), Parallel j g t → t.card ≤ P.card + 1) ∧
      ∀ s, ∀ a : Fin s → ClosedGeodesic D, ShortList j g L a →
        (∑ k, 1 / (a k).length) ≤ row

theorem FillingControl.estimate {L v row : ℝ} {N : ℕ}
    (h : FillingControl L v row N) :
    v ≤ row + (2 / Real.pi + ((N : ℝ) + 1) / L) := by
  obtain ⟨pos, small, X, Y, tx, ty, hx, hy, cx, cy, mx, my, P, j, C, D, g,
    hp, count, simple, rfl, cap, matchesList⟩ := h
  obtain ⟨s, a, short, _, _, lower, _⟩ := theorem_7_1_of_count j hp g simple D pos small cap
  have hcount : (P.card : ℝ) ≤ N := by exact_mod_cast count
  have le := div_le_div_of_nonneg_right (add_le_add_left hcount 1) pos.le
  linarith [matchesList s a short]

attribute [local instance] GeodesicModel.topology GeodesicModel.hausdorff
  GeodesicModel.charted GeodesicModel.analytic

omit [CompactSpace S] [T2Space S] [ConnectedSpace S] [SecondCountableTopology S]
    [OrientedSurface S] in
/-- A row counts components, not classes after filling. Partition the
short list by its chosen column, then inject each fiber into the actual
finite set of components. Unused components contribute nonnegative terms. -/
theorem row_comparison {n s : ℕ} (Γ : StableMulticurve F n) (i : Fin n)
    (w : Fin n → ℝ) (pos : ∀ j, 0 ≤ w j) (v : Fin s → ℝ)
    (col : Fin s → Fin n) (component : Fin s → Set S)
    (inj : Function.Injective component)
    (mem : ∀ k, component k ∈ Γ.lifts (col k))
    (iso : ∀ k, CurveIsotopic F.P (component k) (Γ.curve i))
    (eq : ∀ k, v k = (1 / (Γ.degree (col k) (component k) : ℝ)) * w (col k)) :
    ∑ k, v k ≤ (Γ.matrix *ᵥ w) i := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ col, Matrix.mulVec, dotProduct]
  apply Finset.sum_le_sum
  intro j _
  let I := Finset.univ.filter (fun k => col k = j)
  let terms (C : Set S) := (1 / (Γ.degree j C : ℝ)) * w j
  have sub : I.image component ⊆
      (Γ.lifts j).filter (fun C => CurveIsotopic F.P C (Γ.curve i)) := by
    intro C hc
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
    have hj : col k = j := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨hj ▸ mem k, iso k⟩
  unfold StableMulticurve.matrix
  rw [Finset.sum_mul]
  refine le_trans (b := ∑ C ∈ I.image component, terms C) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg sub fun C _ _ =>
      mul_nonneg (by positivity) (pos j))
  rw [Finset.sum_image inj.injOn]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro k hk
  exact (eq k).trans (by rw [(Finset.mem_filter.mp hk).2])

/-- Factor out the choice of columns. It suffices to include every
sufficiently short projected class, even if the columns were selected
at an earlier point in Teichmüller space. -/
theorem match_short (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P)
    {n : ℕ} (Γ : StableMulticurve F n) {L : ℝ} (tiny : L ≤ shortLimit)
    (chosen : ∀ E, EssentialCurve F.P E → geodesicLength x E < L →
      ∃ j, CurveIsotopic F.P E (Γ.curve j))
    (i : Fin n) (D : Set S) (e : EssentialCurve (F.f ⁻¹' F.P) D)
    (short : geodesicLength (F.fullPullback x) D < L)
    (base : CurveIsotopic F.P (Γ.curve i) D) :
    ∃ (j : Fin n) (C : Set S), C ∈ Γ.lifts j ∧ CurveIsotopic F.P C (Γ.curve i) ∧
      CurveIsotopic (F.f ⁻¹' F.P) C D ∧
      1 / geodesicLength (F.fullPullback x) D =
        1 / (Γ.degree j C : ℝ) * invLengths Γ.toMulticurve x j := by
  obtain ⟨E, he, lift⟩ := projects_short F hp x e (short.trans (by linarith [shortLimit_pos]))
  obtain ⟨_, ⟨k, hk, _, eq⟩, _⟩ := full_lift_geometry F hp x he lift
  have high : geodesicLength x E < L := by
    rw [eq] at short
    exact (le_mul_of_one_le_left (length_pos F hp x he).le
      ((Nat.one_le_cast (α := ℝ)).mpr hk)).trans_lt short
  obtain ⟨j, hj⟩ := chosen E he high
  obtain ⟨z, hz, link⟩ := full_component_transport F lift hj
  let C := connectedComponentIn (F.f ⁻¹' Γ.curve j) z
  have iso : CurveIsotopic F.P C (Γ.curve i) := by
    obtain ⟨u, hu, im⟩ := link
    exact CurveIsotopic.trans ⟨u, hu.mono F.P_subset_preimage, im⟩ base.symm
  have mem := (Γ.mem_lifts j C).mpr ⟨⟨z, hz, rfl⟩, iso.symm.essential (Γ.essential i)⟩
  refine ⟨j, C, mem, iso, link, ?_⟩
  let p := (Γ.essential j).1.some.symm 1
  have key : geodesicLength (F.fullPullback x) C =
      (Γ.degree j C : ℝ) * geodesicLength x (Γ.curve j) := by
    rw [← Γ.fiber_card j C mem p p.property]
    exact (full_component_formula F hp x (Γ.essential j) hz p.property).2
  rw [← isotopic_length link, key, invLengths, logWeight, Real.exp_neg,
    Real.exp_log (length_pos F hp x (Γ.essential j)), one_div, one_div, mul_inv]

omit [CompactSpace S] in
/-- Test whether every curve shorter than a fixed threshold belongs to
the chosen family. This uses only the open gap, not its minimality. -/
theorem chosen_of_gap (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P)
    {J b L : ℝ} (gap : LowestGap (spectrumW x) cutoff J b)
    (threshold : L ≤ Real.exp (J-b))
    {n : ℕ} (Γ : StableMulticurve F n) (sel : Selected x b Γ.toMulticurve) :
    ∀ E, EssentialCurve F.P E → geodesicLength x E < L →
      ∃ j, CurveIsotopic F.P E (Γ.curve j) := by
  intro E he lt
  apply sel.2 E he
  rcases gap.2.2.1 _ ⟨E,he,rfl⟩ with low|high
  · unfold logWeight at low
    linarith [(Real.log_lt_iff_lt_exp (length_pos F hp x he)).mpr (lt.trans_le threshold)]
  exact high

omit [CompactSpace S] in
theorem gap_length {J b : ℝ} (x : TeichmullerSpace S F.P)
    (gap : LowestGap (spectrumW x) cutoff J b) (move : Real.log F.degree ≤ J) :
    F.degree * Real.exp (-b) ≤ Real.exp (J-b) ∧ Real.exp (J-b) ≤ shortLimit := by
  have p : 0 < (F.degree : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) F.degree_ge_two)
  constructor
  · apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_mul p.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  · apply (Real.le_log_iff_exp_le shortLimit_pos).mp
    have h := gap.2.1
    unfold cutoff at h
    linarith

/-- An admissible one-step row at any point, with its own finite
counting certificate. The stable multicurve may contain extra columns. -/
theorem controlled_row (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P)
    {L : ℝ} (pos : 0 < L) (lt : L < shortLimit)
    {n : ℕ} (Γ : StableMulticurve F n)
    (chosen : ∀ E, EssentialCurve F.P E → geodesicLength x E < L →
      ∃ j, CurveIsotopic F.P E (Γ.curve j)) (i : Fin n) :
    FillingControl L (invLengths Γ.toMulticurve (F.sigma x) i)
      ((Γ.matrix *ᵥ invLengths Γ.toMulticurve x) i) (F.P.ncard * F.degree) := by
  obtain ⟨A, B, R, j, mark, classes, class_of_iso⟩ := External.filling_models F.sphere
    F.preimage_finite hp F.P_subset_preimage (F.fullPullback x)
  have card := deleted_count F.preimage_finite F.P_subset_preimage A B j mark
  have larger := Set.ncard_lt_ncard (strict_preimage F hp) F.preimage_finite
  have size := preimage_count F
  obtain ⟨g, hg, ig⟩ := A.straightens _ (Γ.essential i)
  have len : geodesicLength (F.sigma x) (Γ.curve i) = g.length := by
    rw [F.sigma_factorization, Function.comp_apply]
    exact (isotopic_length ig _).trans (A.realizes _ hg).2
  refine ⟨pos, lt, A.X, B.X, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, R, j, A.cover, B.cover, g,
    by omega, by omega, hg, ?_, ?_, ?_⟩
  · rw [invLengths, logWeight, len, Real.exp_neg, Real.exp_log g.pos, one_div]
  · intro t ht
    have sharp := parallel_count_on_sphere F.sphere F.preimage_finite F.P_subset_preimage
      A B classes class_of_iso hg ht
    have removed := Set.ncard_sdiff_add_ncard_of_subset F.P_subset_preimage F.preimage_finite
    omega
  intro s a list
  have simple (k : Fin s) : (a k).Simple := by
    apply ClosedGeodesic.simple_of_noCrossing
    intro cross
    have bound := HyperbolicSurface.self_crossing_bound B.X B.cover _ cross
    linarith [list.short k, shortLimit_pos]
  have pick (k : Fin s) : ∃ (c : Fin n) (C : Set S),
      C ∈ Γ.lifts c ∧ CurveIsotopic F.P C (Γ.curve i) ∧
      CurveIsotopic (F.f ⁻¹' F.P) C (B.curve (a k)) ∧
      1 / (a k).length = 1 / (Γ.degree c C : ℝ) * invLengths Γ.toMulticurve x c := by
    have ed : EssentialCurve (F.f ⁻¹' F.P) (B.curve (a k)) ∧
        geodesicLength (F.fullPullback x) (B.curve (a k)) = (a k).length :=
      B.realizes _ (simple k)
    have total := match_short F hp x Γ lt.le chosen i _ ed.1
      (ed.2.trans_lt (list.short k))
      (ig.trans ((classes _ _ hg (simple k)).mp (list.same k)))
    rwa [ed.2] at total
  choose col comp info using pick
  have inj : Function.Injective comp := by
    intro k l eq
    apply list.distinct
    have h := (info k).2.2.1
    rw [eq] at h
    exact External.geodesic_unique inferInstance inferInstance _ _
      (class_of_iso _ _ (simple k) (simple l) (h.symm.trans (info l).2.2.1))
  exact row_comparison F Γ i _ (fun _ => (Real.exp_pos _).le) _ col comp inj
    (fun k => (info k).1) (fun k => (info k).2.1) (fun k => (info k).2.2.2)

/-- The comparison before iteration. The marked set in the source of
the covering is the full preimage. The isotopy in the filling takes
place relative to the smaller set. -/
theorem filling_row_control (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P)
    {J b L : ℝ} (gap : LowestGap (spectrumW x) cutoff J b)
    (move : Real.log F.degree + 2 * dist x (F.sigma x) ≤ J)
    (pos : 0 < L) (small : L < F.degree * Real.exp (-b))
    {n : ℕ} (Γ : StableMulticurve F n) (sel : Selected x b Γ.toMulticurve)
    (i : Fin n) :
    FillingControl L (invLengths Γ.toMulticurve (F.sigma x) i)
      ((Γ.matrix *ᵥ invLengths Γ.toMulticurve x) i) (F.P.ncard * F.degree) := by
  obtain ⟨le,lt⟩ := gap_length F x gap (by linarith [dist_nonneg (x := x) (y := F.sigma x)])
  exact controlled_row F hp x pos (small.trans_le (le.trans lt)) Γ
    (chosen_of_gap F hp x gap (small.le.trans le) Γ sel) i

/-- Change the index of the marked quotient along an actual equality of
marked sets. The metric may have been chosen via a different map, so use
its intrinsic extremal-distance formula in the hypothesis. -/
theorem filling_row_control_transport {P : Set S} (marks : F.P = P)
    (hp : 3 ≤ P.ncard) (x y : TeichmullerSpace S P)
    (graph : PullbackRel F.f x y) {J b L : ℝ} (gap : LowestGap (spectrumW x) cutoff J b)
    (move : Real.log F.degree + 2 * extremalDistance x y ≤ J)
    (pos : 0 < L) (small : L < F.degree * Real.exp (-b))
    {n : ℕ} (Γ : Multicurve P n) (sel : Selected x b Γ)
    (Δ : StableMulticurve F n) (same : Δ.curve = Γ.curve) (i : Fin n) :
    FillingControl L (invLengths Γ y i)
      ((Δ.matrix *ᵥ invLengths Γ x) i) (P.ncard * F.degree) := by
  subst P
  have e := (F.sigma_graph x y).mp graph
  subst y
  have idΓ : Δ.toMulticurve = Γ := by
    cases Γ
    cases Δ with
    | mk M _ _ _ _ _ _ =>
      cases M
      simp only at same
      subst_vars
      rfl
  subst Γ
  rw [← teichMetric_dist F] at move
  exact filling_row_control F hp x gap move pos small Δ sel i

/-- Geometric identification on pp. 287–288. Use the branched
cover G realizing the iterate, identify the short geodesics upstairs
by Proposition 8.1(b) for G, and count each of their contributions
using the sheet number. This statement involves no spectral estimates. -/
theorem iterated_filling_control (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P)
    {m : ℕ} (_hm : 0 < m) {D b B : ℝ} (hd : dist x (F.sigma x) ≤ D)
    (gap : LowestGap (spectrumW x) cutoff (gapWidth F.degree m D) b)
    (hb : b ≤ B) {n : ℕ} (Γ : StableMulticurve F n)
    (sel : Selected x b Γ.toMulticurve)
    (G : ThurstonMap S) (Δ : StableMulticurve G n)
    (map : G.f = F.f^[m]) (_localDeg : G.localDegree = fun z => F.iterateDegree z m)
    (deg : G.degree = F.degree ^ m) (marks : G.P = F.P) (same : Δ.curve = Γ.curve)
    (i : Fin n) :
    FillingControl ((F.degree : ℝ)^m * Real.exp (-B) / 2)
      (invLengths Γ.toMulticurve (F.sigma^[m] x) i)
      ((Δ.matrix *ᵥ invLengths Γ.toMulticurve x) i) (F.P.ncard * F.degree ^ m) := by
  have p : 0 < (F.degree : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) F.degree_ge_two)
  have graph : PullbackRel G.f x (F.sigma^[m] x) := map.symm ▸ iterate_graph F m x
  have orbit (k : ℕ) : dist x (F.sigma^[k] x) ≤ (k : ℝ) * D := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul]
      refine (dist_triangle _ (F.sigma^[k] x) _).trans (add_le_add ih ?_)
      rw [← Function.iterate_succ_apply' F.sigma k x, Function.iterate_succ_apply]
      exact le_trans (by simpa using ((sigma_nonexpanding F).iterate k).dist_le_mul x (F.sigma x)) hd
  have move : Real.log G.degree + 2 * extremalDistance x (F.sigma^[m] x) ≤
      gapWidth F.degree m D := by
    rw [deg, Nat.cast_pow, Real.log_pow, ← teichMetric_dist F, gapWidth]
    linarith [orbit m]
  have small : (F.degree : ℝ)^m * Real.exp (-B) / 2 < G.degree * Real.exp (-b) := by
    rw [deg, Nat.cast_pow]
    exact lt_of_lt_of_le (half_lt_self (by positivity))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hb)) (by positivity))
  rw [← deg]
  exact filling_row_control_transport G marks hp x _ graph gap move (by positivity) small
    Γ.toMulticurve sel Δ same i

/-- Combine the geometry with Lemma 1.1 and Theorem 7.1. -/
theorem reciprocal_estimate (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P)
    {m : ℕ} (hm : 0 < m) {D b B : ℝ} (hd : dist x (F.sigma x) ≤ D)
    (gap : LowestGap (spectrumW x) cutoff (gapWidth F.degree m D) b)
    (hb : b ≤ B) {n : ℕ} (Γ : StableMulticurve F n)
    (sel : Selected x b Γ.toMulticurve) :
    ∀ i, invLengths Γ.toMulticurve (F.sigma^[m] x) i ≤
      (Γ.matrix ^ m *ᵥ invLengths Γ.toMulticurve x) i + fillingError F.degree F.P.ncard m B := by
  obtain ⟨G, Δ, h, e, d, p, same, mat⟩ := lemma_1_1 F Γ hm
  intro i
  have r := (iterated_filling_control F hp x hm hd gap hb Γ sel G Δ h e d p same i).estimate
  simpa only [mat, Nat.cast_mul, Nat.cast_pow, fillingError] using r

/-- Supplying the gap explicitly allows other proofs to use the very same
family of isotopy classes, including the endpoint convention. -/
def DecayAt (m : ℕ) (D C : ℝ) (x : TeichmullerSpace S F.P) : Prop :=
  ∃ (b : ℝ) (n : ℕ) (Γ : StableMulticurve F n),
    LowestGap (spectrumW x) cutoff (gapWidth F.degree m D) b ∧ b ≤ C ∧
    Selected x b Γ.toMulticurve ∧ curveMax Γ.toMulticurve x = W x ∧
    (Γ.radius < 1 → curveMax Γ.toMulticurve (F.sigma^[m] x) < curveMax Γ.toMulticurve x)

theorem decay_at (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P)
    {m : ℕ} (hm : 0 < m) {D : ℝ} (hd : dist x (F.sigma x) ≤ D)
    (rows : ∀ n, ∀ Γ : StableMulticurve F n, Γ.radius < 1 →
      ∀ i, (∑ j, (Γ.matrix ^ m) i j) < (1 / 2 : ℝ))
    {C : ℝ} (pos : 0 ≤ C)
    (bc : gapBound F.P.ncard (gapWidth F.degree m D) ≤ C)
    (kc : 2 * fillingError F.degree F.P.ncard m
      (gapBound F.P.ncard (gapWidth F.degree m D)) < Real.exp C)
    (large : C < W x) : DecayAt F m D C x := by
  have hd0 := dist_nonneg.trans hd
  have hd1 : 1 < (F.degree : ℝ) := by exact_mod_cast F.degree_ge_two
  have logpos := Real.log_pos hd1
  have mj : Real.log F.degree + 2 * D ≤ gapWidth F.degree m D :=
    le_mul_of_one_le_left (by linarith) (Nat.one_le_cast.mpr hm)
  have jp : 0 < gapWidth F.degree m D := by linarith
  obtain ⟨b, gap, hb⟩ := length_gap F hp x jp
  have le : b ≤ C := hb.trans bc
  have ne := above_threshold x pos large
  obtain ⟨n, Γ, sel⟩ := proposition_8_1_a F hp x gap (by linarith)
    (ne.mono (inter_subset_inter_right _ (Ici_subset_Ici.mpr le)))
  have eq := selected_max F hp x Γ.toMulticurve sel
  refine ⟨b, n, Γ, gap, le, sel, eq, fun hs => ?_⟩
  have h := vector_decreases Γ.matrix_nonneg (rows n Γ hs) (Real.exp_pos (W x))
    (kc.trans (Real.exp_lt_exp.mpr large))
    (fun j => Real.exp_le_exp.mpr
      (weight_le_W (P := F.P) F.sphere F.pcf hp (Γ.essential j) x))
    (reciprocal_estimate F hp x hm hd gap hb Γ sel)
  rw [eq]
  exact curveMax_lt _ _ fun i => Real.exp_lt_exp.mp (h i)

/-- Proposition 8.2. Uniformity over all F with the specified d and p,
including all basepoints whose displacement is bounded by D. -/
theorem proposition_8_2 (d p : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ D : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
        [ConnectedSpace X] [CompactSpace X] [ChartedSpace Plane X] [OrientedSurface X]
        (G : ThurstonMap X), G.degree = d → G.P.ncard = p → 3 ≤ G.P.ncard →
        letI := teichMetric G
        ∀ x : TeichmullerSpace X G.P, dist x (G.sigma x) ≤ D → C < W x → DecayAt G m D C x := by
  obtain ⟨m, hm, rows⟩ := common_power d p
  refine ⟨m, hm, fun D => ?_⟩
  let B := gapBound p (gapWidth d m D)
  let K := fillingError d p m B
  let C := max (max 0 B) (Real.log (2 * |K| + 1))
  have ha : 0 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hb : B ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hk : 2 * K < Real.exp C := by
    have h : 0 < 2 * |K| + 1 := by positivity
    have h' : 2 * |K| + 1 ≤ Real.exp C :=
      (Real.log_le_iff_le_exp h).mp (le_max_right _ _)
    linarith [le_abs_self K]
  refine ⟨C, ha, ?_⟩
  intro X _ _ _ _ _ _ _ G deg pts hp
  let := teichMetric G
  intro x hd large
  exact decay_at G hp x hm hd (rows X G deg pts) ha
    (by rw [deg, pts]; exact hb) (by rw [deg, pts]; exact hk) large

end DouadyHubbard
