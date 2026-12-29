/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.ConeAngles
public import Foundations.RiemannSurfaces.Flat.GeodesicPolygons
public import Foundations.RiemannSurfaces.Flat.FiniteEndpoint
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section
open Complex Set Filter Topology Surface Surface.FiniteType
open scoped Manifold ContDiff Real
noncomputable section
namespace RiemannSurface.Flat.ConeFan

/-! Local Euclidean triangles at a zero of a quadratic differential.
For a zero of order m let n = m+2. The local natural coordinate is
multi-valued, but its square is ζ^n. We glue 2n isosceles right triangles
at the apex in the ζ-coordinate. Their closed charts on the first
quadrant are explicit, including the radial seams and the common apex. -/

/-- Closed right triangle with vertices 0, R, iR. -/
def triangle (R : ℝ) : Set ℂ :=
  {w | 0 ≤ w.re ∧ 0 ≤ w.im ∧ w.re+w.im ≤ R}

/-- The rotation taking one radial side to the next in the ζ-plane. -/
def rot (n : ℕ) : ℂ := exp (2*π*I/((2*n : ℕ):ℂ))

/-- A parameterization of each closed triangle by its Euclidean model. -/
def face (n j : ℕ) (w : ℂ) : ℂ :=
  (rot n)^j * w ^ ((2:ℂ)/n)

variable {n : ℕ} (hn : 0 < n)
include hn

theorem primitive : IsPrimitiveRoot (rot n) (2*n) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

theorem rot_pow : rot n ^ n = -1 := by
  have h : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold rot
  rw [← exp_natCast_mul,show (n:ℂ)*(2*π*I/((2*n:ℕ):ℂ)) = π*I by push_cast; field_simp]
  exact exp_pi_mul_I

theorem face_pow (j : ℕ) (w : ℂ) :
    (face n j w)^n = (-1:ℂ)^j * w^2 := by
  have h : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold face
  rw [mul_pow,← pow_mul,mul_comm j n,pow_mul,rot_pow hn,← cpow_mul_nat,div_mul_cancel₀ _ h,
    Complex.cpow_ofNat]

theorem face_even_pow (j : ℕ) (w : ℂ) :
    (face n j w)^(2*n) = (w^2)^2 := by
  rw [Nat.mul_comm,pow_mul,face_pow hn,mul_pow,← pow_mul,mul_comm j 2,pow_mul]
  simp

theorem face_zero (j : ℕ) : face n j 0 = 0 := by
  have h : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [face,Complex.zero_cpow (div_ne_zero (by norm_num : (2:ℂ) ≠ 0) h)]

theorem face_ne_zero (j : ℕ) {w : ℂ} (hw : w ≠ 0) : face n j w ≠ 0 := by
  intro hz
  have eq := face_even_pow hn j w
  rw [hz,zero_pow (by omega : 2*n ≠ 0)] at eq
  exact pow_ne_zero _ (pow_ne_zero _ hw) eq.symm

theorem seam (j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    face n j (I*r) = face n (j+1) r := by
  have h : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hI : I ^ ((2:ℂ)/n) = rot n := by
    rw [cpow_def_of_ne_zero I_ne_zero,log_I]
    unfold rot
    congr 1
    push_cast
    field_simp
  rw [face,face,mul_ofReal_cpow _ hr,hI,pow_succ,mul_assoc]

theorem wrap {r : ℝ} (hr : 0 ≤ r) :
    face n (2*n-1) (I*r) = face n 0 r := by
  rw [seam hn _ hr, Nat.sub_add_cancel (by omega : 1 ≤ 2*n),face,face,
    (primitive hn).pow_eq_one,pow_zero]

theorem face_continuous (j : ℕ) {w : ℂ} (hw : 0 ≤ w.re) :
    ContinuousAt (face n j) w := by
  have he : 0 < ((2:ℂ)/n).re := by
    rw [show (2:ℂ)/n = ((2/(n:ℝ):ℝ):ℂ) by push_cast; rfl,ofReal_re]
    positivity
  exact continuousAt_const.mul (continuousAt_cpow_const_of_re_pos (.inl hw) he)

theorem face_injective (j : ℕ) {R : ℝ} : InjOn (face n j) (triangle R) := by
  intro a ha b hb eq
  have sq : a^2 = b^2 := by
    have p := congrArg (fun z : ℂ => z^n) eq
    simp only [face_pow hn] at p
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0)) p
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
  · exact e
  · rw [e] at ha ⊢
    have r : 0 ≤ (-b).re := ha.1
    have i : 0 ≤ (-b).im := ha.2.1
    simp only [neg_re,neg_im] at r i
    exact Complex.ext (by rw [neg_re]; linarith [hb.1]) (by rw [neg_im]; linarith [hb.2.1])

/-- Even the open radial wedges do not overlap. -/
theorem face_disjoint {j k : Fin (2*n)} {a b : ℂ}
    (ar : 0 < a.re) (ai : 0 < a.im) (br : 0 ≤ b.re) (bi : 0 ≤ b.im)
    (eq : face n j a = face n k b) : j = k ∧ a = b := by
  have p := congrArg (fun z : ℂ => z^(2*n)) eq
  simp only [face_even_pow hn] at p
  have sq : a^2 = b^2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp p with e|e
    · exact e
    · have h := congrArg Complex.im e
      simp only [sq,neg_im,mul_im] at h
      nlinarith [mul_pos ar ai,mul_nonneg br bi]
  have ab : a = b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
    · exact e
    · rw [e,neg_re] at ar; linarith
  subst b
  have nz : a ≠ 0 := by intro h; simp [h] at ar
  have cp : a ^ ((2:ℂ)/n) ≠ 0 := by
    intro h
    exact face_ne_zero hn j nz (by simp [face,h])
  exact ⟨Fin.ext ((primitive hn).pow_inj j.isLt k.isLt (mul_right_cancel₀ cp eq)),rfl⟩

/-- Exact coverage of the ζ-plane by the finitely many closed wedges.
The fourth power identity avoids any choice of an argument at the seam. -/
theorem cover_wedges (z : ℂ) :
    ∃ (j : Fin (2*n)) (w : ℂ), 0 ≤ w.re ∧ 0 ≤ w.im ∧
      face n j w = z ∧ ‖w‖^2 = ‖z‖^n := by
  by_cases hz : z = 0
  · subst z
    exact ⟨⟨0,by omega⟩,0,le_rfl,le_rfl,face_zero hn _,by simp [zero_pow hn.ne']⟩
  have aux : ∃ u : ℂ, 0 ≤ u.im ∧ u^2 = (z^n)^2 ∧ ‖u‖ = ‖z‖^n := by
    by_cases h : 0 ≤ (z^n).im
    · exact ⟨z^n,h,rfl,norm_pow z n⟩
    · exact ⟨-(z^n),by rw [neg_im]; linarith,neg_sq _,by rw [norm_neg,norm_pow]⟩
  obtain ⟨u,hu,us,un⟩ := aux
  let w := u ^ (2⁻¹:ℂ)
  have ws : w^2 = u := by
    unfold w
    rw [← cpow_mul_nat]
    norm_num
  have wn : ‖w‖^2 = ‖z‖^n := by rw [← norm_pow,ws,un]
  have p : face n 0 w ^ (2*n) = z^(2*n) := by
    rw [face_even_pow hn,ws,us,← pow_mul,mul_comm n 2]
  have pn : face n 0 w ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega : 2*n ≠ 0)] at p
    exact pow_ne_zero _ hz p.symm
  have pow : (z / face n 0 w) ^ (2*n) = 1 := by
    rw [div_pow,p,div_self (pow_ne_zero _ hz)]
  let : NeZero (2*n) := ⟨by omega⟩
  obtain ⟨j,hj,e⟩ := (primitive hn).eq_pow_of_pow_eq_one pow
  refine ⟨⟨j,hj⟩,w,?_,?_,?_,wn⟩
  · unfold w; rw [cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  · unfold w; rw [cpow_inv_two_im_eq_sqrt hu]; exact Real.sqrt_nonneg _
  · have q := (eq_div_iff pn).mp e
    simpa [face] using q

theorem cover_neighborhood {R : ℝ} (hr : 0 < R) :
    ∀ᶠ z in 𝓝 (0:ℂ), ∃ j : Fin (2*n), z ∈ face n j '' triangle R := by
  have ct : Continuous (fun z : ℂ => ‖z‖ ^ n) := continuous_norm.pow _
  have small : ∀ᶠ z in 𝓝 (0:ℂ), ‖z‖^n < (R/2)^2 :=
    ct.continuousAt.eventually (gt_mem_nhds (by simp [zero_pow hn.ne']; positivity))
  filter_upwards [small] with z hz
  obtain ⟨j,w,wr,wi,eq,wn⟩ := cover_wedges hn z
  have b : ‖w‖ < R/2 := by nlinarith [norm_nonneg w]
  exact ⟨j,w,⟨wr,wi,by linarith [w.re_le_norm,w.im_le_norm]⟩,eq⟩

omit hn in
theorem face_differentiable (j : ℕ) {w : ℂ} (hw : 0 ≤ w.re) (ne : w ≠ 0) :
    DifferentiableAt ℂ (face n j) w := by
  have slit : w ∈ slitPlane := by
    rcases lt_or_eq_of_le hw with h|h
    · exact Or.inl h
    · exact Or.inr (fun i => ne (Complex.ext h.symm i))
  exact (((hasDerivAt_id' w).cpow_const (c := (2:ℂ)/n) slit).const_mul ((rot n)^j)).differentiableAt

omit hn in
/-- The actual pullback of the normal form on each triangle is
±dw², so every straight edge has the Euclidean speed. -/
theorem face_pullback (m j : ℕ) {w : ℂ} (hw : 0 ≤ w.re) (ne : w ≠ 0) :
    ((((m+2:ℕ):ℂ)/2)^2 * (face (m+2) j w)^m) * (deriv (face (m+2) j) w)^2 =
      (-1:ℂ)^j := by
  let f := face (m+2) j
  have pos : 0 < m+2 := by omega
  have df := (face_differentiable (n := m+2) j hw ne).hasDerivAt
  have eq : (fun x => f x ^ (m+2)) = (fun x : ℂ => (-1:ℂ)^j * x^2) :=
    funext (face_pow pos j)
  have der := (df.fun_pow (m+2)).deriv
  change deriv (fun x => f x ^ (m+2)) w = ((m+2:ℕ):ℂ)*f w^(m+2-1)*deriv f w at der
  rw [eq,(((hasDerivAt_id' w).fun_pow 2).const_mul ((-1:ℂ)^j)).deriv] at der
  have d : ((m+2:ℕ):ℂ)*f w^(m+1)*deriv f w = (-1:ℂ)^j*(2*w) := by
    simpa using der.symm
  apply mul_left_cancel₀ (show 4*f w^(m+2) ≠ 0 from
    mul_ne_zero (by norm_num) (pow_ne_zero _ (face_ne_zero pos j ne)))
  change 4*f w^(m+2) * ((((m+2:ℕ):ℂ)/2)^2 * (f w)^m * (deriv f w)^2) = _
  calc
    _ = (((m+2:ℕ):ℂ)*f w^(m+1)*deriv f w)^2 := by rw [pow_succ,pow_succ]; ring
    _ = 4*f w^(m+2)*(-1:ℂ)^j := by
      rw [d,show f w^(m+2) = (-1:ℂ)^j * w^2 from face_pow pos j w]
      ring

omit hn in
theorem small_faces (m : ℕ) {U : Set ℂ} (hU : U ∈ 𝓝 (0:ℂ)) :
    ∃ R > 0, ∀ j : Fin (2*(m+2)), MapsTo (face (m+2) j) (triangle R) U := by
  have pos : 0 < m+2 := by omega
  have ev : ∀ᶠ w in 𝓝 (0:ℂ), ∀ j : Fin (2*(m+2)), face (m+2) j w ∈ U := by
    apply Filter.eventually_all.mpr
    intro j
    have ct := face_continuous pos j (w := 0) le_rfl
    exact ct (by rwa [face_zero pos])
  obtain ⟨ε,he,ball⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨ε/2,by linarith,?_⟩
  intro j w hw
  apply ball _ j
  rw [dist_zero_right]
  have k := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_nonneg hw.1,abs_of_nonneg hw.2.1] at k
  linarith [hw.2.2]

omit hn

section Incidence
variable {N : ℕ} [NeZero N]

/-- Face j has the apex and the two consecutive boundary vertices j,j+1. -/
def vertex (p : Fin N × Fin 3) : Option (Fin N) :=
  if p.2 = 0 then none else some (if p.2 = 1 then p.1 else p.1 + 1)

/-- The directed edges, starting at each vertex. Left summands
are radial and right summands are boundary edges. -/
def edge (p : Fin N × Fin 3) : Fin N ⊕ Fin N :=
  if p.2 = 0 then .inl p.1 else if p.2 = 1 then .inr p.1 else .inl (p.1 + 1)

theorem edge_card (e : Fin N ⊕ Fin N) :
    (Finset.univ.filter (fun p : Fin N × Fin 3 => edge p = e)).card =
      if e ∈ Finset.univ.map Function.Embedding.inr then 1 else 2 := by
  rcases e with e|e
  · have eq : Finset.univ.filter (fun p : Fin N × Fin 3 => edge p = Sum.inl e) =
        {(e,0),(e-1,2)} := by
      ext ⟨j,i⟩
      fin_cases i <;> rw [Finset.mem_filter] <;> simp [edge,eq_sub_iff_add_eq]
    rw [eq]
    simp
  · have eq : Finset.univ.filter (fun p : Fin N × Fin 3 => edge p = Sum.inr e) =
        {(e,1)} := by
      ext ⟨j,i⟩
      fin_cases i <;> rw [Finset.mem_filter] <;> simp [edge]
    rw [eq]
    simp

def point (R : ℝ) (i : Fin 3) : ℂ :=
  if i = 0 then 0 else if i = 1 then R else I*R

/-- The triangle fan as a finite Euclidean polygon triangulation. -/
def triangulation (N : ℕ) [NeZero N] {R : ℝ} (hr : 0 < R) :
    PolygonTriangulation (Option (Fin N)) (Fin N ⊕ Fin N) (Fin N) where
  vertex := vertex
  edge := edge
  boundaryV := Finset.univ.map Function.Embedding.some
  boundaryE := Finset.univ.map Function.Embedding.inr
  point _ := point R
  distinct _ := by simp [point,hr.ne']
  incidence := edge_card
  boundary_cycle := by simp

theorem disk_euler (N : ℕ) :
    (Fintype.card (Option (Fin N)) : ℝ) - Fintype.card (Fin N ⊕ Fin N) +
      Fintype.card (Fin N) = 1 := by
  simp

theorem apex_angle {R : ℝ} (hr : 0 < R) (j : Fin N) :
    (triangulation N hr).angle (j,0) = 1/2 := by
  have eq : EuclideanGeometry.angle (R:ℂ) 0 (I*R) = π/2 := by
    rw [EuclideanGeometry.angle,← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [Complex.inner]
  change EuclideanGeometry.angle (point R (0+1)) (point R 0) (point R (0+2)) / π = 1/2
  norm_num [point]
  rw [eq]
  field_simp [Real.pi_ne_zero]

theorem total_apex_angle {R : ℝ} (hr : 0 < R) :
    (triangulation N hr).totalAngle none = (N:ℝ)/2 := by
  unfold PolygonTriangulation.totalAngle
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  have term (j : Fin N) : (∑ i : Fin 3,
      if (triangulation N hr).vertex (j,i) = none then (triangulation N hr).angle (j,i) else 0)
      = 1/2 := by
    rw [Fin.sum_univ_three,apex_angle hr j]
    norm_num [triangulation,vertex]
  simp_rw [term]
  simp
  ring

end Incidence

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  {P : Set X}

/-- A neighborhood triangulated by a finite fan of embedded right
triangles in one atlas chart. The boundary edges are straight in the
Euclidean coordinates of the faces. The signed pullback is specified
for the whole closed face except the apex, including all open edges. -/
structure LocalFan (q : QuadraticDifferential P) (p : X) where
  order : ℕ
  R : ℝ
  positive : 0 < R
  e : Coordinate X
  chart : p ∈ e.val.source
  g : Fin (2*(order+2)) → ℂ → X
  apex : ∀ j, g j 0 = p
  ct : ∀ j, ContinuousOn (g j) (triangle R)
  inj : ∀ j, InjOn (g j) (triangle R)
  disjoint : ∀ (j k) (a b : ℂ), a ∈ triangle R → b ∈ triangle R →
    0 < a.re → 0 < a.im → g j a = g k b → j = k ∧ a = b
  cyclic : ∀ (j : Fin (2*(order+2))) (r : ℝ), 0 ≤ r → g j (I*r) = g (j+1) r
  covers : ∀ r : ℝ, 0 < r → ∀ᶠ y in 𝓝 p, ∃ j, y ∈ g j '' triangle r
  src : ∀ j, MapsTo (g j) (triangle R) e.val.source
  pullback : ∀ j, ∀ w ∈ triangle R, w ≠ 0 →
    DifferentiableAt ℂ (e.val ∘ g j) w ∧
    q.coeff e (e.val (g j w)) * (deriv (e.val ∘ g j) w)^2 = (-1:ℂ)^(j.val)

  model : ∃ C : ConeCoordinate q p, C.n = order+2 ∧
    ∀ j, ∀ w ∈ triangle R, g j w ∈ C.surfaceDomain ∧
      C.squaredCoord (g j w) = (-1:ℂ)^(j.val) * w^2

/-- A closed square in one Euclidean sector, based at its apex. -/
def square (r : ℝ) : Set ℂ := {w | w.re ∈ Icc 0 r ∧ w.im ∈ Icc 0 r}

theorem triangle_subset_square (r : ℝ) : triangle r ⊆ square r :=
  fun z hz => ⟨⟨hz.1,by linarith [hz.2.1,hz.2.2]⟩,⟨hz.2.1,by linarith [hz.1,hz.2.2]⟩⟩

theorem square_subset_triangle {r R : ℝ} (le : 2*r ≤ R) : square r ⊆ triangle R :=
  fun z hz => ⟨hz.1.1,hz.2.1,by linarith [hz.1.2,hz.2.2]⟩

theorem LocalFan.square_covers {q : QuadraticDifferential P} {p : X}
    (L : LocalFan q p) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y in 𝓝 p, ∃ j, y ∈ L.g j '' square r := by
  filter_upwards [L.covers r hr] with y hy
  obtain ⟨j,hj⟩ := hy
  exact ⟨j,image_mono (triangle_subset_square r) hj⟩

theorem finite_seam (m : ℕ) (j : Fin (2*(m+2))) {r : ℝ} (hr : 0 ≤ r) :
    face (m+2) j (I*r) = face (m+2) (j+1 : Fin (2*(m+2))) r := by
  by_cases h : j.val+1 < 2*(m+2)
  · rw [Fin.val_add_one_of_lt' h]
    exact seam (by omega) _ hr
  · have hv : j.val = 2*(m+2)-1 := by omega
    have hi : (1 : Fin (2*(m+2))).val = 1 := by simp; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add,hi,show j.val+1 = 2*(m+2) by omega,Nat.mod_self,hv]
    exact wrap (by omega) hr

/-- A genuine fan in the target Riemann surface is obtained by composing
the explicit normal-form wedges with an analytic inverse chart. -/
theorem localFan_of_germs (q : QuadraticDifferential P)
    (nz : ∀ (e : Coordinate X) (a : ℂ), a ∈ e.val.target → ¬∀ᶠ z in 𝓝 a, q.coeff e z = 0) {p : X} (hp : p ∉ P) :
    Nonempty (LocalFan q p) := by
  let e : Coordinate X := ⟨chartAt ℂ p,chart_mem_atlas _ _⟩
  have ep : p ∈ e.val.source := mem_chart_source _ _
  have et := e.val.map_source ep
  obtain ⟨m,F,aF,F0,dn,eq⟩ := unmarked_normal_coordinate_of_nonzero_germ q e (e.val p) et
    (by rwa [e.val.left_inv ep]) (nz e _ et)
  let d := aF.hasStrictDerivAt.hasStrictFDerivAt_equiv dn
  let o := d.toOpenPartialHomeomorph F
  have os : e.val p ∈ o.source := d.mem_toOpenPartialHomeomorph_source
  have ot := o.map_source os
  have ev : ∀ᶠ w in 𝓝 (e.val p), w ∈ e.val.target ∧
      AnalyticAt ℂ F w ∧ deriv F w ≠ 0 ∧
      (w ≠ e.val p → q.coeff e w = (((m+2:ℕ):ℂ)/2)^2 * (F w)^m * (deriv F w)^2) :=
    (show ∀ᶠ w in 𝓝 (e.val p), w ∈ e.val.target from e.val.open_target.mem_nhds et).and
      (aF.eventually_analyticAt.and ((aF.deriv.continuousAt.eventually_ne dn).and
        (eventually_nhdsWithin_iff.mp eq)))
  obtain ⟨δ,hδ,ball⟩ := Metric.eventually_nhds_iff.mp ev
  let V := o.target ∩ o.symm ⁻¹' Metric.ball (e.val p) δ
  have vo : IsOpen V := o.symm.continuousOn.isOpen_inter_preimage o.open_target Metric.isOpen_ball
  have oi : o.symm 0 = e.val p := by
    rw [← F0]
    exact o.left_inv os
  have v0 : 0 ∈ V := ⟨by rw [← F0]; exact ot,by
    change o.symm 0 ∈ Metric.ball (e.val p) δ; rw [oi]; exact Metric.mem_ball_self hδ⟩
  let G := e.val.symm ∘ o.symm
  have pn : 0 < m+2 := by omega
  have src (z : ℂ) (hz : z ∈ V) : G z ∈ e.val.source := e.val.map_target (ball hz.2).1
  have eg (z : ℂ) (hz : z ∈ V) : e.val (G z) = o.symm z := e.val.right_inv (ball hz.2).1
  have g0 : G 0 = p := by change e.val.symm (o.symm 0) = p; rw [oi,e.val.left_inv ep]
  have gi : InjOn G V := by
    intro x hx y hy he
    exact o.symm.injOn hx.1 hy.1 ((eg x hx).symm.trans ((congrArg e.val he).trans (eg y hy)))
  have gc (z : ℂ) (hz : z ∈ V) : ContinuousAt G z :=
    (e.val.symm.continuousAt (ball hz.2).1).comp (o.symm.continuousAt hz.1)
  obtain ⟨R,hr,sub⟩ := small_faces m (vo.mem_nhds v0)
  let g := fun j : Fin (2*(m+2)) => G ∘ face (m+2) j
  refine ⟨{order := m
           R := R
           positive := hr
           e := e
           chart := ep
           g := g
           apex := ?_
           ct := ?_
           inj := ?_
           disjoint := ?_
           cyclic := ?_
           covers := ?_
           src := fun j w hw => src _ (sub j hw)
           pullback := ?_
           model := ?_}⟩
  · intro j
    exact (congrArg G (face_zero pn j)).trans g0
  · intro j w hw
    exact ((gc _ (sub j hw)).comp (face_continuous pn j hw.1)).continuousWithinAt
  · intro j
    exact gi.comp (face_injective pn j) (sub j)
  · intro j k a b ha hb ar ai e
    exact face_disjoint pn ar ai hb.1 hb.2.1 (gi (sub j ha) (sub k hb) e)
  · intro j r h
    exact congrArg G (finite_seam m j h)
  · intro r rp
    have ct : ContinuousAt (F ∘ e.val) p := aF.continuousAt.comp (e.val.continuousAt ep)
    have lim : Tendsto (F ∘ e.val) (𝓝 p) (𝓝 0) := by
      rw [← F0]
      exact ct
    filter_upwards [lim.eventually (cover_neighborhood pn rp),e.val.open_source.mem_nhds ep,
      e.val.continuousAt ep (o.open_source.mem_nhds os)] with y hy h1 h2
    obtain ⟨j,w,hw,eq⟩ := hy
    refine ⟨j,w,hw,?_⟩
    change G (face (m+2) j w) = y
    rw [eq]
    change e.val.symm (o.symm (o (e.val y))) = y
    rw [o.left_inv h2,e.val.left_inv h1]
  · intro j w hw ne
    let f := face (m+2) j
    have now : f w ∈ V := sub j hw
    have derivF := (ball now.2).2.2.1
    have inv : HasDerivAt o.symm (deriv F (o.symm (f w)))⁻¹ (f w) :=
      o.hasDerivAt_symm now.1 derivF (ball now.2).2.1.differentiableAt.hasDerivAt
    have df : DifferentiableAt ℂ f w := face_differentiable j hw.1 ne
    have ev : (e.val ∘ g j) =ᶠ[𝓝 w] (o.symm ∘ f) :=
      (show ∀ᶠ u in 𝓝 w, f u ∈ V from df.continuousAt (vo.mem_nhds now)).mono
        (fun u hu => eg _ hu)
    have dg : HasDerivAt (e.val ∘ g j) ((deriv F (o.symm (f w)))⁻¹ * deriv f w) w :=
      (inv.comp w df.hasDerivAt).congr_of_eventuallyEq ev
    have invF : F (o.symm (f w)) = f w := o.right_inv now.1
    have nz : o.symm (f w) ≠ e.val p := by
      intro h
      apply face_ne_zero pn j ne
      exact invF.symm.trans ((congrArg F h).trans F0)
    refine ⟨dg.differentiableAt,?_⟩
    rw [dg.deriv,show e.val (g j w) = o.symm (f w) from eg _ now,
      (ball now.2).2.2.2 nz,invF,mul_pow,inv_pow,← mul_assoc,mul_assoc _ ((deriv F _)^2),
      mul_inv_cancel₀ (pow_ne_zero 2 derivF),mul_one]
    exact face_pullback m j hw.1 ne

  · let C : ConeCoordinate q p :=
      { e := e
        source := ep
        V := o.source ∩ Metric.ball (e.val p) δ
        op := o.open_source.inter Metric.isOpen_ball
        center := ⟨os,Metric.mem_ball_self hδ⟩
        target := fun z hz => (ball hz.2).1
        ζ := F
        an := fun z hz => (ball hz.2).2.1
        inj := o.injOn.mono inter_subset_left
        zero := F0
        n := m+2
        pos := pn
        normal := by
          intro z hz h
          rw [(ball hz.2).2.2.2 h,show m+2-1=m+1 by omega,pow_succ]
          ring }
    refine ⟨C,rfl,?_⟩
    intro j w hw
    have now := sub j hw
    have e1 : e.val (g j w) = o.symm (face (m+2) j w) := eg _ now
    refine ⟨⟨src _ now,?_⟩,?_⟩
    · change e.val (g j w) ∈ o.source ∩ Metric.ball (e.val p) δ
      rw [e1]
      exact ⟨o.map_target now.1,now.2⟩
    · change (o (e.val (g j w)))^(m+2) = _
      rw [e1,o.right_inv now.1,face_pow pn]

theorem localFan_nonempty (q : QuadraticDifferential P)
    (closed : (Presentation.charts X).ClosedLeaves q) {p : X} (hp : p ∉ P) :
    Nonempty (LocalFan q p) :=
  localFan_of_germs q (nonzero_germ_of_closed_leaves q closed) hp

namespace LocalFan
variable {q : QuadraticDifferential P} {p : X} (L : LocalFan q p)

def polygon : PolygonTriangulation (Option (Fin (2*(L.order+2))))
    (Fin (2*(L.order+2)) ⊕ Fin (2*(L.order+2))) (Fin (2*(L.order+2))) :=
  triangulation _ L.positive

theorem totalAngle : L.polygon.totalAngle none = (L.order:ℝ)+2 := by
  rw [polygon,total_apex_angle]
  push_cast
  ring

theorem nonpositive_defect : L.polygon.defect none ≤ 0 := by
  unfold PolygonTriangulation.defect
  rw [L.totalAngle]
  simp [polygon,triangulation]

theorem small_squares {U : Set X} (u : U ∈ 𝓝 p) :
    ∃ r > 0, 2*r ≤ L.R ∧ ∀ j, MapsTo (L.g j) (square r) U := by
  have z : (0:ℂ) ∈ triangle L.R := by simp [triangle,L.positive.le]
  have ev : ∀ᶠ w in 𝓝[triangle L.R] (0:ℂ), ∀ j, L.g j w ∈ U := by
    apply Filter.eventually_all.mpr
    intro j
    exact L.ct j 0 z (by rwa [L.apex j])
  obtain ⟨ε,he,ball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ev)
  let r := min (ε/4) (L.R/2)
  have rp : 0 < r := lt_min (by linarith) (by linarith [L.positive])
  have rR : 2*r ≤ L.R := by linarith [show r ≤ L.R/2 from min_le_right _ _]
  refine ⟨r,rp,rR,?_⟩
  intro j w hw
  have b := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_nonneg hw.1.1,abs_of_nonneg hw.2.1] at b
  have dist_lt : dist w 0 < ε := by
    rw [dist_zero_right]
    linarith [hw.1.2,hw.2.2,show r ≤ ε/4 from min_le_left _ _]
  exact ball dist_lt
    (square_subset_triangle rR hw) j

end LocalFan

def squareGauge (w : ℂ) : ℝ := ‖w‖ + |w.re|

theorem squareGauge_sq (w : ℂ) :
    squareGauge (w^2) = 2*max (w.re^2) (w.im^2) := by
  unfold squareGauge
  rw [norm_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq w,mul_re]
  rcases le_total (w.re^2) (w.im^2) with h|h
  · rw [max_eq_right h,abs_of_nonpos (by nlinarith : w.re*w.re-w.im*w.im ≤ 0)]
    ring
  · rw [max_eq_left h,abs_of_nonneg (by nlinarith : 0 ≤ w.re*w.re-w.im*w.im)]
    ring

theorem squareGauge_signed (j : ℕ) (w : ℂ) :
    squareGauge ((-1:ℂ)^j*w^2) = 2*max (w.re^2) (w.im^2) := by
  have h : ((-1:ℂ)^j)^2 = 1 := by rw [← pow_mul,mul_comm j 2,pow_mul]; simp
  rcases sq_eq_one_iff.mp h with h|h
  · rw [h,one_mul,squareGauge_sq]
  · rw [h,neg_one_mul,← squareGauge_sq]; simp [squareGauge]

theorem square_compact (r : ℝ) : IsCompact (square r) := by
  have cl : IsClosed (square r) :=
    (isClosed_Icc.preimage continuous_re).inter (isClosed_Icc.preimage continuous_im)
  apply (isCompact_closedBall (0:ℂ) (2*r)).of_isClosed_subset cl
  intro w hw
  rw [Metric.mem_closedBall,dist_zero_right]
  have b := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_nonneg hw.1.1,abs_of_nonneg hw.2.1] at b
  linarith [hw.1.2,hw.2.2]


/-- Solve the squared development equation locally away from its zeros.
In the natural parameter a local branch of the square root is a translation. -/
theorem germ_square {h : ℂ → ℂ} {z : ℂ} (nz : h z ≠ 0)
    (ev : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ h w ∧ (deriv h w)^2 = 4*h w) :
    ∃ c : ℂ, ∀ᶠ w in 𝓝 z, h w = (w-c)^2 := by
  obtain ⟨r,rp,ball⟩ := Metric.eventually_nhds_iff.mp
    (ev.and (ev.self_of_nhds.1.continuousAt.eventually_ne nz))
  let k := fun y => y-deriv h y/2
  have dk (w : ℂ) (hw : w ∈ Metric.ball z r) : HasDerivAt k 0 w := by
    have a := (ball hw).1.1
    have d : deriv h w ≠ 0 := by
      intro e
      have u := (ball hw).1.2
      rw [e,zero_pow (by decide : (2:ℕ) ≠ 0)] at u
      exact (ball hw).2 ((mul_eq_zero.mp u.symm).resolve_left (by norm_num))
    have ef : (fun y => (deriv h y)^2) =ᶠ[𝓝 w] (fun y => 4*h y) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy
      exact (ball hy).1.2
    have e := ef.deriv_eq
    rw [(a.deriv.differentiableAt.hasDerivAt.fun_pow 2).deriv,
        (a.differentiableAt.hasDerivAt.const_mul 4).deriv] at e
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at e
    have d2 : deriv (deriv h) w = 2 := by
      apply mul_left_cancel₀ d
      linear_combination e / 2
    have u := (hasDerivAt_id' w).fun_sub
      (a.deriv.differentiableAt.hasDerivAt.div_const 2)
    rw [d2] at u
    simpa [k] using u
  refine ⟨k z,?_⟩
  filter_upwards [Metric.ball_mem_nhds z rp] with w hw
  have eq : k w = k z := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball z r).isPreconnected (fun y hy => (dk y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (dk y hy).deriv) hw (Metric.mem_ball_self rp)
  rw [← eq,show w-k w = deriv h w/2 by dsimp [k]; ring,div_pow,(ball hw).1.2]
  ring

/-- A nonzero level of the gauge in natural coordinates has only
horizontal and vertical boundary germs. -/
theorem gauge_aligned {h : ℂ → ℂ} {z : ℂ} {r : ℝ} (rp : 0 < r)
    (level : squareGauge (h z) = 2*r^2)
    (ev : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ h w ∧ (deriv h w)^2 = 4*h w) :
    ∀ᶠ w in 𝓝 z, squareGauge (h w) = 2*r^2 → w.re = z.re ∨ w.im = z.im := by
  have nz : h z ≠ 0 := by
    intro e
    simp [e,squareGauge,rp.ne'] at level
  obtain ⟨c,hc⟩ := germ_square nz ev
  have fixed (f : ℂ → ℝ) (cf : Continuous f) (a : ℝ) :
      ∀ᶠ w in 𝓝 z, f w = a → f w = f z := by
    by_cases e : f z = a
    · exact Eventually.of_forall (fun _ h => h.trans e.symm)
    · filter_upwards [cf.continuousAt.eventually_ne e] with w hw h
      exact (hw h).elim
  filter_upwards [hc,fixed re continuous_re (c.re+r),fixed re continuous_re (c.re-r),
    fixed im continuous_im (c.im+r),fixed im continuous_im (c.im-r)] with w h a b d e u
  rw [h,squareGauge_sq,sub_re,sub_im] at u
  have eq : max ((w.re-c.re)^2) ((w.im-c.im)^2) = r^2 := by linarith
  rcases max_choice ((w.re-c.re)^2) ((w.im-c.im)^2) with q|q
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (q.symm.trans eq) with l|l
    · exact Or.inl (a (by linarith))
    · exact Or.inl (b (by linarith))
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (q.symm.trans eq) with l|l
    · exact Or.inr (d (by linarith))
    · exact Or.inr (e (by linarith))

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X]

/-- A compact rectilinear cutout inside a prescribed neighborhood,
partitioned into closed Euclidean squares. -/
theorem square_cutout (q : QuadraticDifferential P)
    (closed : (Presentation.charts X).ClosedLeaves q) {p : X} (hp : p ∉ P)
    (U : Set X) (N : U ∈ 𝓝 p) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ p ∈ interior K ∧
      (∀ {D : Set ℂ} {f : ℂ → X}, IsOpen D → NaturalDevelopment q D f →
        ∀ z ∈ D, ∀ᶠ w in 𝓝 z, f w ∈ frontier K → w.re = z.re ∨ w.im = z.im) ∧
      ∃ (L : LocalFan q p) (r : ℝ), 0 < r ∧ 2*r ≤ L.R ∧ K = ⋃ j, L.g j '' square r := by
  obtain ⟨L⟩ := localFan_nonempty q closed hp
  obtain ⟨C,cn,model⟩ := L.model
  let W := {y : X | ∃ j, y ∈ L.g j '' triangle L.R}
  have WP : W ∈ 𝓝 p := L.covers L.R L.positive
  obtain ⟨r,rp,rR,sub⟩ := L.small_squares (inter_mem N (interior_mem_nhds.mpr WP))
  let K := ⋃ j, L.g j '' square r
  have kc : IsCompact K := isCompact_iUnion (fun j =>
    (square_compact r).image_of_continuousOn ((L.ct j).mono (square_subset_triangle rR)))
  have kU : K ⊆ U ∩ interior W := iUnion_subset (fun j => (sub j).image_subset)
  have kp : p ∈ interior K := mem_interior_iff_mem_nhds.mpr
    ((L.square_covers rp).mono (fun y h => mem_iUnion.mpr h))
  have Wd : W ⊆ C.surfaceDomain := by
    rintro _ ⟨j,w,hw,rfl⟩
    exact (model j w hw).1
  have level {y : X} (hy : y ∈ frontier K) :
      squareGauge (C.squaredCoord y) = 2*r^2 := by
    have yk : y ∈ K := kc.isClosed.closure_eq ▸ hy.1
    have yw := (kU yk).2
    have le : squareGauge (C.squaredCoord y) ≤ 2*r^2 := by
      obtain ⟨j,w,hw,e⟩ := mem_iUnion.mp yk
      rw [← e,(model j w (square_subset_triangle rR hw)).2,squareGauge_signed]
      exact mul_le_mul_of_nonneg_left
        (max_le (pow_le_pow_left₀ hw.1.1 hw.1.2 _) (pow_le_pow_left₀ hw.2.1 hw.2.2 _)) (by norm_num)
    apply le_antisymm le
    by_contra! lt
    have ct := C.squaredCoord_continuousOn.continuousAt
      (C.surfaceDomain_open.mem_nhds (Wd (interior_subset yw)))
    have cg : ContinuousAt (fun z => squareGauge (C.squaredCoord z)) y :=
      ct.norm.add (continuous_re.continuousAt.comp ct).abs
    apply hy.2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [cg.eventually (gt_mem_nhds lt),mem_interior_iff_mem_nhds.mp yw] with x hx hW
    obtain ⟨j,w,hw,e⟩ := hW
    change squareGauge (C.squaredCoord x) < 2*r^2 at hx
    rw [← e,(model j w hw).2,squareGauge_signed] at hx
    have hm : w.re^2 < r^2 ∧ w.im^2 < r^2 := max_lt_iff.mp (by linarith)
    exact mem_iUnion.mpr ⟨j,w,⟨⟨hw.1,by nlinarith [hm.1]⟩,⟨hw.2.1,by nlinarith [hm.2]⟩⟩,e⟩
  refine ⟨K,kc,kU.trans inter_subset_left,kp,?_,L,r,rp,rR,rfl⟩
  intro D f op nd z hz
  have ct := (nd.hol.mdifferentiableAt (op.mem_nhds hz)).continuousAt
  by_cases h : f z ∈ frontier K
  · have inK : f z ∈ K := kc.isClosed.closure_eq ▸ h.1
    have inC := Wd (interior_subset (kU inK).2)
    have ev : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ (C.squaredCoord ∘ f) w ∧
        (deriv (C.squaredCoord ∘ f) w)^2 = 4*(C.squaredCoord ∘ f) w := by
      filter_upwards [op.mem_nhds hz,ct (C.surfaceDomain_open.mem_nhds inC)] with w hw hC
      exact ⟨C.squaredCoord_analyticAt op nd hw hC,C.squaredCoord_deriv_sq op nd hw hC⟩
    filter_upwards [gauge_aligned rp (level h) ev] with w hw hW
    exact hw (level hW)
  · filter_upwards [ct (isClosed_frontier.isOpen_compl.mem_nhds h)] with w hw hW
    exact (hw hW).elim

end RiemannSurface.Flat.ConeFan
