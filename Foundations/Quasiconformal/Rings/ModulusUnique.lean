/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Cylinders.StripInverse
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Complex.CoveringMap

@[expose] public section
open RiemannSurface.Cylinders Surface Surface.FiniteType
/-! # Intrinsic modulus of an embedded cylinder

Exponentiation removes the ambiguity of a choice of local inverse on
a cylinder of period one. Lift this coordinate to the simply connected
source strip. Lifting in both directions rules out winding number zero.
Cauchy's integral theorem on an inner period rectangle then compares
the heights by taking the imaginary parts of the two horizontal averages. -/
open Set Complex Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace Quasiconformal.Rings
namespace ModulusComparison

variable {H L : ℝ}

private theorem op (H : ℝ) : IsOpen (strip H) := isOpen_lt continuous_im.abs continuous_const

private theorem convex (H : ℝ) : Convex ℝ (strip H) := by
  have e : strip H = imLm ⁻¹' Ioo (-(H/2)) (H/2) := by
    ext z
    exact abs_lt (a := z.im) (b := H/2)
  rw [e]
  exact (convex_Ioo _ _).linear_preimage imLm

private theorem origin (h : 0 < H) : 0 ∈ strip H := by simpa [strip] using half_pos h

private def tau := 2 * (Real.pi : ℂ) * I

private theorem tau_nz : tau ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero

private theorem exp_iff (z w : ℂ) : exp (z*tau) = exp (w*tau) ↔ ∃ n : ℤ, z = w + n := by
  rw [exp_eq_exp_iff_exists_int]
  exact exists_congr fun n => by
    change z*tau = w*tau + n*tau ↔ z = w+n
    rw [← add_mul,mul_left_inj' tau_nz]

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

private structure Param (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] (H : ℝ) where
  pos : 0 < H
  f : ℂ → X
  hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (strip H)
  deck : ∀ z ∈ strip H, ∀ w ∈ strip H, f z = f w ↔ ∃ n : ℤ, z = w + n

omit [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℂ) ω X] in
private theorem Param.patch (v : Param X L) {y : ℂ} (hy : y ∈ strip L) :
    ∃ D, IsOpen D ∧ y ∈ D ∧ D ⊆ strip L ∧ InjOn v.f D := by
  let D := strip L ∩ {z : ℂ | |z.re-y.re| < 1/2}
  refine ⟨D,(op _).inter (isOpen_lt (continuous_re.sub continuous_const).abs
    continuous_const),⟨hy,by simp⟩,inter_subset_left,?_⟩
  intro z hz w hw e
  obtain ⟨n,h⟩ := (v.deck z hz.1 w hw.1).mp e
  have he := congrArg Complex.re h
  simp only [add_re,intCast_re] at he
  obtain ⟨a,b⟩ := abs_lt.mp (show |z.re - y.re| < 1/2 from hz.2)
  obtain ⟨c,d⟩ := abs_lt.mp (show |w.re - y.re| < 1/2 from hw.2)
  have lo : (-1:ℝ) < n := by linarith
  have hi : (n:ℝ) < 1 := by linarith
  norm_cast at lo hi
  have hn : n = 0 := by omega
  simpa [hn] using h

private theorem branch (u : Param X H) (v : Param X L)
    {x y : ℂ} (hx : x ∈ strip H) (hy : y ∈ strip L) (e : v.f y = u.f x) :
    ∃ (q : ℂ → ℂ) (D : Set ℂ), q x = y ∧ DifferentiableAt ℂ q x ∧
      D ∈ 𝓝 y ∧ D ⊆ strip L ∧ InjOn v.f D ∧ ∀ᶠ t in 𝓝 x, q t ∈ D ∧ v.f (q t) = u.f t := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  let a := chartAt ℂ (v.f y)
  obtain ⟨D,o,yd,sub,inj⟩ := v.patch hy
  obtain ⟨w,eq,_,inv⟩ := local_strip_inverse o yd (v.hol.mono sub) inj
  let q := w ∘ a ∘ u.f
  have ay : v.f y ∈ a.source := mem_chart_source _ _
  have ax : u.f x ∈ a.source := e ▸ ay
  have ux := u.hol.mdifferentiableAt ((op H).mem_nhds hx)
  have d : DifferentiableAt ℂ (a ∘ u.f) x :=
    mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart (I := 𝓘(ℂ)) _).mdifferentiableAt ax).comp x ux)
  have eqx : q x = y := by simp only [q,Function.comp_apply,← e];exact eq
  have dw : DifferentiableAt ℂ w ((a ∘ u.f) x) := by
    rw [Function.comp_apply,← e]
    exact inv.self_of_nhds.1
  have dq : DifferentiableAt ℂ q x := dw.comp x d
  refine ⟨q,D,eqx,dq,o.mem_nhds yd,sub,inj,?_⟩
  have cq := dq.continuousAt
  rw [ContinuousAt,eqx] at cq
  have ca : Tendsto (a ∘ u.f) (𝓝 x) (𝓝 (a (v.f y))) := by rw [e];exact d.continuousAt
  have cy := v.hol.continuousOn.continuousAt ((op L).mem_nhds hy)
  filter_upwards [cq.eventually (o.eventually_mem yd),ca.eventually inv,
    (cy.tendsto.comp cq).eventually (a.open_source.eventually_mem ay),
    ux.continuousAt.eventually (a.open_source.eventually_mem ax)] with t mt it bt at'
  exact ⟨mt,a.injOn bt at' it.2⟩

private theorem lift (u : Param X H) (v : Param X L)
    (eq : u.f '' strip H = v.f '' strip L) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (strip H) ∧ MapsTo g (strip H) (strip L) ∧
      ∀ z ∈ strip H, v.f (g z) = u.f z := by
  classical
  let r (z : ℂ) := Function.invFunOn v.f (strip L) (u.f z)
  have pick (z : ℂ) (hz : z ∈ strip H) : r z ∈ strip L ∧ v.f (r z) = u.f z :=
    Function.invFunOn_pos (show u.f z ∈ v.f '' strip L by rw [← eq];exact mem_image_of_mem _ hz)
  let h (z : ℂ) := exp (r z*tau)
  have cont : ContinuousOn h (strip H) := by
    intro x hx
    obtain ⟨q,_,_,dq,_,sub,_,ev⟩ := branch u v hx (pick x hx).1 (pick x hx).2
    apply ContinuousAt.continuousWithinAt
    apply (continuous_exp.continuousAt.comp (dq.continuousAt.mul
      (continuousAt_const (y := tau)))).congr_of_eventuallyEq
    filter_upwards [ev,(op H).eventually_mem hx] with t ht mt
    exact (exp_iff _ _).mpr ((v.deck _ (pick t mt).1 _ (sub ht.1)).mp
      ((pick t mt).2.trans ht.2.symm))
  let : ContractibleSpace (strip H) := (convex H).contractibleSpace ⟨0,origin u.pos⟩
  let := (op H).locallyPathConnectedSpace
  let p : ContinuousMap (strip H) {z : ℂ // z ≠ 0} :=
    ⟨fun z => ⟨h z,exp_ne_zero _⟩,cont.domRestrict.subtype_mk _⟩
  let z₀ : strip H := ⟨0,origin u.pos⟩
  obtain ⟨F,⟨_,lft⟩,_⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts p z₀
    (r 0*tau) (Subtype.ext rfl)
  let g (z : ℂ) : ℂ := if hz : z ∈ strip H then F ⟨z,hz⟩ / tau else 0
  have eg (z) (hz : z ∈ strip H) : g z = F ⟨z,hz⟩ / tau := dite_eq_left hz
  have cg : ContinuousOn g (strip H) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (F.continuous.div_const tau).congr (fun z => (eg z z.property).symm)
  have ok (z) (hz : z ∈ strip H) : g z ∈ strip L ∧ v.f (g z) = u.f z := by
    have eh : exp (g z*tau) = exp (r z*tau) := by
      rw [eg z hz,div_mul_cancel₀ _ tau_nz]
      exact congrArg Subtype.val (congrFun lft ⟨z,hz⟩)
    obtain ⟨n,hn⟩ := (exp_iff _ _).mp eh
    have hz' : g z ∈ strip L := by simpa [strip,hn] using (pick z hz).1
    exact ⟨hz',((v.deck _ hz' _ (pick z hz).1).mpr ⟨n,hn⟩).trans (pick z hz).2⟩
  refine ⟨g,?_,fun z hz => (ok z hz).1,fun z hz => (ok z hz).2⟩
  intro z hz
  obtain ⟨q,D,_,dq,near,_,inj,ev⟩ := branch u v hz (ok z hz).1 (ok z hz).2
  apply DifferentiableAt.differentiableWithinAt
  apply dq.congr_of_eventuallyEq
  filter_upwards [ev,(op H).eventually_mem hz,(cg.continuousAt ((op H).mem_nhds hz)) near]
    with x hx mx gx
  exact inj gx hx.1 ((ok x mx).2.trans hx.2.symm)

private theorem constant_shift {f g : ℂ → ℂ}
    (cf : ContinuousOn f (strip H)) (cg : ContinuousOn g (strip H))
    (eq : ∀ z ∈ strip H, ∃ n : ℤ, f z = g z + n) (hp : 0 < H) :
    ∃ n : ℤ, ∀ z ∈ strip H, f z = g z + n := by
  obtain ⟨n,hn⟩ := eq 0 (origin hp)
  let : ContractibleSpace (strip H) := (convex H).contractibleSpace ⟨0,origin hp⟩
  have h : (fun z : strip H => f z * tau) = fun z : strip H => (g z + n)*tau := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq
      (cf.domRestrict.mul continuous_const) ((cg.domRestrict.add continuous_const).mul continuous_const)
      _ (⟨0,origin hp⟩ : strip H)
    · exact congrArg (· * tau) hn
    funext z
    apply Subtype.ext
    exact ((exp_iff _ _).mpr (eq z z.2)).trans ((exp_iff _ _).mpr ⟨n,rfl⟩).symm
  exact ⟨n,fun z hz => mul_right_cancel₀ tau_nz (congrFun h ⟨z,hz⟩)⟩

private theorem winding (u : Param X H) (v : Param X L)
    (eq : u.f '' strip H = v.f '' strip L) :
    ∃ (g : ℂ → ℂ) (n : ℤ), DifferentiableOn ℂ g (strip H) ∧ MapsTo g (strip H) (strip L) ∧
      n ≠ 0 ∧ ∀ z ∈ strip H, g (z+1) = g z + n := by
  obtain ⟨g,dg,mg,eg⟩ := lift u v eq
  obtain ⟨r,dr,mr,er⟩ := lift v u eq.symm
  obtain ⟨k,hk⟩ := constant_shift (dr.continuousOn.comp dg.continuousOn mg)
    continuousOn_id (fun z hz => (u.deck _ (mr (mg hz)) z hz).mp
      ((er _ (mg hz)).trans (eg z hz))) u.pos
  have step : MapsTo (fun z => z+1) (strip H) (strip H) := fun z hz => by simpa [strip] using hz
  obtain ⟨n,hn⟩ := constant_shift (dg.continuousOn.comp
      (continuous_id.add continuous_const).continuousOn step) dg.continuousOn (by
    intro z hz
    apply (v.deck _ (mg (step hz)) _ (mg hz)).mp
    exact (eg _ (step hz)).trans (((u.deck _ (step hz) _ hz).mpr ⟨1,by simp⟩).trans
      (eg _ hz).symm)) u.pos
  refine ⟨g,n,dg,mg,?_,hn⟩
  intro h
  have a := hn 0 (origin u.pos)
  have b := hk _ (step (origin u.pos))
  have c := hk 0 (origin u.pos)
  simp only [Function.comp_apply,Pi.add_apply,h,Int.cast_zero,id_eq,add_zero,zero_add] at a b c
  rw [a,c] at b
  exact one_ne_zero (add_right_cancel ((zero_add _).trans b).symm)

private theorem mean_bound {g : ℂ → ℂ} (dg : DifferentiableOn ℂ g (strip H))
    (mg : MapsTo g (strip H) (strip L)) {y : ℝ} (hy : |y| < H/2) :
    |(∫ x in (0:ℝ)..1, g (x+y*I)).im| ≤ L/2 := by
  have inside (x : ℝ) : (x:ℂ) + y*I ∈ strip H := by simpa [strip] using hy
  have c : Continuous (fun x : ℝ => g (x+y*I)) :=
    dg.continuousOn.comp_continuous (by fun_prop : Continuous fun x : ℝ => (x:ℂ)+y*I) inside
  have e := imCLM.intervalIntegral_comp_comm
    (c.intervalIntegrable (0:ℝ) 1 (μ := volume))
  change ‖imCLM (∫ x in (0:ℝ)..1, g (x+y*I))‖ ≤ L/2
  rw [← e]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := L/2) ?_).trans
  · simp
  intro x _
  rw [Real.norm_eq_abs]
  exact (show |(g (x+y*I)).im| < L/2 from mg (inside x)).le

private theorem compare (u : Param X H) (v : Param X L)
    (eq : u.f '' strip H = v.f '' strip L) : H ≤ L := by
  obtain ⟨g,n,dg,mg,nz,step⟩ := winding u v eq
  apply le_of_tendsto (show Tendsto (fun t : ℝ => t) (𝓝[<] H) (𝓝 H) from nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsLT u.pos] with t ht
  let b := t/2
  have bp : 0 < b := half_pos ht.1
  have bh : b < H/2 := div_lt_div_of_pos_right ht.2 (by norm_num)
  have inside {z : ℂ} (hz : z.im ∈ uIcc (-b) b) : z ∈ strip H := by
    rw [uIcc_of_le ((neg_neg_of_pos bp).le.trans bp.le)] at hz
    exact (abs_le.mpr hz).trans_lt bh
  have rect := integral_boundary_rect_eq_zero_of_differentiableOn g ⟨0,-b⟩ ⟨1,b⟩
    (dg.mono fun _ hz => inside (mem_reProdIm.mp hz).2)
  simp only [ofReal_one,ofReal_zero,zero_add,smul_eq_mul] at rect
  have it : IntervalIntegrable (fun y : ℝ => g (y*I)) volume (-b) b := by
    apply ContinuousOn.intervalIntegrable
    exact dg.continuousOn.comp (by fun_prop : ContinuousOn (fun y : ℝ => (y:ℂ)*I) _)
      (fun y hy => inside (by simpa using hy))
  have side : (∫ y in (-b)..b, g (1 + y*I)) =
      (∫ y in (-b)..b, g (y*I)) + (b - -b) • (n:ℂ) := by
    rw [← intervalIntegral.integral_const,← intervalIntegral.integral_add it intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun y hy =>
      (congrArg g (add_comm _ _)).trans (step _ (inside (by simpa using hy)))
  rw [side,mul_add,real_smul] at rect
  have im := congrArg Complex.im rect
  simp only [sub_im,add_im,I_mul_im,mul_re,intCast_im,intCast_re,ofReal_im,ofReal_re,
    zero_mul,sub_zero,zero_im] at im
  have m₁ := abs_le.mp (mean_bound dg mg (y := -b) (by rwa [abs_neg,abs_of_pos bp]))
  have m₂ := abs_le.mp (mean_bound dg mg (y := b) (by rwa [abs_of_pos bp]))
  have tb : t = b - -b := by unfold b; ring
  rcases lt_or_gt_of_ne nz with lt|gt
  · have lt' : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [mul_le_mul_of_nonneg_left lt' (show 0 ≤ b - -b by linarith)]
  · have gt' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [mul_le_mul_of_nonneg_left gt' (show 0 ≤ b - -b by linarith)]

end ModulusComparison
open ModulusComparison

/-- The image annulus determines the modulus, independently of coordinates. -/
theorem cylinder_modulus_unique {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (A B : Cylinder (∅ : Set X)) (eq : A.region = B.region) : A.modulus = B.modulus := by
  obtain ⟨f,df,fa,ef⟩ := unit_param A
  obtain ⟨g,dg,gb,eg⟩ := unit_param B
  let u : Param X A.modulus := ⟨div_pos A.hpos A.cpos,f,df,ef⟩
  let v : Param X B.modulus := ⟨div_pos B.hpos B.cpos,g,dg,eg⟩
  have im : u.f '' strip A.modulus = v.f '' strip B.modulus := fa.trans (eq.trans gb.symm)
  exact le_antisymm (ModulusComparison.compare u v im) (ModulusComparison.compare v u im.symm)

end Quasiconformal.Rings
end
