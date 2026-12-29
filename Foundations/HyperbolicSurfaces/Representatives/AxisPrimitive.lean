/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Representatives.AxisStraightening
public import Foundations.SurfaceTopology.Pants.JordanNesting

@[expose] public section
open Surface Surface.Curves
/-! # Primitive traversal of an essential simple loop

In the cyclic covering of the axis, the lift of the simple loop
becomes an embedded Jordan curve of winding one. If the geodesic is
traversed more than once, the shorter period induces a finite-order
rotation of the cyclic covering. Disjointness of the lifted simple
loop and its translate contradicts the nesting theorem for Jordan
curves separating zero and infinity.
-/
open Set Function Filter Topology Complex Thurston
open scoped Manifold ContDiff OnePoint unitInterval ComplexConjugate
noncomputable section
namespace Surface.Collar.Holonomy
open Bands Polar Curves
open Surface.Orientation (period exp_shift)

def cyclicLog (L : ℝ) (z : ℂ) : ℂ :=
  ((Real.pi/L:ℝ):ℂ)*Complex.I*Complex.log (uncay Complex.I z)

theorem cyclicLog_cont (L : ℝ) : ContinuousOn (cyclicLog L) disk := by
  have cont : ContinuousOn (uncay Complex.I) disk := by
    unfold uncay
    exact (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn.div
      (continuous_const.sub continuous_id).continuousOn
      (fun z hz => disk_denom (inside.mp hz))
  apply continuousOn_const.mul
  intro z hz
  have h := uncay_upper (by simp : 0 < Complex.I.im) (inside.mp hz)
  exact (cont z hz).clog (Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt h)))

theorem cyclicLog_inj {L : ℝ} (pos : 0 < L) : InjOn (cyclicLog L) disk := by
  intro z hz w hw e
  have n : ((Real.pi/L:ℝ):ℂ)*Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos Real.pi_pos pos).ne') Complex.I_ne_zero
  have zl : uncay Complex.I z ∈ halfPlane := uncay_upper (by simp) (inside.mp hz)
  have wl : uncay Complex.I w ∈ halfPlane := uncay_upper (by simp) (inside.mp hw)
  have eq := mul_left_cancel₀ n e
  have t := congrArg Complex.exp eq
  change Complex.exp (Complex.log (uncay Complex.I z)) =
    Complex.exp (Complex.log (uncay Complex.I w)) at t
  rw [Complex.exp_log (fun h => by rw [h] at zl; simp [halfPlane] at zl),
      Complex.exp_log (fun h => by rw [h] at wl; simp [halfPlane] at wl)] at t
  rw [← cay_uncay (by simp : 0 < Complex.I.im) (inside.mp hz),
      ← cay_uncay (by simp : 0 < Complex.I.im) (inside.mp hw), t]

theorem cyclicLog_A {L : ℝ} (_pos : 0 < L) (k : ℝ) {z : ℂ} (hz : z ∈ disk) :
    cyclicLog L ((A k).act z) = cyclicLog L z + ((k/L:ℝ):ℂ)*period := by
  have hh := uncay_upper (by simp : 0 < Complex.I.im) (inside.mp hz)
  have nz : uncay Complex.I z ≠ 0 := by
    intro e
    rw [e] at hh
    simp at hh
  rw [cyclicLog,uncay_A k hz,Complex.log_ofReal_mul (Real.exp_pos _) nz,Real.log_exp]
  unfold cyclicLog period
  push_cast
  ring

/-- A positive period of a real-periodic path with a minimal positive
period is a positive integer multiple of it. -/
theorem positive_period_multiple {X : Type} {f : ℝ → X} {a L : ℝ}
    (a0 : 0 < a) (L0 : 0 < L) (pa : Periodic f a) (pL : Periodic f L)
    (min : ∀ t, 0 < t → Periodic f t → a ≤ t) :
    ∃ n : ℕ, 0 < n ∧ L = n*a := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico a0 L 0
  rw [zero_add,zsmul_eq_mul] at hm
  have pp : Periodic f (L-(m:ℝ)*a) := by
    simpa only [zsmul_eq_mul] using pL.sub_period (pa.zsmul m)
  have eq : L-(m:ℝ)*a = 0 := by
    by_contra h
    exact hm.2.not_ge (min _ (lt_of_le_of_ne hm.1 (Ne.symm h)) pp)
  have mpos : 0 < m := by
    by_contra! h
    have h' : (m:ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h' a0.le]
  refine ⟨m.toNat,by omega,?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg mpos.le]
  linarith

/-- On the disk, the period of a closed geodesic with a freely
homotopic embedded loop is already its primitive period. Unlike
the simplicity of the trace, this requires the Jordan nesting argument. -/
theorem primitive_of_periodic_geodesic {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] {D : Cover Y} {f : ℝ → Y}
    (hf : Simple f) (g : ClosedGeodesic D) {L : ℝ} (pos : 0 < L)
    (per : Periodic g.path L) (mv : Move ∅ f (fun t => g.path (L*t))) :
    L = g.length := by
  obtain ⟨n,hn,mult⟩ := positive_period_multiple g.pos pos g.periodic per g.primitive
  by_contra neq
  have n1 : n ≠ 1 := fun h => neq (by simpa [h] using mult)
  obtain ⟨p,cov,hol,line⟩ := disk_projection g 0
  simp only [zero_add] at line
  have deckFor {T : ℝ} (perT : Periodic g.path T) : Deck p (A T) :=
    A_deck hol (fun t => (line _).trans ((perT t).trans (line _).symm))
  have deck := deckFor per
  have m' : Move ∅ f (fun t => p (Real.tanh (L*t):ℂ)) := by
    rwa [show (fun t => p (Real.tanh (L*t):ℂ)) = (fun t => g.path (L*t)) from funext (fun t => line _)]
  obtain ⟨u,pr,step⟩ := lift_with_axis_period cov hf.cont hf.period deck m'
  let l (t : ℝ) := cyclicLog L (u t)
  let v (t : ℝ) := Complex.exp (l t)
  have cl : Continuous l := (cyclicLog_cont L).comp_continuous
    (continuous_subtypeVal.comp u.continuous) (fun t => (u t).property)
  have cv : Continuous v := Complex.continuous_exp.comp cl
  have ls (t : ℝ) : l (t+1) = l t + period := by
    change cyclicLog L (u (t+1)) = _
    rw [← step,cyclicLog_A pos L (u t).property,div_self pos.ne',Complex.ofReal_one,one_mul]
  have vp : Periodic v 1 := by
    intro t
    change Complex.exp (l (t+1)) = Complex.exp (l t)
    rw [ls,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  have nv (t : ℝ) : v t ≠ 0 := Complex.exp_ne_zero _
  have period_ne : period ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have inc : l 1 ≠ l 0 := by
    have h := ls 0
    rw [zero_add] at h
    intro e
    rw [e] at h
    exact period_ne (by linear_combination -h)
  have hit {s t k : ℝ} (pk : Periodic g.path k)
      (e : l s = l t + ((k/L:ℝ):ℂ)*period) : f s = f t := by
    have d := deckFor pk
    have eq : (u s).val = (A k).act (u t) := cyclicLog_inj pos (u s).property
      (U.maps d.1 (u t).property) (e.trans (cyclicLog_A pos k (u t).property).symm)
    rw [← pr s,eq,d.2 _ (u t).property,pr]
  have simpleV : Simple (fun t => (v t : OnePoint ℂ)) := by
    refine ⟨OnePoint.continuous_coe.comp cv,vp.comp OnePoint.some,?_⟩
    intro s t e
    obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp (OnePoint.coe_injective e)
    have hp : Periodic g.path ((j:ℝ)*L) := by
      simpa [zsmul_eq_mul] using per.zsmul j
    have alg : (((j:ℝ)*L/L:ℝ):ℂ) = (j:ℂ) := by
      rw [mul_div_cancel_right₀ _ pos.ne']
      norm_cast
    exact hf.inj s t (hit hp (by simpa [alg] using hj))
  let C : Set (OnePoint ℂ) := range (fun t => (v t : OnePoint ℂ))
  have hC : Nonempty (C ≃ₜ Circle) := simpleV.circle
  have zero : ((0:ℂ):OnePoint ℂ) ∈ Cᶜ := by
    rintro ⟨t,ht⟩
    exact nv t (OnePoint.coe_injective ht)
  have inf : (∞:OnePoint ℂ) ∈ Cᶜ := by
    rintro ⟨t,ht⟩
    exact OnePoint.coe_ne_infty _ ht
  have sep : (∞:OnePoint ℂ) ∉ Pants.side C ((0:ℂ):OnePoint ℂ) :=
    Pants.winding_separates v l cv cl vp (fun _ => rfl) inc
  let k := g.length
  let c : ℂ := Complex.exp (((k/L:ℝ):ℂ)*period)
  have cn : c ≠ 0 := Complex.exp_ne_zero _
  have n0 : n ≠ 0 := Nat.ne_of_gt hn
  have rat : k/L = 1/(n:ℝ) := by
    change g.length/L = _
    rw [mult]
    field_simp [g.pos.ne',Nat.cast_ne_zero.mpr n0]
  have ck : c ≠ 1 := by
    unfold c
    rw [rat]
    push_cast
    rw [show (1/(n:ℂ))*period = 2*Real.pi*Complex.I*(1:ℕ)/(n:ℂ) by unfold period; ring]
    intro h
    exact n1 (Nat.dvd_one.mp ((Complex.exp_two_pi_mul_I_mul_div_eq_one_iff n0).mp h))
  have cpow : c^n = 1 := by
    unfold c
    rw [← Complex.exp_natCast_mul,rat]
    push_cast
    rw [show (n:ℂ)*(1/(n:ℂ)*period) = period by field_simp [Nat.cast_ne_zero.mpr n0]]
    exact Complex.exp_two_pi_mul_I
  let e := (Homeomorph.mulLeft₀ c cn).onePointCongr
  have ep : e (((0:ℂ):OnePoint ℂ)) = ((0:ℂ):OnePoint ℂ) := by
    change ((c*0:ℂ):OnePoint ℂ) = _
    rw [mul_zero]
  have ei : e (OnePoint.infty:OnePoint ℂ) = OnePoint.infty := rfl
  have iter (m : ℕ) (z : ℂ) : (e : OnePoint ℂ → OnePoint ℂ)^[m] (z:OnePoint ℂ) =
      ((c^m*z:ℂ):OnePoint ℂ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply',ih]
      change ((c*(c^m*z):ℂ):OnePoint ℂ) = _
      rw [pow_succ',mul_assoc]
  have order : (e : OnePoint ℂ → OnePoint ℂ)^[n] = id := by
    funext y
    induction y using OnePoint.rec with
    | infty =>
      have all (m : ℕ) : (e : OnePoint ℂ → OnePoint ℂ)^[m] (OnePoint.infty:OnePoint ℂ) = OnePoint.infty := by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply',ih,ei]
      exact all n
    | coe z => rw [iter,cpow,one_mul]; rfl
  have no := Pants.finite_order_circle_intersects hC zero inf sep e ep ei hn order
  obtain ⟨_,⟨s,rfl⟩,_,⟨t,rfl⟩,h⟩ := Set.not_disjoint_iff.mp no
  have ex : Complex.exp (l s) = Complex.exp (l t + ((k/L:ℝ):ℂ)*period) := by
    have h' : c*v t = v s := OnePoint.coe_injective h
    rw [Complex.exp_add,mul_comm]
    exact h'.symm
  obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp ex
  have pg : Periodic g.path k := g.periodic
  have hp : Periodic g.path (k+(j:ℝ)*L) := by
    exact pg.add_period (by simpa only [zsmul_eq_mul] using per.zsmul j)
  have alg : (( (k+(j:ℝ)*L)/L:ℝ):ℂ) = ((k/L:ℝ):ℂ)+(j:ℂ) := by
    rw [add_div,mul_div_cancel_right₀ _ pos.ne']
    push_cast
    ring
  have hfiber : f s = f t := hit (s := s) (t := t) hp (by rw [hj,alg]; ring)
  obtain ⟨j',hj'⟩ := hf.inj s t hfiber
  have same : v s = v t := by
    rw [hj']
    simpa [zsmul_eq_mul] using vp.zsmul j' t
  have h' : c*v t = v s := OnePoint.coe_injective h
  rw [same] at h'
  exact ck (mul_right_cancel₀ (nv t) (h'.trans (one_mul _).symm))

end Surface.Collar.Holonomy
end

@[expose] public section
open Set Function Surface Thurston
open scoped Manifold ContDiff unitInterval
noncomputable section
namespace HyperbolicSurface.Representatives
variable {S : Type} [TopologicalSpace S] [T2Space S]
  {P : Set S} {f : ℝ → S}
attribute [local instance] UniformizedSurface.topology UniformizedSurface.hausdorff
  UniformizedSurface.charted UniformizedSurface.analytic

/-- On a finite-marked sphere an essential simple closed curve is freely
homotopic to the simple geodesic traversed exactly once. This proves
both the existence of the primitive representative and its simplicity;
the homotopy-to-ambient-isotopy step is deliberately not assumed. -/
theorem sphere_simple_geodesic (sphere : S ≃ₜ OnePoint ℂ)
    (fin : P.Finite) (hf : Simple f) (he : EssentialCurve P (range f))
    (A : UniformizedSurface P) (D : Collar.Cover A.X) :
    ∃ g : Collar.ClosedGeodesic D, g.Simple ∧
      Move P f (fun t => (A.mark (g.path (g.length*t))).val) := by
  obtain ⟨g,L,sg,lp,per,mv⟩ := sphere_simple_periodic_geodesic sphere fin hf he A D
  have av (t : ℝ) : f t ∉ P := fun h => disjoint_left.mp he.2.1 (mem_range_self t) h
  let F (t : ℝ) := A.mark.symm ⟨f t,av t⟩
  have sf : Simple F := ⟨A.mark.symm.continuous.comp (hf.cont.subtype_mk _),
    fun t => congrArg A.mark.symm (Subtype.ext (hf.period t)),
    fun s t h => hf.inj s t (congrArg Subtype.val (A.mark.symm.injective h))⟩
  have m : Move ∅ F (fun t => g.path (L*t)) := by
    obtain ⟨H,ha,loop,start,last⟩ := mv
    let h (z : I × I) := A.mark.symm ⟨H z,ha z⟩
    refine ⟨⟨h,A.mark.symm.continuous.comp (H.continuous.subtype_mk _)⟩,
      fun _ => notMem_empty _,fun t => congrArg A.mark.symm (Subtype.ext (loop t)), ?_, ?_⟩
    · intro s
      exact congrArg A.mark.symm (Subtype.ext (start s))
    · intro s
      change A.mark.symm ⟨H (1,s),ha (1,s)⟩ = g.path (L*(s:ℝ))
      rw [← A.mark.symm_apply_apply (g.path (L*(s:ℝ)))]
      exact congrArg A.mark.symm (Subtype.ext (last s))
  have eq := Collar.Holonomy.primitive_of_periodic_geodesic sf g lp per m
  exact ⟨g,sg,eq ▸ mv⟩

end HyperbolicSurface.Representatives
end
