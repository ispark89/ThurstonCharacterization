/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FlatPresentation
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section
/-! # Local developing maps of a quadratic differential

At a regular point take a square root and a primitive. At a zero of
order m pull back by w ↦ a+w², take the holomorphic square root, and
integrate. At a simple pole the same pullback is regular. The multiplicity
of the developing map records the cone order. No global metric or
Cartan–Hadamard theorem is assumed here. -/
open Complex Filter Set Topology MeasureTheory
open scoped Manifold
noncomputable section
namespace RiemannSurface.Flat

/-- A choice of the normalized root depends only on the value of the
given function, so it preserves any symmetry of that function. -/
theorem analytic_root_at_symmetry {g : ℂ → ℂ} {a : ℂ} (hg : AnalyticAt ℂ g a)
    (hne : g a ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r a ∧ r a ≠ 0 ∧ (∀ z, (r z)^n = g z) ∧
      ∀ z w, g z = g w → r z = r w := by
  let k := g a ^ ((n:ℂ)⁻¹)
  let r := fun z : ℂ => k * (g z / g a) ^ ((n:ℂ)⁻¹)
  have h : AnalyticAt ℂ (fun z => g z / g a) a := hg.div analyticAt_const hne
  have hs : (g a / g a) ∈ Complex.slitPlane := by rw [div_self hne]; exact one_mem_slitPlane
  have ar : AnalyticAt ℂ r a := analyticAt_const.mul (h.cpow analyticAt_const hs)
  have eq (z : ℂ) : (r z)^n = g z := by
    unfold r k
    rw [mul_pow,Complex.cpow_nat_inv_pow _ hn,Complex.cpow_nat_inv_pow _ hn]
    field_simp
  refine ⟨r,ar,fun z => hne ?_,eq,?_⟩
  · rw [← eq a,z,zero_pow hn]
  · intro z w h
    simp only [r,h]

/-- A nonvanishing holomorphic germ admits a holomorphic nth root. -/
theorem analytic_root_at {g : ℂ → ℂ} {a : ℂ} (hg : AnalyticAt ℂ g a)
    (hne : g a ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r a ∧ r a ≠ 0 ∧ ∀ z, (r z)^n = g z := by
  obtain ⟨r,ar,r0,eq,_⟩ := analytic_root_at_symmetry hg hne hn
  exact ⟨r,ar,r0,eq⟩

/-- The principal square-root choice is continuous at the origin, even
though not continuous across its branch cut away from the origin. -/
theorem continuousAt_square_root_zero :
    ContinuousAt (fun z : ℂ => z ^ ((2:ℂ)⁻¹)) 0 := by
  let r : ℂ → ℂ := fun z => z ^ ((2:ℂ)⁻¹)
  have sq (z : ℂ) : (r z)^2 = z := Complex.cpow_nat_inv_pow z (n := 2) (by decide)
  have r0 : r 0 = 0 := eq_zero_of_pow_eq_zero (sq 0)
  change ContinuousAt r 0
  apply Metric.continuousAt_iff.mpr
  intro ε ep
  refine ⟨ε^2,sq_pos_of_pos ep,fun z hz => ?_⟩
  rw [dist_zero_right] at hz
  rw [r0,dist_zero_right]
  have e : ‖r z‖^2 = ‖z‖ := by rw [← norm_pow,sq]
  nlinarith [norm_nonneg (r z)]

/-- Even holomorphic germs descend through the branched double cover
w ↦ w². Use local square roots off zero and remove the singularity
at zero by continuity, rather than choosing a continuous branch globally. -/
theorem even_germ_descends {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (even : ∀ᶠ w in 𝓝 (0:ℂ), f (-w) = f w) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = f 0 ∧
      ∀ᶠ w in 𝓝 (0:ℂ), H (w^2) = f w := by
  let r : ℂ → ℂ := fun z => z ^ ((2:ℂ)⁻¹)
  have sq (z : ℂ) : (r z)^2 = z := Complex.cpow_nat_inv_pow z (n := 2) (by decide)
  have r0 : r 0 = 0 := eq_zero_of_pow_eq_zero (sq 0)
  have c : ContinuousAt r 0 := continuousAt_square_root_zero
  let H : ℂ → ℂ := f ∘ r
  have H0 : H 0 = f 0 := by simp [H,r0]
  have eq : ∀ᶠ w in 𝓝 (0:ℂ), H (w^2) = f w := by
    filter_upwards [even] with w hw
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq (w^2)) with h|h
    · simp [H,h]
    · simp [H,h,hw]
  refine ⟨H,?_,H0,eq⟩
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
    (hf.continuousAt.comp_of_eq c r0)
  have t : Tendsto r (𝓝 0) (𝓝 0) := by simpa only [r0] using c.tendsto
  filter_upwards [(t.eventually (hf.eventually_analyticAt.and
      (eventually_eventually_nhds.mpr eq))).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hn
  have zn : z ≠ 0 := hn
  let v : ℂ → ℂ := fun w => r z * (w/z)^((2:ℂ)⁻¹)
  have av : AnalyticAt ℂ v z := by
    apply analyticAt_const.mul
    apply (analyticAt_id.div analyticAt_const zn).cpow analyticAt_const
    change z/z ∈ Complex.slitPlane
    rw [div_self zn]
    exact Complex.one_mem_slitPlane
  have v0 : v z = r z := by simp [v,zn]
  have vs (w : ℂ) : (v w)^2 = w := by
    unfold v
    rw [mul_pow,sq,show ((w/z)^((2:ℂ)⁻¹))^2 = w/z from sq _]
    field_simp
  apply (hz.1.comp_of_eq av v0).differentiableAt.congr_of_eventuallyEq
  have tv : Tendsto v (𝓝 z) (𝓝 (r z)) := v0 ▸ av.continuousAt
  filter_upwards [tv.eventually hz.2] with w hw
  change H w = f (v w)
  rw [vs w] at hw
  exact hw

/-- Local holomorphic primitives exist with any prescribed value.
The proof uses the disk primitive theorem in Mathlib. -/
theorem analytic_primitive_at {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F a ∧ F a = 0 ∧
      ∀ᶠ z in 𝓝 a, deriv F z = f z := by
  obtain ⟨r,rp,hr⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  have diff : DifferentiableOn ℂ f (Metric.ball a r) :=
    fun z hz => (hr hz).differentiableAt.differentiableWithinAt
  obtain ⟨F,F0,dF⟩ := diff.isExactOn_ball.with_val_at a 0
  have nb : Metric.ball a r ∈ 𝓝 a := Metric.ball_mem_nhds _ rp
  refine ⟨F,Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_,F0,?_⟩
  · filter_upwards [nb] with z hz
    exact (dF z hz).differentiableAt
  · filter_upwards [nb] with z hz
    exact (dF z hz).deriv

/-- The vanishing primitive of an even or odd germ has the opposite
parity. More generally, the following germ relation suffices. -/
theorem primitive_parity {F f : ℂ → ℂ} (aF : AnalyticAt ℂ F 0) (F0 : F 0 = 0)
    (dF : ∀ᶠ w in 𝓝 (0:ℂ), deriv F w = f w) (ε : ℂ)
    (par : ∀ w, f (-w) = -ε * f w) :
    ∀ᶠ w in 𝓝 (0:ℂ), F (-w) = ε * F w := by
  let G : ℂ → ℂ := fun w => F (-w) - ε*F w
  have negT : Tendsto (fun w : ℂ => -w) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using
      (continuous_neg.continuousAt (x := (0:ℂ))).tendsto
  have an : AnalyticAt ℂ G 0 :=
    (aF.comp_of_eq analyticAt_id.neg (neg_zero : -(0:ℂ) = 0)).sub
      (analyticAt_const.mul aF)
  have dG : ∀ᶠ w in 𝓝 (0:ℂ), deriv G w = 0 := by
    filter_upwards [aF.eventually_analyticAt,negT.eventually aF.eventually_analyticAt,
      dF,negT.eventually dF] with w hw hn hd hd'
    have e : DifferentiableAt ℂ (fun w : ℂ => F (-w)) w :=
      hn.differentiableAt.comp w differentiableAt_id.neg
    unfold G
    rw [deriv_fun_sub e (show DifferentiableAt ℂ (fun z => ε*F z) w from (analyticAt_const.mul hw).differentiableAt),
      deriv_comp_neg,deriv_const_mul _ hw.differentiableAt,hd',hd,par]
    ring
  obtain ⟨r,rp,hr⟩ := Metric.eventually_nhds_iff.mp (dG.and an.eventually_analyticAt)
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) rp] with w hw
  have e := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0:ℂ) r).isPreconnected
    (fun z hz => (hr hz).2.differentiableAt.differentiableWithinAt)
    (fun z hz => (hr hz).1) hw (Metric.mem_ball_self rp)
  change F (-w) - ε*F w = F (-0) - ε*F 0 at e
  rw [neg_zero,F0,mul_zero,sub_zero] at e
  exact sub_eq_zero.mp e

/-- The primitive of a germ with a zero of order k and nonzero leading
coefficient has a zero of order k+1 when normalized to vanish at zero. -/
theorem primitive_order {F u : ℂ → ℂ} (aF : AnalyticAt ℂ F 0) (F0 : F 0 = 0)
    (au : AnalyticAt ℂ u 0) (u0 : u 0 ≠ 0) (k : ℕ)
    (dF : ∀ᶠ w in 𝓝 (0:ℂ), deriv F w = w^k * u w) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0:ℂ), F w = w^(k+1) * v w := by
  have nz : ¬∀ᶠ w in 𝓝 (0:ℂ), F w = 0 := by
    intro eq
    have der0 : ∀ᶠ w in 𝓝 (0:ℂ), deriv F w = 0 := by
      filter_upwards [eventually_eventually_nhds.mpr eq] with w ew
      exact (show F =ᶠ[𝓝 w] (fun _ => (0:ℂ)) from ew).deriv_eq.trans (deriv_const w 0)
    have bad : ∀ᶠ w in 𝓝[≠] (0:ℂ), False := by
      filter_upwards [der0.filter_mono nhdsWithin_le_nhds,
        dF.filter_mono nhdsWithin_le_nhds,
        (au.continuousAt.eventually_ne u0).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with w h₁ h₂ hw hn
      exact (mul_ne_zero (pow_ne_zero _ hn) hw) (h₂.symm.trans h₁)
    exact bad.exists.choose_spec
  obtain ⟨n,v,av,v0,eq⟩ := aF.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr nz
  simp only [sub_zero,smul_eq_mul] at eq
  have nn : n ≠ 0 := by
    intro hn
    have t := eq.self_of_nhds
    rw [hn,pow_zero,one_mul,F0] at t
    exact v0 t.symm
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nn
  let U : ℂ → ℂ := fun w => ((l:ℂ)+1)*v w + w*deriv v w
  have aU : AnalyticAt ℂ U 0 :=
    (analyticAt_const.mul av).add (analyticAt_id.mul av.deriv)
  have U0 : U 0 ≠ 0 := by
    simp only [U,zero_mul,add_zero]
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero l) v0
  have de : ∀ᶠ w in 𝓝 (0:ℂ), deriv F w = w^l * U w := by
    filter_upwards [eventually_eventually_nhds.mpr eq,av.eventually_analyticAt] with w he hv
    have d := (((hasDerivAt_id w).fun_pow (l+1)).mul hv.differentiableAt.hasDerivAt)
    have dd := (d.congr_of_eventuallyEq he).deriv
    rw [dd]
    simp only [U,id_eq,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel, mul_one,pow_succ]
    ring
  have e : k = l := by
    apply AnalyticAt.unique_eventuallyEq_pow_smul_ne_zero (f := deriv F) (z₀ := 0)
    · exact ⟨u,au,u0,by simpa only [sub_zero,smul_eq_mul] using dF⟩
    · exact ⟨U,aU,U0,by simpa only [sub_zero,smul_eq_mul] using de⟩
  subst l
  exact ⟨v,av,v0,eq⟩

/-- The holomorphic development of a regular quadratic differential
coefficient. Its derivative is nonzero and squares to the coefficient. -/
theorem regular_development {q : ℂ → ℂ} {a : ℂ}
    (hq : AnalyticAt ℂ q a) (q0 : q a ≠ 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F a ∧ F a = 0 ∧ deriv F a ≠ 0 ∧
      ∀ᶠ z in 𝓝 a, (deriv F z)^2 = q z := by
  obtain ⟨r,ar,r0,eq⟩ := analytic_root_at hq q0 (n := 2) (by decide)
  obtain ⟨F,aF,F0,dF⟩ := analytic_primitive_at ar
  refine ⟨F,aF,F0,by rw [dF.self_of_nhds]; exact r0,?_⟩
  filter_upwards [dF] with z hz
  rw [hz,eq]

/-- At a zero, the nondegenerate coordinate of the branched development
can be chosen odd, so its square descends to the original surface. -/
theorem zero_equivariant_development {q u : ℂ → ℂ} {a : ℂ}
    (m : ℕ) (au : AnalyticAt ℂ u a) (u0 : u a ≠ 0)
    (form : ∀ᶠ z in 𝓝 a, q z = (z-a)^m * u z) :
    ∃ F s : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F 0 = 0 ∧
      AnalyticAt ℂ s 0 ∧ s 0 ≠ 0 ∧
      (∀ᶠ w in 𝓝 (0:ℂ), s (-w) = s w) ∧
      (∀ᶠ w in 𝓝 (0:ℂ), (deriv F w)^2 = q (a+w^2)*(2*w)^2) ∧
      (∀ᶠ w in 𝓝 (0:ℂ), F w = (w*s w)^(m+2)) := by
  obtain ⟨r,ar,r0,req⟩ := analytic_root_at au u0 (n := 2) (by decide)
  let p : ℂ → ℂ := fun w => a+w^2
  have ap : AnalyticAt ℂ p 0 := analyticAt_const.add (analyticAt_id.fun_pow 2)
  have pa : p 0 = a := by simp [p]
  let v : ℂ → ℂ := fun w => 2*r (p w)
  have av : AnalyticAt ℂ v 0 := analyticAt_const.mul (ar.comp_of_eq ap pa)
  have v0 : v 0 ≠ 0 := mul_ne_zero two_ne_zero (by rwa [pa])
  let f : ℂ → ℂ := fun w => w^(m+1)*v w
  have af : AnalyticAt ℂ f 0 := (analyticAt_id.fun_pow _).mul av
  obtain ⟨F,aF,F0,dF⟩ := analytic_primitive_at af
  obtain ⟨g,ag,g0,feq⟩ := primitive_order aF F0 av v0 (m+1) dF
  let ε : ℂ := (-1)^(m+2)
  have fp (w : ℂ) : f (-w) = -ε * f w := by
    simp only [f,v,p,neg_sq,ε,show m+2=(m+1)+1 by omega]
    rw [show -w = (-1)*w by ring,mul_pow,pow_succ (-1:ℂ)]
    ring
  have pp := primitive_parity aF F0 dF ε fp
  have negT : Tendsto (fun w : ℂ => -w) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0:ℂ))).tendsto
  have ge : ∀ᶠ w in 𝓝 (0:ℂ), g (-w) = g w := by
    filter_upwards [feq,negT.eventually feq,pp] with w hw hn hpar
    by_cases e : w = 0
    · simp [e]
    · rw [hw,hn,show -w = (-1)*w by ring,mul_pow] at hpar
      have he : ((-1:ℂ)^(m+2)*w^(m+2))*g (-w) =
          ((-1:ℂ)^(m+2)*w^(m+2))*g w := by
        simpa only [ε,show m+1+1=m+2 by omega,neg_one_mul,mul_assoc] using hpar
      exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ e)) he
  obtain ⟨s,as',s0,seq,ss⟩ := analytic_root_at_symmetry ag g0 (n := m+2) (by omega)
  refine ⟨F,s,aF,F0,as',s0,ge.mono (fun w h => ss _ _ h),?_,?_⟩
  · have near : ∀ᶠ w in 𝓝 (0:ℂ), q (p w) = (p w-a)^m*u (p w) :=
      ((show Tendsto p (𝓝 0) (𝓝 a) from pa ▸ ap.continuousAt).eventually form)
    filter_upwards [dF,near] with w hw he
    change deriv F w = w^(m+1)*(2*r (p w)) at hw
    have hp : p w-a = w^2 := by simp [p]
    change (deriv F w)^2 = q (p w)*(2*w)^2
    rw [hw,he,hp,mul_pow,mul_pow,req,pow_succ,mul_pow]
    ring
  · filter_upwards [feq] with w hw
    rw [hw,mul_pow,seq]

/-- Square-pullback at a zero (including a regular point with order 0).
The developing map has exact normal form in a nondegenerate coordinate. -/
theorem zero_branched_development {q u : ℂ → ℂ} {a : ℂ}
    (m : ℕ) (au : AnalyticAt ℂ u a) (u0 : u a ≠ 0)
    (form : ∀ᶠ z in 𝓝 a, q z = (z-a)^m * u z) :
    ∃ F χ : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F 0 = 0 ∧
      AnalyticAt ℂ χ 0 ∧ χ 0 = 0 ∧ deriv χ 0 ≠ 0 ∧
      (∀ᶠ w in 𝓝 (0:ℂ), (deriv F w)^2 = q (a+w^2)*(2*w)^2) ∧
      (∀ᶠ w in 𝓝 (0:ℂ), F w = (χ w)^(m+2)) := by
  obtain ⟨F,s,aF,F0,as',s0,_,Fd,Fe⟩ := zero_equivariant_development m au u0 form
  let χ : ℂ → ℂ := fun w => w*s w
  refine ⟨F,χ,aF,F0,analyticAt_id.mul as',by simp [χ],?_,Fd,Fe⟩
  have d := ((hasDerivAt_id (0:ℂ)).mul as'.differentiableAt.hasDerivAt).deriv
  have e : (id * s : ℂ → ℂ) = χ := by funext w; simp only [χ,id_eq,Pi.mul_apply]
  have eq : deriv χ 0 = s 0 := by simpa only [e,id_eq,one_mul,zero_mul,add_zero] using d
  rwa [eq]

/-- The exact (unramified) zero-order normal form. In the local coordinate
ζ the differential is ((m+2)/2)^2 ζ^m dζ². The normalization constant
is chosen so that the developing radius is |ζ|^((m+2)/2).
The punctured-germ identity suffices also for the metric completion. -/
theorem zero_normal_coordinate {q u : ℂ → ℂ} {a : ℂ}
    (m : ℕ) (au : AnalyticAt ℂ u a) (u0 : u a ≠ 0)
    (form : ∀ᶠ z in 𝓝 a, q z = (z-a)^m * u z) :
    ∃ ζ : ℂ → ℂ, AnalyticAt ℂ ζ a ∧ ζ a = 0 ∧ deriv ζ a ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] a, q z =
        (((m+2:ℕ):ℂ)/2)^2 * (ζ z)^m * (deriv ζ z)^2 := by
  obtain ⟨F,s,aF,_,as',s0,se,Fd,Fe⟩ := zero_equivariant_development m au u0 form
  obtain ⟨H,aH,H0,He⟩ := even_germ_descends as' se
  let h : ℂ → ℂ := fun z => H (z-a)
  have ah : AnalyticAt ℂ h a :=
    aH.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self a)
  let ζ : ℂ → ℂ := fun z => (z-a)*(h z)^2
  have aζ : AnalyticAt ℂ ζ a := (analyticAt_id.sub analyticAt_const).mul (ah.fun_pow 2)
  have ζ0 : ζ a = 0 := by simp [ζ]
  have ζd : deriv ζ a ≠ 0 := by
    have d := (((hasDerivAt_id a).sub_const a).mul
      (ah.differentiableAt.hasDerivAt.fun_pow 2)).deriv
    have de : deriv ζ a = (s 0)^2 := by
      have e : (fun z => z-a) * (fun z => (H (z-a))^2) = ζ := by
        funext z; simp only [ζ,h,Pi.mul_apply]
      simpa only [id_eq,sub_self,one_mul,zero_mul,add_zero,h,H0,e] using d
    rw [de]
    exact pow_ne_zero _ s0
  refine ⟨ζ,aζ,ζ0,ζd,?_⟩
  let p : ℂ → ℂ := fun w => a+w^2
  have ap : AnalyticAt ℂ p 0 := analyticAt_const.add (analyticAt_id.fun_pow 2)
  have pa : p 0 = a := by simp [p]
  have pt : Tendsto p (𝓝 0) (𝓝 a) := by simpa only [pa] using ap.continuousAt.tendsto
  let χ : ℂ → ℂ := fun w => w*s w
  have aχ : AnalyticAt ℂ χ 0 := analyticAt_id.mul as'
  have e : ∀ᶠ w in 𝓝 (0:ℂ), ζ (p w) = (χ w)^2 := by
    filter_upwards [He] with w hw
    have hp : p w - a = w^2 := by simp [p]
    change (p w-a)*(H (p w-a))^2 = (w*s w)^2
    rw [hp,hw,mul_pow]
  have d₁ : ∀ᶠ w in 𝓝 (0:ℂ), deriv F w =
      ((m+2:ℕ):ℂ)*(χ w)^(m+1)*deriv χ w := by
    filter_upwards [eventually_eventually_nhds.mpr Fe,aχ.eventually_analyticAt] with w hw ha
    have dd := (ha.differentiableAt.hasDerivAt.fun_pow (m+2)).congr_of_eventuallyEq hw
    simpa only [show m+2-1=m+1 by omega] using dd.deriv
  have d₂ : ∀ᶠ w in 𝓝 (0:ℂ), deriv ζ (p w)*(2*w) =
      2*χ w*deriv χ w := by
    filter_upwards [eventually_eventually_nhds.mpr e,aχ.eventually_analyticAt,
        pt.eventually aζ.eventually_analyticAt] with w hw hχ hζ
    have dp : HasDerivAt p (2*w) w := by
      simpa only [p,id_eq,Nat.cast_ofNat,show 2-1=1 by decide,pow_one,mul_one]
        using ((hasDerivAt_id w).fun_pow 2).const_add a
    have der := (hζ.differentiableAt.hasDerivAt.comp w dp).deriv
    have eq : (ζ ∘ p) =ᶠ[𝓝 w] fun z => (χ z)^2 := hw
    rw [← der,eq.deriv_eq]
    simpa only [Nat.cast_ofNat,show 2-1=1 by decide,pow_one] using
      (hχ.differentiableAt.hasDerivAt.fun_pow 2).deriv
  have pull : ∀ᶠ w in 𝓝[≠] (0:ℂ), q (p w) =
      (((m+2:ℕ):ℂ)/2)^2 * (ζ (p w))^m * (deriv ζ (p w))^2 := by
    filter_upwards [Fd.filter_mono nhdsWithin_le_nhds,d₁.filter_mono nhdsWithin_le_nhds,
      d₂.filter_mono nhdsWithin_le_nhds,e.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w hF hd₁ hd₂ he hn
    have nz : (2*w:ℂ)^2 ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero hn)
    apply mul_right_cancel₀ nz
    calc
      q (p w)*(2*w)^2 = (deriv F w)^2 := hF.symm
      _ = ((((m+2:ℕ):ℂ)/2)^2 * (ζ (p w))^m) * (deriv ζ (p w)*(2*w))^2 := by
        rw [hd₁,hd₂,he,pow_succ]
        rw [← pow_mul, Nat.mul_comm 2 m,pow_mul]
        ring
      _ = _ := by ring
  let r : ℂ → ℂ := fun z => (z-a)^((2:ℂ)⁻¹)
  have rs (z : ℂ) : (r z)^2 = z-a :=
    Complex.cpow_nat_inv_pow (z-a) (n := 2) (by decide)
  have r0 : r a = 0 := eq_zero_of_pow_eq_zero (by rw [rs,sub_self])
  have rc : ContinuousAt r a := continuousAt_square_root_zero.comp_of_eq
    (continuous_id.sub continuous_const).continuousAt (sub_self a)
  have rt : Tendsto r (𝓝[≠] a) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(show Tendsto r (𝓝 a) (𝓝 0) by simpa only [r0] using rc.tendsto).mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun he => hz (sub_eq_zero.mp (by rw [← rs z,he,zero_pow (by decide : 2 ≠ 0)]))
  filter_upwards [rt.eventually pull] with z hz
  have ep : p (r z) = z := by simp only [p,rs]; ring
  rwa [ep] at hz

/-- A simple pole becomes a regular nondegenerate differential on the
square-pullback. Equality is on the punctured germ, since the original
coefficient need not be defined at the pole. -/
theorem simple_pole_branched_development {q u : ℂ → ℂ} {a : ℂ}
    (au : AnalyticAt ℂ u a) (u0 : u a ≠ 0)
    (form : ∀ᶠ z in 𝓝[≠] a, (z-a)*q z = u z) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F 0 = 0 ∧ deriv F 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝[≠] (0:ℂ), (deriv F w)^2 = q (a+w^2)*(2*w)^2 := by
  let p : ℂ → ℂ := fun w => a+w^2
  have ap : AnalyticAt ℂ p 0 := analyticAt_const.add (analyticAt_id.fun_pow 2)
  have pa : p 0 = a := by simp [p]
  let h : ℂ → ℂ := fun w => 4*u (p w)
  have ah : AnalyticAt ℂ h 0 := analyticAt_const.mul (au.comp_of_eq ap pa)
  have h0 : h 0 ≠ 0 := mul_ne_zero (by norm_num) (by rwa [pa])
  obtain ⟨F,aF,F0,Fd,eq⟩ := regular_development ah h0
  refine ⟨F,aF,F0,Fd,?_⟩
  have tp : Tendsto p (𝓝[≠] (0:ℂ)) (𝓝[≠] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(show Tendsto p (𝓝 0) (𝓝 a) from pa ▸ ap.continuousAt).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun he => hw (eq_zero_of_pow_eq_zero (by simpa [p] using he : w^2 = 0))
  have eq' := tp.eventually form
  filter_upwards [eq.filter_mono nhdsWithin_le_nhds,eq'] with w hw he
  change (deriv F w)^2 = 4*u (p w) at hw
  have hp : p w-a = w^2 := by simp [p]
  rw [hp] at he
  change (deriv F w)^2 = q (p w)*(2*w)^2
  rw [hw,← he]
  ring

/-- Exact unramified normal form at a genuine simple pole. In the
coordinate ζ the differential is dζ²/(4ζ), with developing map √ζ.
This is the local analytic model of a cone of total angle π. -/
theorem simple_pole_normal_coordinate {q u : ℂ → ℂ} {a : ℂ}
    (au : AnalyticAt ℂ u a) (u0 : u a ≠ 0)
    (form : ∀ᶠ z in 𝓝[≠] a, (z-a)*q z = u z) :
    ∃ ζ : ℂ → ℂ, AnalyticAt ℂ ζ a ∧ ζ a = 0 ∧ deriv ζ a ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] a, 4 * ζ z * q z = (deriv ζ z)^2 := by
  obtain ⟨r,ar,r0,req⟩ := analytic_root_at au u0 (n := 2) (by decide)
  let p : ℂ → ℂ := fun w => a+w^2
  have ap : AnalyticAt ℂ p 0 := analyticAt_const.add (analyticAt_id.fun_pow 2)
  have pa : p 0 = a := by simp [p]
  have pt : Tendsto p (𝓝 0) (𝓝 a) := by simpa only [pa] using ap.continuousAt.tendsto
  let f : ℂ → ℂ := fun w => 2*r (p w)
  have af : AnalyticAt ℂ f 0 := analyticAt_const.mul (ar.comp_of_eq ap pa)
  have f0 : f 0 ≠ 0 := mul_ne_zero two_ne_zero (by rwa [pa])
  obtain ⟨F,aF,F0,Fd⟩ := analytic_primitive_at af
  have Fd0 : deriv F 0 ≠ 0 := by rwa [Fd.self_of_nhds]
  have par (w : ℂ) : f (-w) = -(-1:ℂ)*f w := by simp [f,p]
  have Fp := primitive_parity aF F0 Fd (-1) par
  let g := dslope F 0
  have ag : AnalyticAt ℂ g 0 := aF.dslope 0
  have g0 : g 0 ≠ 0 := by rwa [show g 0 = deriv F 0 from dslope_same F 0]
  have fact (w : ℂ) : F w = w * g w := by
    have h := sub_smul_dslope F (0:ℂ) w
    simpa only [F0,sub_zero,smul_eq_mul,g] using h.symm
  have ge : ∀ᶠ w in 𝓝 (0:ℂ), g (-w) = g w := by
    filter_upwards [Fp] with w hw
    by_cases h : w = 0
    · simp [h]
    · rw [fact (-w),fact w,neg_mul] at hw
      exact mul_left_cancel₀ h (neg_injective (by simpa only [neg_one_mul] using hw))
  obtain ⟨H,aH,H0,He⟩ := even_germ_descends ag ge
  let h : ℂ → ℂ := fun z => H (z-a)
  have ah : AnalyticAt ℂ h a := aH.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self a)
  let ζ : ℂ → ℂ := fun z => (z-a)*(h z)^2
  have aζ : AnalyticAt ℂ ζ a := (analyticAt_id.sub analyticAt_const).mul (ah.fun_pow 2)
  have ζ0 : ζ a = 0 := by simp [ζ]
  have ζd : deriv ζ a ≠ 0 := by
    have d := (((hasDerivAt_id a).sub_const a).mul
      (ah.differentiableAt.hasDerivAt.fun_pow 2)).deriv
    have de : deriv ζ a = (g 0)^2 := by
      have e : (fun z => z-a) * (fun z => (H (z-a))^2) = ζ := by
        funext z; simp only [ζ,h,Pi.mul_apply]
      simpa only [id_eq,sub_self,one_mul,zero_mul,add_zero,h,H0,e] using d
    rw [de]
    exact pow_ne_zero _ g0
  refine ⟨ζ,aζ,ζ0,ζd,?_⟩
  have e : ∀ᶠ w in 𝓝 (0:ℂ), ζ (p w) = (F w)^2 := by
    filter_upwards [He] with w hw
    have hp : p w - a = w^2 := by simp [p]
    change (p w-a)*(H (p w-a))^2 = (F w)^2
    rw [hp,hw,fact,mul_pow]
  have d₂ : ∀ᶠ w in 𝓝 (0:ℂ), deriv ζ (p w)*(2*w) = 2*F w*deriv F w := by
    filter_upwards [eventually_eventually_nhds.mpr e,aF.eventually_analyticAt,
        pt.eventually aζ.eventually_analyticAt] with w hw hF hζ
    have dp : HasDerivAt p (2*w) w := by
      simpa only [p,id_eq,Nat.cast_ofNat,show 2-1=1 by decide,pow_one,mul_one]
        using ((hasDerivAt_id w).fun_pow 2).const_add a
    have der := (hζ.differentiableAt.hasDerivAt.comp w dp).deriv
    have eq : (ζ ∘ p) =ᶠ[𝓝 w] fun z => (F z)^2 := hw
    rw [← der,eq.deriv_eq]
    simpa only [Nat.cast_ofNat,show 2-1=1 by decide,pow_one] using
      (hF.differentiableAt.hasDerivAt.fun_pow 2).deriv
  have pt' : Tendsto p (𝓝[≠] (0:ℂ)) (𝓝[≠] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨pt.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun he => hw (eq_zero_of_pow_eq_zero (by simpa [p] using he : w^2 = 0))
  have Fsq : ∀ᶠ w in 𝓝[≠] (0:ℂ), (deriv F w)^2 = q (p w)*(2*w)^2 := by
    filter_upwards [Fd.filter_mono nhdsWithin_le_nhds,pt'.eventually form] with w hw he
    change deriv F w = 2*r (p w) at hw
    have hp : p w-a = w^2 := by simp [p]
    rw [hw,mul_pow,req,← he,hp]
    ring
  have pull : ∀ᶠ w in 𝓝[≠] (0:ℂ), 4 * ζ (p w) * q (p w) = (deriv ζ (p w))^2 := by
    filter_upwards [Fsq,d₂.filter_mono nhdsWithin_le_nhds,e.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w hF hd he hn
    have nz : (2*w:ℂ)^2 ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero hn)
    apply mul_right_cancel₀ nz
    calc
      4*ζ (p w)*q (p w)*(2*w)^2 = 4*(F w)^2*(q (p w)*(2*w)^2) := by rw [he]; ring
      _ = (2*F w*deriv F w)^2 := by rw [← hF]; ring
      _ = _ := by rw [← hd,mul_pow]
  let ρ : ℂ → ℂ := fun z => (z-a)^((2:ℂ)⁻¹)
  have rs (z : ℂ) : (ρ z)^2 = z-a :=
    Complex.cpow_nat_inv_pow (z-a) (n := 2) (by decide)
  have r0 : ρ a = 0 := eq_zero_of_pow_eq_zero (by rw [rs,sub_self])
  have rc : ContinuousAt ρ a := continuousAt_square_root_zero.comp_of_eq
    (continuous_id.sub continuous_const).continuousAt (sub_self a)
  have rt : Tendsto ρ (𝓝[≠] a) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(show Tendsto ρ (𝓝 a) (𝓝 0) by simpa only [r0] using rc.tendsto).mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun he => hz (sub_eq_zero.mp (by rw [← rs z,he,zero_pow (by decide : 2 ≠ 0)]))
  filter_upwards [rt.eventually pull] with z hz
  have ep : p (ρ z) = z := by simp only [p,rs]; ring
  rwa [ep] at hz

section Surface
open Surface Surface.FiniteType
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {P : Set X}

/-- A marked point of a quadratic differential is either removable
(after extending its coefficient) or has a genuine simple pole. -/
theorem marked_coefficient_germ (q : QuadraticDifferential P) (e : Coordinate X)
    (a : ℂ) (ha : a ∈ e.val.target) (hp : e.val.symm a ∈ P) :
    (∃ v : ℂ → ℂ, AnalyticAt ℂ v a ∧
      ∀ᶠ z in 𝓝[≠] a, q.coeff e z = v z) ∨
    (∃ u : ℂ → ℂ, AnalyticAt ℂ u a ∧ u a ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] a, (z-a)*q.coeff e z = u z) := by
  obtain ⟨u,au,eq⟩ := q.simple e a ha hp
  by_cases h : u a = 0
  · left
    refine ⟨dslope u a,au.dslope a,?_⟩
    filter_upwards [eq,self_mem_nhdsWithin] with z hz hn
    have e := sub_smul_dslope u a z
    rw [h,sub_zero,smul_eq_mul] at e
    exact mul_left_cancel₀ (sub_ne_zero.mpr hn) (hz.trans e.symm)
  · exact Or.inr ⟨u,au,h,eq⟩

/-- An unmarked point of a nonzero local germ has finite zero order and
admits the branched developing coordinate of that order. -/
theorem unmarked_coefficient_development (q : QuadraticDifferential P)
    (e : Coordinate X) (a : ℂ) (ha : a ∈ e.val.target) (hp : e.val.symm a ∉ P)
    (nz : ¬∀ᶠ z in 𝓝 a, q.coeff e z = 0) :
    ∃ (m : ℕ) (F χ : ℂ → ℂ), AnalyticAt ℂ F 0 ∧ F 0 = 0 ∧
      AnalyticAt ℂ χ 0 ∧ χ 0 = 0 ∧ deriv χ 0 ≠ 0 ∧
      (∀ᶠ w in 𝓝 (0:ℂ), (deriv F w)^2 = q.coeff e (a+w^2)*(2*w)^2) ∧
      (∀ᶠ w in 𝓝 (0:ℂ), F w = (χ w)^(m+2)) := by
  obtain ⟨m,u,au,u0,eq⟩ :=
    (q.analytic e a ha hp).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr nz
  exact ⟨m,zero_branched_development m au u0
    (by simpa only [smul_eq_mul] using eq)⟩

/-- The closed-leaf hypothesis ensures that no chart germ vanishes
identically: regular horizontal cylinders cover almost every point. -/
theorem nonzero_germ_of_closed_leaves (q : QuadraticDifferential P)
    (closed : (Presentation.charts X).ClosedLeaves q)
    (e : Coordinate X) (a : ℂ) (ha : a ∈ e.val.target) :
    ¬∀ᶠ z in 𝓝 a, q.coeff e z = 0 := by
  intro zero
  have ev : ∀ᵐ z : ℂ, z ∈ e.val.target →
      ∃ A : Cylinder P, (Presentation.charts X).Maximal q A ∧ e.val.symm z ∈ A.region :=
    closed e
  obtain ⟨z,hz,ht,hzero⟩ := (Measure.dense_of_ae ev).inter_nhds_nonempty
    (inter_mem (e.val.open_target.mem_nhds ha) zero)
  obtain ⟨A,hA,w,hw,eq⟩ := hz ht
  have src : A.g w ∈ e.val.source := eq ▸ e.val.map_target ht
  have h := hA.1 w hw e src
  change q.coeff e (e.val (A.g w)) * deriv (e.val ∘ A.g) w ^ 2 = 1 at h
  rw [eq,e.val.right_inv ht,hzero,zero_mul] at h
  exact zero_ne_one h

/-- Exact unramified normal coordinates at all unmarked points of a
differential satisfying the closed-leaf hypothesis. -/
theorem unmarked_normal_coordinate_of_nonzero_germ (q : QuadraticDifferential P)
    (e : Coordinate X) (a : ℂ) (ha : a ∈ e.val.target) (hp : e.val.symm a ∉ P)
    (nz : ¬∀ᶠ z in 𝓝 a, q.coeff e z = 0) :
    ∃ (m : ℕ) (ζ : ℂ → ℂ), AnalyticAt ℂ ζ a ∧ ζ a = 0 ∧ deriv ζ a ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] a, q.coeff e z =
        (((m+2:ℕ):ℂ)/2)^2 * (ζ z)^m * (deriv ζ z)^2 := by
  obtain ⟨m,u,au,u0,eq⟩ := (q.analytic e a ha hp).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
    nz
  exact ⟨m,zero_normal_coordinate m au u0 (by simpa only [smul_eq_mul] using eq)⟩

theorem unmarked_normal_coordinate (q : QuadraticDifferential P)
    (closed : (Presentation.charts X).ClosedLeaves q)
    (e : Coordinate X) (a : ℂ) (ha : a ∈ e.val.target) (hp : e.val.symm a ∉ P) :
    ∃ (m : ℕ) (ζ : ℂ → ℂ), AnalyticAt ℂ ζ a ∧ ζ a = 0 ∧ deriv ζ a ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] a, q.coeff e z =
        (((m+2:ℕ):ℂ)/2)^2 * (ζ z)^m * (deriv ζ z)^2 :=
  unmarked_normal_coordinate_of_nonzero_germ q e a ha hp
    (nonzero_germ_of_closed_leaves q closed e a ha)

end Surface

end RiemannSurface.Flat
end
