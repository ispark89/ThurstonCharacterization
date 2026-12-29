/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.AxisBoundary

@[expose] public section
open Surface Surface.Curves
/-! # A simple loop's freely homotopic periodic geodesic has simple image. -/
open Set Function Filter Topology Complex Bornology
open scoped Manifold ContDiff unitInterval ComplexConjugate OnePoint
noncomputable section
namespace Surface.Collar.Holonomy
open Bands Polar Curves

variable {Y : Type} [TopologicalSpace Y] {p : ℂ → Y}

/-- Lift the free homotopy backwards, keeping the exact monodromy of
the periodic real diameter. The lifting argument uses only the covering. -/
theorem lift_with_axis_period (cov : IsCoveringMap (disk.domRestrict p))
    {f : ℝ → Y} (cf : Continuous f) (per : Periodic f 1)
    {L : ℝ} (deck : Deck p (A L))
    (mv : Move ∅ f (fun t => p (Real.tanh (L*t):ℂ))) :
    ∃ u : ContinuousMap ℝ disk, (∀ t, p (u t) = f t) ∧
      ∀ t : ℝ, (A L).act (u t) = u (t+1) := by
  obtain ⟨H,_,loop,start,last⟩ := mv.symm
  have ct : Continuous Real.tanh := by
    change Continuous (fun t : ℝ => Real.tanh t)
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun t => (Real.cosh_pos t).ne')
  let a : ContinuousMap I disk :=
    ⟨fun s => ⟨(Real.tanh (L*(s:ℝ)):ℂ),tanh_inside _⟩,
      (Complex.continuous_ofReal.comp (ct.comp
        (continuous_const.mul continuous_subtypeVal))).subtype_mk _⟩
  have base (s : I) : H (0,s) = (disk.domRestrict p) (a s) := start s
  let F := cov.liftHomotopy H a base
  have proj (z : I × I) : p (F z) = H z :=
    congrFun (cov.liftHomotopy_lifts H a base) z
  have zero (s : I) : F (0,s) = a s := cov.liftHomotopy_zero H a base s
  let v : I → disk := fun r => ⟨(A L).act (F (r,0)),U.maps deck.1 (F (r,0)).property⟩
  let w : I → disk := fun r => F (r,1)
  have cv : Continuous v := (((Deck.hol deck.1).continuousOn.comp_continuous
    (continuous_subtypeVal.comp (F.continuous.comp (continuous_id.prodMk continuous_const)))
    (fun r => (F (r,0)).property)).subtype_mk _)
  have cw : Continuous w := F.continuous.comp (continuous_id.prodMk continuous_const)
  have eq : (disk.domRestrict p) ∘ v = (disk.domRestrict p) ∘ w := by
    funext r
    change p ((A L).act (F (r,0))) = p (F (r,1))
    rw [deck.2 _ (F (r,0)).property,proj,proj,loop]
  have eq0 : v 0 = w 0 := by
    apply Subtype.ext
    change (A L).act (F (0,0)) = (F (0,1)).val
    rw [zero,zero]
    change (A L).act (Real.tanh (L*0):ℂ) = (Real.tanh (L*1):ℂ)
    rw [A_line]
    simp
  have close := cov.eq_of_comp_eq cv cw eq 0 eq0
  have liftEnd : (A L).act (F (1,0)) = (F (1,1)).val :=
    congrArg Subtype.val (congrFun close 1)
  obtain ⟨u,⟨st,pr⟩,_⟩ := cov.existsUnique_continuousMap_lifts ⟨f,cf⟩ 0 (F (1,0))
    ((proj (1,0)).trans (last 0))
  have pr' (t : ℝ) : p (u t) = f t := congrFun pr t
  have onI : (fun s : I => u (s:ℝ)) = fun s : I => F (1,s) := by
    apply cov.eq_of_comp_eq (u.continuous.comp continuous_subtypeVal)
      (F.continuous.comp (continuous_const.prodMk continuous_id)) _ 0 st
    funext s
    change p (u (s:ℝ)) = p (F (1,s))
    rw [pr',proj,last]
  have u1 : (A L).act (u 0) = (u 1).val := by
    rw [st,show u 1 = F (1,1) from congrFun onI 1]
    exact liftEnd
  let B : ℝ → disk := fun t => ⟨(A L).act (u t),U.maps deck.1 (u t).property⟩
  let D : ℝ → disk := fun t => u (t+1)
  have cB : Continuous B := ((Deck.hol deck.1).continuousOn.comp_continuous
    (continuous_subtypeVal.comp u.continuous) (fun t => (u t).property)).subtype_mk _
  have cD : Continuous D := u.continuous.comp (continuous_id.add continuous_const)
  have e : (disk.domRestrict p) ∘ B = (disk.domRestrict p) ∘ D := by
    funext t
    change p ((A L).act (u t)) = p (u (t+1))
    rw [deck.2 _ (u t).property,pr',pr',per]
  have same : B 0 = D 0 := Subtype.ext (by simpa [B,D] using u1)
  exact ⟨u,pr',fun t => congrArg Subtype.val (congrFun (cov.eq_of_comp_eq cB cD e 0 same) t)⟩

/-- Conjugating the real diameter translation by the inverse Cayley
transform gives the positive real dilation exp(2L). -/
theorem uncay_A (L : ℝ) {z : ℂ} (hz : z ∈ disk) :
    uncay Complex.I ((A L).act z) = (Real.exp (2*L):ℂ) * uncay Complex.I z := by
  have d := U.den_ne (A_valid L) hz
  have ne := disk_denom (inside.mp hz)
  have ne' := disk_denom (inside.mp (U.maps (A_valid L) hz))
  have e : (Real.exp (2*L):ℂ) =
      ((Real.cosh L:ℂ)+Real.sinh L)/((Real.cosh L:ℂ)-Real.sinh L) := by
    rw [← Complex.ofReal_add,← Complex.ofReal_sub,← Complex.ofReal_div,
      Real.cosh_add_sinh,Real.cosh_sub_sinh,Real.exp_neg,div_inv_eq_mul,← Real.exp_add]
    congr 2; ring
  rw [e]
  unfold uncay
  simp only [A,U.act,U.den,Complex.conj_ofReal,Complex.conj_I]
  have d' : (↑(Real.sinh L):ℂ) * z + ↑(Real.cosh L) ≠ 0 := by simpa only [A,U.den,Complex.conj_ofReal] using d
  have d'' : (↑(Real.cosh L):ℂ) - ↑(Real.sinh L) ≠ 0 := by
    rw [← Complex.ofReal_sub,Real.cosh_sub_sinh]
    exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have d''' : (↑(Real.cosh L):ℂ) + ↑(Real.sinh L) ≠ 0 := by
    rw [← Complex.ofReal_add,Real.cosh_add_sinh]
    exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have e' : 1-((↑(Real.cosh L):ℂ)*z+↑(Real.sinh L))/
      ((↑(Real.sinh L):ℂ)*z+↑(Real.cosh L)) ≠ 0 := by
    simpa only [U.act,U.den,A,Complex.conj_ofReal] using ne'
  rw [div_eq_iff e']
  field_simp [d',d'',ne]
  ring_nf
  have dn : (↑(Real.cosh L):ℂ) + z * ↑(Real.sinh L) ≠ 0 := by
    convert d' using 1; ring
  field_simp [dn]; ring

/-- Actual ideal limits in disk coordinates for any complete lift
with positive diameter-translation monodromy. -/
theorem diameter_lift_endpoints {u : ℝ → disk} (cu : Continuous u) {L : ℝ} (pos : 0 < L)
    (step : ∀ t : ℝ, (A L).act (u t) = u (t+1)) :
    Tendsto (fun t => (u t).val) atBot (𝓝 (-1:ℂ)) ∧
      Tendsto (fun t => (u t).val) atTop (𝓝 (1:ℂ)) := by
  let w : ℝ → ℂ := fun t => uncay Complex.I (u t)
  have wi (t : ℝ) : w t ∈ halfPlane := uncay_upper (by simp) (inside.mp (u t).property)
  have cw : Continuous w := by
    unfold w uncay
    exact (continuous_const.sub ((continuous_subtypeVal.comp cu).mul continuous_const)).div
      (continuous_const.sub (continuous_subtypeVal.comp cu))
      (fun t => disk_denom (inside.mp (u t).property))
  have hs (t : ℝ) : w (t+1) = (Real.exp (2*L):ℂ)*w t+0 := by
    rw [add_zero]
    change uncay Complex.I (u (t+1)) = _
    rw [← step t,uncay_A L (u t).property]
  have big : 1 < Real.exp (2*L) := Real.one_lt_exp_iff.mpr (by linarith)
  obtain ⟨W,cW,pW,wW,kW,fac⟩ := AffineMonodromy.affine_periodic_factor
    (Real.exp_pos (2*L)) (ne_of_gt big) w cw wi hs
  simp only [zero_div,Complex.ofReal_zero,add_zero] at fac
  obtain ⟨B,bd⟩ := kW.isBounded.exists_norm_le
  obtain ⟨z,hz,hmin⟩ := kW.exists_isMinOn ⟨W 0,mem_range_self _⟩
    Complex.continuous_im.continuousOn
  obtain ⟨s,hs'⟩ := hz
  have dpos : 0 < z.im := hs' ▸ wW s
  have d (t : ℝ) : z.im ≤ (W t).im := hmin (mem_range_self t)
  let a := Real.exp (2*L)
  have small : Tendsto w atBot (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (g:=fun t => a^t * B)
      (fun t => ?_) (by simpa using (tendsto_rpow_atBot_of_base_gt_one a big).mul_const B)
    rw [sub_zero,fac t,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (Real.exp_pos _) t)]
    exact mul_le_mul_of_nonneg_left (bd _ (mem_range_self t)) (Real.rpow_pos_of_pos (Real.exp_pos _) t).le
  have large : Tendsto w atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (f:=fun t => a^t*z.im) ?_
      ((tendsto_rpow_atTop_of_base_gt_one a big).atTop_mul_const dpos)
    intro t
    have im := congrArg Complex.im (fac t)
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at im
    have hd := mul_le_mul_of_nonneg_left (d t) (Real.rpow_pos_of_pos (Real.exp_pos (2*L)) t).le
    rw [← im] at hd
    exact hd.trans (Complex.im_le_norm _)
  have reconstruct (t : ℝ) : (u t).val = cay Complex.I (w t) :=
    (cay_uncay (by simp : 0 < Complex.I.im) (inside.mp (u t).property)).symm
  constructor
  · have c : ContinuousAt (cay Complex.I) (0:ℂ) := by
      unfold cay
      exact (continuous_id.sub continuous_const).continuousAt.div
        (continuous_id.sub continuous_const).continuousAt (by simp)
    have e : cay Complex.I 0 = -1 := by simp [cay,Complex.I_ne_zero]
    rw [← e]
    exact (c.tendsto.comp small).congr (fun t => (reconstruct t).symm)
  · have h : Tendsto (fun t => (w t+Complex.I)⁻¹) atTop (𝓝 0) :=
      tendsto_inv₀_cobounded.comp ((tendsto_add_const_cobounded Complex.I).comp large)
    have e (t : ℝ) : (u t).val = 1-(2*Complex.I)*(w t+Complex.I)⁻¹ := by
      rw [reconstruct,cay,Complex.conj_I,sub_neg_eq_add]
      have ne : w t+Complex.I ≠ 0 := by
        intro q
        have h := congrArg Complex.im q
        simp only [Complex.add_im,Complex.I_im,Complex.zero_im] at h
        have : 0 < (w t).im := wi t
        linarith
      field_simp
      ring
    exact (show Tendsto (fun t => 1-(2*Complex.I)*(w t+Complex.I)⁻¹) atTop (𝓝 1) by
      simpa using tendsto_const_nhds.sub (h.const_mul (2*Complex.I))).congr (fun t => (e t).symm)

/-- Compactifying the lift in the disk and using the crosscut obstruction
rules out strict crossings by *any* deck transformation. -/
theorem no_alternating_axes (cov : IsCoveringMap (disk.domRestrict p))
    (f : ℝ → Y) (hf : Simple f) (u : ℝ → disk) (cu : Continuous u)
    (pr : ∀ t, p (u t) = f t) {L : ℝ} (pos : 0 < L)
    (step : ∀ t : ℝ, (A L).act (u t) = u (t+1)) {m : U}
    (deck : Deck p m) : 1 ≤ R m ^ 2 := by
  obtain ⟨lo,hi⟩ := diameter_lift_endpoints cu pos step
  obtain ⟨C,cC,cn,cp,_,ra,all⟩ := compactify_path (continuous_subtypeVal.comp cu) lo hi
  have cball (t : ℝ) : ‖C t‖ ≤ 1 := by
    rcases all t with e|e|⟨s,e⟩
    · simp [e]
    · simp [e]
    · rw [e]
      exact (show ‖(u s).val‖ < 1 by simpa [disk,Metric.mem_ball] using (u s).property).le
  have ci (t : ℝ) (ht : |t| < 1) : ‖C t‖ < 1 := by
    have mem : C t ∈ range (fun t => (u t).val) := ra ▸ mem_image_of_mem C (abs_lt.mp ht)
    obtain ⟨s,e⟩ := mem
    rw [← e]
    simpa [disk,Metric.mem_ball] using (u s).property
  let B := m.act ∘ C
  have cB : Continuous B := by
    exact ((continuous_const.mul cC).add continuous_const).div
      ((continuous_const.mul cC).add continuous_const)
      (fun t => U.den_ne_closed deck.1 (cball t))
  have bi (t : ℝ) (ht : |t| < 1) : ‖B t‖ < 1 := by
    have ht' : C t ∈ disk := by simpa [disk,Metric.mem_ball] using ci t ht
    have h := U.maps deck.1 ht'
    simpa [B,disk,Metric.mem_ball] using h
  have bn : ‖B (-1)‖ = 1 := by
    change ‖m.act (C (-1))‖ = 1
    rw [cn]
    exact U.maps_boundary deck.1 (by simp)
  have bp : ‖B 1‖ = 1 := by
    change ‖m.act (C 1)‖ = 1
    rw [cp]
    exact U.maps_boundary deck.1 (by simp)
  have rb : B '' Ioo (-1) 1 = range (fun t => m.act (u t)) := by
    change (m.act ∘ C) '' Ioo (-1) 1 = _
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      have mem := ra ▸ mem_image_of_mem C ht
      obtain ⟨v,hv⟩ := mem
      exact ⟨v,congrArg m.act hv⟩
    · rintro ⟨t,rfl⟩
      have mem : (u t).val ∈ C '' Ioo (-1:ℝ) 1 := ra.symm ▸ mem_range_self (f:=fun t => (u t).val) t
      obtain ⟨v,hv,e⟩ := mem
      exact ⟨v,hv,congrArg m.act e⟩
  by_contra! h
  have sig := U.alternating deck.1 h
  have sgn : (B (-1)).im * (B 1).im < 0 := by
    simpa [B,cn,cp] using sig
  rcases mul_neg_iff.mp sgn with ⟨p',n⟩|⟨n,p'⟩
  · let J (t : ℝ) := B (-t)
    have cJ : Continuous J := cB.comp continuous_neg
    have jn : ‖J (-1)‖ = 1 := by simpa [J] using bp
    have jp : ‖J 1‖ = 1 := by simpa [J] using bn
    have ji (t : ℝ) (ht : |t| < 1) : ‖J t‖ < 1 := bi (-t) (by simpa using ht)
    have rj : J '' Ioo (-1) 1 = B '' Ioo (-1) 1 := by
      ext z
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨-t,abs_lt.mp (by simpa using (abs_lt.mpr ht : |t| < 1)),rfl⟩
      · rintro ⟨t,ht,rfl⟩
        exact ⟨-t,abs_lt.mp (by simpa using (abs_lt.mpr ht : |t| < 1)),by simp [J]⟩
    exact simple_lift_no_alternation cov f hf u cu pr deck C J cC cJ cn cp ci
      jn jp ji ra (rj.trans rb) ⟨by simpa [J] using n,by simpa [J] using p'⟩
  · exact simple_lift_no_alternation cov f hf u cu pr deck C B cC cB cn cp ci
      bn bp bi ra rb ⟨n,p'⟩

/-- If a deck translate meets the real diameter but does not cross it,
its real-axis action is a translation in the signed hyperbolic parameter. -/
theorem translation_of_non_crossing_hit (cov : IsCoveringMap (disk.domRestrict p))
    {m : U} (deck : Deck p m) (bd : 1 ≤ R m ^ 2) {s t : ℝ}
    (hit : m.act (Real.tanh s:ℂ) = (Real.tanh t:ℂ)) :
    ∃ h : ℝ, ∀ x : ℝ, m.act (Real.tanh x:ℂ) = (Real.tanh (h+x):ℂ) := by
  let x := Real.tanh s
  have xb : x^2 < 1 := by
    have l : -1 < x := Real.neg_one_lt_tanh s
    have r : x < 1 := Real.tanh_lt_one s
    nlinarith [mul_pos (by linarith : 0 < 1+x) (by linarith : 0 < 1-x)]
  have eq := U.real_im (U.den_ne deck.1 (tanh_inside s))
  rw [hit,ofReal_im,zero_mul] at eq
  change 0 = (P m*(1+x^2)+2*Q m*x)/2 at eq
  have pq : Q m^2 ≤ P m^2 := by linarith [R_id deck.1]
  have E : P m*(1+x^2) = -(2*Q m*x) := by linarith
  have sq := congrArg (fun y : ℝ => y^2) E
  have sq' : P m^2*(1+x^2)^2 = 4*Q m^2*x^2 := by nlinarith only [sq]
  have le := mul_le_mul_of_nonneg_left pq (show 0 ≤ 4*x^2 by positivity)
  have P0 : P m = 0 := by
    by_contra! h
    have pp := mul_pos (sq_pos_of_pos (abs_pos.mpr h)) (sq_pos_of_pos (sub_pos.mpr xb))
    rw [sq_abs] at pp
    nlinarith only [sq',le,pp]
  have Q0 : Q m = 0 := by rw [P0,zero_pow (by decide : 2 ≠ 0)] at pq; nlinarith
  let a := m.a.re
  let b := m.b.re
  let c := m.a.im
  let d := m.b.im
  have ac : a*c+b*d = 0 := by unfold a b c d; unfold Q at Q0; linarith
  have ad : a*d+b*c = 0 := by unfold a b c d; unfold P at P0; linarith
  have det : a*a+c*c-(b*b+d*d)=1 := deck.1
  have a0 : a ≠ 0 := by
    have h := deck.trace cov
    change 1 ≤ |a| at h
    intro e
    rw [e,abs_zero] at h
    norm_num at h
  have ab : a^2-b^2 ≠ 0 := by
    intro e
    have e' : (a*d)^2 = (b*c)^2 := by
      have h : a*d = -(b*c) := by linarith
      rw [h,neg_sq]
    have e'' : a^2*(d^2-c^2) = 0 := by nlinarith only [e',congrArg (fun z : ℝ => z*c^2) e]
    have dc := (mul_eq_zero.mp e'').resolve_left (pow_ne_zero _ a0)
    nlinarith
  have c0 : c = 0 := by
    apply (mul_eq_zero.mp (show (a^2-b^2)*c = 0 by linear_combination a*ac-b*ad)).resolve_left ab
  have d0 : d = 0 := by
    rw [c0,mul_zero,add_zero] at ad
    exact (mul_eq_zero.mp ad).resolve_left a0
  have ar : m.a = (a:ℂ) := Complex.ext rfl c0
  have br : m.b = (b:ℂ) := Complex.ext rfl d0
  have det' : a^2-b^2 = 1 := by nlinarith
  rcases lt_or_gt_of_ne a0 with h|h
  · let k := Real.arsinh (-b)
    have bs : Real.sinh k = -b := Real.sinh_arsinh _
    have cs : Real.cosh k = -a := by
      have e := Real.cosh_sq_sub_sinh_sq k
      rw [bs,neg_sq] at e
      have pp := Real.cosh_pos k
      nlinarith
    refine ⟨k,fun x => ?_⟩
    rw [← A_line]
    simp only [U.act,U.den,A,ar,br,cs,bs,Complex.ofReal_neg,map_neg,conj_ofReal,neg_mul,← neg_add,neg_div_neg_eq]
  · let k := Real.arsinh b
    have bs : Real.sinh k = b := Real.sinh_arsinh _
    have cs : Real.cosh k = a := by
      have e := Real.cosh_sq_sub_sinh_sq k
      rw [bs] at e
      have pp := Real.cosh_pos k
      nlinarith
    refine ⟨k,fun x => ?_⟩
    rw [← A_line]
    simp [U.act,U.den,A,ar,br,cs,bs,conj_ofReal]

variable [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Every periodic geodesic freely homotopic to a simple loop has simple
image, using its primitive period. This is independent of the existence
axiom and makes no assumption on the simplicity of the initial geodesic. -/
theorem simple_of_periodic_geodesic {D : Cover Y} {f : ℝ → Y}
    (hf : Simple f) (g : ClosedGeodesic D) {L : ℝ} (pos : 0 < L)
    (per : Periodic g.path L) (mv : Move ∅ f (fun t => g.path (L*t))) :
    g.Simple := by
  obtain ⟨p,cov,hol,line⟩ := disk_projection g 0
  simp only [zero_add] at line
  have deck : Deck p (A L) := A_deck hol (fun t =>
    (line _).trans ((per t).trans (line _).symm))
  have m' : Move ∅ f (fun t => p (Real.tanh (L*t):ℂ)) := by
    rwa [show (fun t => p (Real.tanh (L*t):ℂ)) = (fun t => g.path (L*t)) from funext (fun t => line _)]
  obtain ⟨u,pr,step⟩ := lift_with_axis_period cov hf.cont hf.period deck m'
  apply g.simple_of_noCrossing
  rintro ⟨s,t,eq,⟨w,ne⟩,_⟩
  have h : p (Real.tanh t:ℂ) = p (Real.tanh s:ℂ) := (line t).trans (eq.symm.trans (line s).symm)
  obtain ⟨m,dm,hit⟩ := same_fiber cov hol (tanh_inside t) (tanh_inside s) h
  have bd := no_alternating_axes cov f hf u u.continuous pr pos step dm
  obtain ⟨k,hk⟩ := translation_of_non_crossing_hit cov dm bd hit
  have kt : k+s = t := Real.tanh_injective (Complex.ofReal_injective ((hk s).symm.trans hit))
  apply ne
  rw [← line,← line,← show k+(s+w) = t+w by linarith,← hk]
  exact (dm.2 _ (tanh_inside _)).symm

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

/-- On a punctured sphere an essential simple loop has a freely homotopic
periodic geodesic with simple primitive trace. The traversal period L is
not yet identified with the primitive period; no ambient isotopy is assumed. -/
theorem sphere_simple_periodic_geodesic (sphere : S ≃ₜ OnePoint ℂ)
    (fin : P.Finite) (hf : Simple f) (he : EssentialCurve P (range f))
    (A : UniformizedSurface P) (D : Collar.Cover A.X) :
    ∃ (g : Collar.ClosedGeodesic D) (L : ℝ), g.Simple ∧ 0 < L ∧ Periodic g.path L ∧
      Move P f (fun t => (A.mark (g.path (L*t))).val) := by
  obtain ⟨g,L,lp,per,mv⟩ := sphere_periodic_geodesic sphere fin hf he A D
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
  exact ⟨g,L,Collar.Holonomy.simple_of_periodic_geodesic sf g lp per m,lp,per,mv⟩

end HyperbolicSurface.Representatives
end
