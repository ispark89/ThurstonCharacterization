/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.AxisSeparation

@[expose] public section
/-! # Embedded, disjoint simultaneous collars

Compare two universal covers in disk coordinates at a proposed common
point. The two band estimates force the axes to agree. For a simple
closed geodesic the resulting identification is an integral period of
the cylinder. For geodesics with disjoint traces this is impossible. -/

open Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Surface.Collar.Holonomy
open Complex U Polar
namespace Bands

theorem boost {z : ℂ} (hz : z ∈ disk) : ∃ m : U, m.valid ∧ m.act 0 = z := by
  let s := Real.sqrt (1 - normSq z)
  have h := sub_pos.mpr (inside.mp hz)
  have sp : 0 < s := Real.sqrt_pos.mpr h
  have sq : s^2 = 1 - normSq z := Real.sq_sqrt h.le
  refine ⟨⟨(s:ℂ)⁻¹,z / s⟩,?_,?_⟩
  · simp only [valid,normSq_inv,normSq_div,normSq_ofReal,← pow_two]
    field_simp
    linarith
  · simp only [act,den,mul_zero,zero_add,map_inv₀,conj_ofReal,div_inv_eq_mul]
    exact div_mul_cancel₀ _ (ofReal_ne_zero.mpr sp.ne')

theorem rotate {w : ℂ} (hw : normSq w = 1) :
    ∃ n : U, n.valid ∧ ∀ z : ℂ, n.act z = w*z := by
  obtain ⟨k,hk⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
  have eq := congrArg normSq hk
  rw [map_pow,hw] at eq
  have hn : normSq k = 1 := by nlinarith [normSq_nonneg k]
  refine ⟨⟨k,0⟩,by simp [valid,hn],?_⟩
  intro z
  have cn : conj k ≠ 0 := normSq_pos.mp (by rw [normSq_conj,hn];norm_num)
  simp only [act,den,map_zero,zero_mul,zero_add,add_zero]
  rw [div_eq_iff cn,← hk]
  have kn : k*conj k = 1 := by rw [mul_conj,hn,ofReal_one]
  linear_combination (-k*z) * kn

def auto {m : U} (v : m.valid) : disk ≃ₜ disk where
  toFun z := ⟨_, maps v z.property⟩
  invFun z := ⟨_, maps (inv_valid v) z.property⟩
  left_inv z := Subtype.ext (act_inv v z.property)
  right_inv z := Subtype.ext (inv_act v z.property)
  continuous_toFun := (Deck.hol v).continuousOn.domRestrict.subtype_mk _
  continuous_invFun := (Deck.hol (inv_valid v)).continuousOn.domRestrict.subtype_mk _

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {C : Cover X} {g h : ClosedGeodesic C} {p q : ℂ → X}

omit [T2Space X] in
theorem match_point (u : AxisCover g p) (v : AxisCover h q)
    {z w : ℂ} (hz : z ∈ disk) (hw : w ∈ disk) (eq : p z = q w) :
    ∃ m, Bridge p q m ∧ m.act w = z := by
  obtain ⟨a,va,ea⟩ := boost hz
  obtain ⟨b,vb,eb⟩ := boost hw
  have cp : IsCoveringMap (disk.domRestrict (p ∘ a.act)) :=
    u.cov.comp_homeomorph (auto va)
  have cq : IsCoveringMap (disk.domRestrict (q ∘ b.act)) :=
    v.cov.comp_homeomorph (auto vb)
  obtain ⟨r,hr,rel⟩ := disk_rotation cp cq
    (u.hol.comp (Deck.hol va).mdifferentiableOn (maps va))
    (v.hol.comp (Deck.hol vb).mdifferentiableOn (maps vb))
    (by simp only [Function.comp_apply,ea,eb,eq])
  obtain ⟨m,vm,em⟩ := rotate hr
  have vi := inv_valid vb
  refine ⟨a*m*b⁻¹, ⟨mul_valid (mul_valid va vm) vi,?_⟩,?_⟩
  · intro x hx
    have eq' := rel _ (maps vi hx)
    simp only [Function.comp_apply,inv_act vb hx] at eq'
    rw [act_mul (mul_valid va vm) vi hx,act_mul va vm (maps vi hx),em,eq']
  · rw [act_mul (mul_valid va vm) vi hw,act_mul va vm (maps vi hw),em,
      show b⁻¹.act w = 0 from eb ▸ act_inv vb origin,mul_zero,ea]

theorem collide (u : AxisCover g p) (v : AxisCover h q)
    {z w : ℂ} (hz : z ∈ disk) (hw : w ∈ disk) (eq : p z = q w)
    (l : |Y z| < Real.sinh (2 * eta g.length)) (k : |Y w| < Real.sinh (2 * eta h.length)) :
    ∃ m, Bridge p q m ∧ m.act w = z ∧ ∃ s t : ℝ, m.act ↑(Real.tanh s) = ↑(Real.tanh t) := by
  obtain ⟨m,e,me⟩ := match_point u v hz hw eq
  refine ⟨m,e,me,meet_weak g.pos h.pos u.transl v.transl u.cov e ?_⟩
  by_contra! lt
  have lo := both_bound u v e lt
  rw [← me] at l
  exact lo.not_gt (overlap e.1 hw l k)

theorem dilate (t : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (A t).act (cay I z) = cay I (↑(Real.exp (2*t))*z) := by
  have hi : 0 < I.im := by simp
  have h := den_ne (A_valid t) (inside.mpr (cay_disk hi hz))
  have hr : 0 < (↑(Real.exp (2*t))*z:ℂ).im := by
    rw [mul_im,ofReal_im,ofReal_re,zero_mul,add_zero]; positivity
  conv => rhs; unfold cay
  rw [act,div_eq_div_iff h (away_conj hi hr)]
  simp only [A,den,cay,conj_I,conj_ofReal,sub_neg_eq_add]
  have ne : z + I ≠ 0 := by simpa using away_conj hi hz
  field_simp
  have e : (Real.exp (2*t):ℂ) * (Real.cosh t - (Real.sinh t:ℂ)) =
      (Real.cosh t:ℂ) + Real.sinh t := by
    rw [← ofReal_sub,← ofReal_mul,← ofReal_add,Real.cosh_sub_sinh,
      Real.cosh_add_sinh,← Real.exp_add,show 2*t + -t = t by ring]
  linear_combination (-2*I*z)*e

theorem to_disk {z : ℂ} (hz : z ∈ halfPlane) : cay I z ∈ disk :=
  inside.mpr (cay_disk (by simp) hz)

theorem orbit {l : ℝ} (hl : 0 < l) {z w : ℂ} (hz : z ∈ halfPlane) (hw : w ∈ halfPlane) :
    cylinder l z = cylinder l w ↔ ∃ j : ℤ, (A (j*l)).act (cay I w) = cay I z := by
  rw [← same_orbit hl hz hw]
  apply exists_congr
  intro j
  have he : chart l (unchart l w+j) = ↑(Real.exp (2*(↑j*l))) * w := by
    have q := congrArg (fun u => (Real.exp (2*(↑j*l)):ℂ)*u) (chart_right hl hw)
    rw [← q]
    change chart l _ = _ * chart l _
    unfold chart
    rw [mul_add,Complex.exp_add,Complex.ofReal_exp,show ((↑(2*(↑j*l) : ℝ)):ℂ) =
        ((↑(2*l:ℝ)):ℂ) * j by push_cast;ring]
    ring
  rw [dilate _ (show 0 < w.im from hw),← he]
  have mem := Strip.add_int (unchart_full hl hw) j
  constructor
  · intro e
    rw [← e,chart_right hl hz]
  · intro e
    have d := congrArg (uncay I) e
    rw [uncay_cay (by simp) (chart_full hl mem),uncay_cay (by simp) hz] at d
    rw [← d,chart_left hl mem]


omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem normalize (g : ClosedGeodesic C) (s : g.Simple) :
    ∃ (f : ℂ → ℂ) (p : ℂ → X), PlaneIsometry f ∧ AxisCover g p ∧
      (∀ z ∈ halfPlane, C.proj (f z) = p (cay I z)) ∧
      IsOpen ((C.proj ∘ f) '' band g.length) := by
  obtain ⟨f,k,df,dk,hf,hk,L,R,onAxis,metric⟩ := line_normalized g.liftLine
  have hi : 0 < I.im := by simp
  have hf' : MapsTo (uncay I) disk halfPlane := fun _ h => uncay_upper hi (inside.mp h)
  have hk' : MapsTo (cay I) halfPlane disk := fun _ h => inside.mpr (cay_disk hi h)
  have df' : DifferentiableOn ℂ (uncay I) disk := by
    have h : ∀ z ∈ disk, 1-z ≠ 0 := fun _ hz => disk_denom (inside.mp hz)
    unfold uncay
    fun_prop (disch := assumption)
  have dk' : DifferentiableOn ℂ (cay I) halfPlane := by
    have h : ∀ z ∈ halfPlane, z - conj I ≠ 0 := fun _ hz => away_conj hi hz
    unfold cay
    fun_prop (disch := assumption)
  let e : disk ≃ₜ ↥halfPlane := {
    toFun := fun z => ⟨f (uncay I z), hf (hf' z.property)⟩
    invFun := fun z => ⟨cay I (k z), hk' (hk z.property)⟩
    left_inv := by
      intro z
      apply Subtype.ext
      change cay I (k (f (uncay I z))) = z.val
      rw [L (hf' z.property),cay_uncay hi (inside.mp z.property)]
    right_inv := by
      intro z
      apply Subtype.ext
      change f (uncay I (cay I (k z))) = z.val
      rw [uncay_cay hi (hk z.property),R z.property]
    continuous_toFun := ((df.continuousOn.comp df'.continuousOn hf').domRestrict.subtype_mk _)
    continuous_invFun := ((dk'.continuousOn.comp dk.continuousOn hk).domRestrict.subtype_mk _) }
  let p := C.proj ∘ f ∘ uncay I
  have cov : IsCoveringMap (disk.domRestrict p) := C.covering.comp_homeomorph e
  have hp : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p disk :=
    (C.holomorphic.comp df.mdifferentiableOn hf).comp df'.mdifferentiableOn hf'
  have eq (z : ℂ) (hz : z ∈ halfPlane) : C.proj (f z) = p (cay I z) := by
    simp only [p,Function.comp_apply,uncay_cay hi hz]
  refine ⟨f,p,⟨⟨hf,L.injOn,fun z hz => ⟨k z,hk hz,R hz⟩⟩,?_⟩,⟨cov,hp,?_,s⟩,eq,?_⟩
  · intro z hz w hw
    simpa only [L hz,L hw] using (metric _ (hf hz) _ (hf hw)).symm
  · intro u
    rw [← cay_tanh,← eq _ (axis_upper _),onAxis]; rfl
  · have op : IsOpen (band g.length) := by
      rw [show band g.length = {z : ℂ | ‖z‖ < z.im * Real.cosh (2*eta g.length)}
        from Set.ext (fun _ => band_cos g.pos)]
      exact isOpen_lt continuous_norm (Complex.continuous_im.mul continuous_const)
    let T := fun z : disk => uncay I z
    have cont : Continuous T := df'.continuousOn.domRestrict
    have im : (C.proj ∘ f) '' band g.length = disk.domRestrict p '' (T ⁻¹' band g.length) := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        refine ⟨⟨_,hk' hz.1⟩, ?_, (eq z hz.1).symm⟩
        change uncay I (cay I z) ∈ band _
        rwa [uncay_cay hi hz.1]
      · rintro ⟨z,hz,rfl⟩
        exact ⟨T z,hz,rfl⟩
    rw [im]
    exact cov.isOpenMap _ (op.preimage cont)

/-- A band projects with only the expected integer identifications.
The last clause retains the disk coordinates for comparing different bands. -/
theorem embedded (g : ClosedGeodesic C) (s : g.Simple) :
    ∃ (S : Set X) (p : ℂ → X), IsModelCollar g S ∧ AxisCover g p ∧
      ∀ x ∈ S, ∃ z ∈ disk, p z = x ∧ |Y z| < Real.sinh (2*eta g.length) := by
  obtain ⟨f,p,iso,u,eq,op⟩ := normalize g s
  refine ⟨_,p,⟨op,f,iso,?_,rfl,?_⟩,u,?_⟩
  · intro t
    rw [eq _ (axis_upper _),cay_tanh,u.line]
  · intro z hz w hw
    rw [eq _ hz.1,eq _ hw.1,orbit g.pos hz.1 hw.1]
    constructor
    · intro a
      obtain ⟨m,d,e,t,r,hit⟩ := collide u u (to_disk hz.1) (to_disk hw.1) a
        (band_Y g.pos hz) (band_Y g.pos hw)
      obtain ⟨j,same⟩ := u.coincide (m := m) ⟨d.1,d.2⟩ hit
      exact ⟨j,(same _ (to_disk hw.1)).symm.trans e⟩
    · rintro ⟨j,jh⟩
      have per : Function.Periodic g.path g.length := g.periodic
      have move := u.shift (per.zsmul j)
      rw [zsmul_eq_mul] at move
      rw [← jh, move.2 _ (to_disk hw.1)]
  · rintro x ⟨z,hz,rfl⟩
    exact ⟨_,to_disk hz.1,(eq _ hz.1).symm,band_Y g.pos hz⟩

theorem simultaneous {n : ℕ} (g : Fin n → ClosedGeodesic C)
    (hs : ∀ i, (g i).Simple)
    (hd : ∀ i j, i ≠ j → Disjoint (g i).trace (g j).trace) :
    ∃ U : Fin n → Set X, (∀ i, IsModelCollar (g i) (U i)) ∧
      ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
  choose S p hS u lifts using fun i => embedded (g i) (hs i)
  refine ⟨S,hS,fun i j ne => Set.disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨z,hz,ez,l⟩ := lifts i x hx
  obtain ⟨w,hw,ew,k⟩ := lifts j x hy
  obtain ⟨m,e,_,a,b,hit⟩ := collide (u i) (u j) hz hw (ez.trans ew.symm) l k
  have h := e.2 _ (tanh_inside a)
  rw [hit,(u i).line,(u j).line] at h
  exact Set.disjoint_left.mp (hd i j ne) (mem_range_self b) ⟨a,h.symm⟩

end Bands
end Surface.Collar.Holonomy
end
