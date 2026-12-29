/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Orientation
@[expose] public section

/-! # The two sides of a sphere curve and homotopy after moving the marks

On a simple circle any two nonvanishing functions have dependent
winding numbers. An extension and splicing argument yields the upper
bound of two complementary components on the sphere.
Moving finitely many marks towards a chosen mark on
each side then reduces the free-homotopy calculation to a twice-punctured
sphere, where integer windings determine suitable powers.
-/
open Surface Thurston Thurston.Sphere Set Filter Topology
open scoped Thurston.Sphere OnePoint Manifold
namespace Surface.Pants
noncomputable section
local instance : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace ℂ Y

variable {P C D : Set Y} {p x y : Y}

abbrev side (C : Set Y) (p : Y) := connectedComponentIn Cᶜ p

theorem closed_of_circle (hC : Nonempty (↥C ≃ₜ Circle)) : IsClosed C :=
  (isCompact_iff_compactSpace.mpr hC.some.symm.compactSpace).isClosed

theorem linked (hC : EssentialCurve P C) : IsPreconnected C := by
  let := hC.1.some.symm.pathConnectedSpace
  exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

theorem point (hC : EssentialCurve P C) : C.Nonempty :=
  ⟨_, (hC.1.some.symm 1).property⟩

theorem open_side_of_circle (hC : Nonempty (↥C ≃ₜ Circle)) (x : Y) : IsOpen (side C x) :=
  (closed_of_circle hC).isOpen_compl.connectedComponentIn

theorem open_side (hC : EssentialCurve P C) (x : Y) : IsOpen (side C x) :=
  open_side_of_circle hC.1 x

theorem same {C : Set Y} {p x y : Y}
    (a : p ∈ side C x) (b : p ∈ side C y) : side C x = side C y :=
  (connectedComponentIn_eq a).trans (connectedComponentIn_eq b).symm

theorem side_sub (x : Y) (C : Set Y) : side C x ⊆ Cᶜ :=
  connectedComponentIn_subset _ _

theorem away (hC : EssentialCurve P C) (hp : p ∈ P) : p ∈ Cᶜ :=
  (disjoint_right.mp hC.2.1 hp)

open Surface.Orientation

private theorem plane_lift {T : Type} [TopologicalSpace T] [SimplyConnectedSpace T]
    [LocallyPathConnectedSpace T] [Zero T] (f : T → ℂ) (cf : Continuous f) (nf : ∀ z, f z ≠ 0) :
    ∃ F : ContinuousMap T ℂ, ∀ t, Complex.exp (F t) = f t := by
  let g : ContinuousMap T {z : ℂ // z ≠ 0} :=
    ⟨fun t => ⟨f t,nf t⟩,cf.subtype_mk nf⟩
  obtain ⟨F,⟨_,eq⟩,_⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0
    (Complex.log (g 0).val) (Subtype.ext (Complex.exp_log (g 0).property))
  exact ⟨F,fun t => congrArg Subtype.val (congrFun eq t)⟩

/-- The winding numbers of two functions on a circle are linearly dependent.
The corresponding product of powers has a logarithm extending to the sphere. -/
private theorem product_lift (hC : Nonempty (↥C ≃ₜ Circle)) (f g : Y → ℂ)
    (cf : ContinuousOn f C) (cg : ContinuousOn g C)
    (nf : ∀ z ∈ C, f z ≠ 0) (ng : ∀ z ∈ C, g z ≠ 0) :
    ∃ (k l : ℤ) (v : ContinuousMap Y ℂ), (k ≠ 0 ∨ l ≠ 0) ∧
      ∀ z ∈ C, Complex.exp (v z) = f z ^ k * g z ^ l := by
  let a := hC.some
  let e : ContinuousMap ℝ C := ⟨a.symm ∘ Circle.exp, a.symm.continuous.comp Circle.exp.continuous⟩
  have sur : Function.Surjective e := a.symm.surjective.comp Circle.exp_surjective
  have op : IsOpenMap e := a.symm.isOpenMap.comp Circle.isCoveringMap_exp.isOpenMap
  have qt := op.isQuotientMap e.continuous sur
  let τ : ℝ := 2 * Real.pi
  have pe (t : ℝ) : e (t + τ) = e t := congrArg a.symm (Circle.periodic_exp t)
  have lift (u : Y → ℂ) (cu : ContinuousOn u C) (nu : ∀ z ∈ C, u z ≠ 0) :
      ∃ (F : ContinuousMap ℝ ℂ) (n : ℤ), (∀ t, Complex.exp (F t) = u (e t)) ∧
        ∀ t, F (t + τ) = F t + n * period := by
    obtain ⟨F,he⟩ := plane_lift (fun t => u (e t))
      (cu.comp_continuous (continuous_subtypeVal.comp e.continuous) (fun t => (e t).property))
      (fun t => nu _ (e t).property)
    have eq (t : ℝ) : Complex.exp (F (t + τ)) = Complex.exp (F t) := by rw [he,he,pe]
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (eq 0)
    have h : (fun z => F (z + τ)) = fun z => F z + n * period := by
      refine Complex.isCoveringMap_exp.eq_of_comp_eq
        (F.continuous.comp (continuous_id.add continuous_const)) (F.continuous.add continuous_const)
        ?_ (0 : ℝ) hn
      funext z
      exact Subtype.ext ((eq z).trans (exp_shift _ _).symm)
    exact ⟨F,n,he,congrFun h⟩
  obtain ⟨F,m,hF,sF⟩ := lift f cf nf
  obtain ⟨G,n,hG,sG⟩ := lift g cg ng
  obtain ⟨k,l,nz,rel⟩ : ∃ k l : ℤ, (k ≠ 0 ∨ l ≠ 0) ∧ m*k+n*l=0 := by
    by_cases z : m = 0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [z]⟩
    · exact ⟨n,-m,Or.inr (neg_ne_zero.mpr z),by ring⟩
  let L : ContinuousMap ℝ ℂ :=
    ⟨fun t => k*F t + l*G t, by fun_prop⟩
  have hp : Function.Periodic (⇑L) τ := by
    intro t
    change k*F (t + τ) + l*G (t + τ) = k*F t + l*G t
    rw [sF,sG]
    have h : (m:ℂ)*k+n*l=0 := by exact_mod_cast rel
    linear_combination period * h
  have fact : Function.FactorsThrough (⇑L) (⇑e) := by
    intro x y eq
    obtain ⟨r,h⟩ := Circle.exp_eq_exp.mp (a.symm.injective eq)
    rw [h]
    simpa [τ] using (hp.zsmul r) y
  let W := qt.lift L fact
  obtain ⟨v,hv⟩ := ContinuousMap.exists_extension' (closed_of_circle hC).isClosedEmbedding_subtypeVal W
  refine ⟨k,l,v,nz,fun z hz => ?_⟩
  obtain ⟨t,ht⟩ := sur ⟨z,hz⟩
  have h : v z = L t := calc
    _ = W ⟨z,hz⟩ := congrFun hv ⟨z,hz⟩
    _ = W (e t) := congrArg W ht.symm
    _ = _ := DFunLike.congr_fun (qt.lift_comp L fact) t
  rw [h]
  change Complex.exp (k*F t + l*G t) = _
  rw [Complex.exp_add,Complex.exp_intCast_mul,Complex.exp_intCast_mul,hF,hG,ht]

/-- A continuous branch of the logarithm of a power near a puncture
forces the winding of that power to be zero. -/
private theorem no_log (L : ℂ → ℂ) (k : ℤ)
    (h : ∀ᶠ w in 𝓝 (0:ℂ), w ≠ 0 → ContinuousAt L w ∧ Complex.exp (L w) = w^k) :
    k = 0 := by
  obtain ⟨ε,hε,H⟩ := Metric.eventually_nhds_iff.mp h
  let u : ℝ → ℂ := fun t => (↑(Real.log (ε/2)) : ℂ) + t * period
  have cu : Continuous u := by unfold u; fun_prop
  have good (t : ℝ) : ContinuousAt L (Complex.exp (u t)) ∧
      Complex.exp (L (Complex.exp (u t))) = Complex.exp (u t)^k := by
    apply H _ (Complex.exp_ne_zero _)
    rw [dist_zero_right, Complex.norm_exp]
    have re : (u t).re = Real.log (ε/2) := by simp [u,period]
    rw [re, Real.exp_log (half_pos hε)]
    exact half_lt_self hε
  have eq (t : ℝ) : Complex.exp (L (Complex.exp (u t))) = Complex.exp (k*u t) := by
    rw [(good t).2,Complex.exp_intCast_mul]
  obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp (eq 0)
  have cv : Continuous (fun t => L (Complex.exp (u t))) := continuous_iff_continuousAt.mpr
    (fun t => (good t).1.comp (f := Complex.exp ∘ u) (Complex.continuous_exp.comp cu).continuousAt)
  have e : (fun t => L (Complex.exp (u t))) = fun t => k*u t + j * period := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq cv
      ((continuous_const.mul cu).add continuous_const) ?_ (0:ℝ) hj
    funext t
    exact Subtype.ext ((eq _).trans (exp_shift _ _).symm)
  have he := congrFun e 1
  change L (Complex.exp (u 1)) = k*u 1 + j * period at he
  have hu : u 1 = u 0 + (↑(1:ℤ) : ℂ) * period := by simp [u]
  rw [hu,exp_shift,hj,Int.cast_one,one_mul] at he
  have hper : period ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hz : (k:ℂ) = 0 := by
    apply mul_right_cancel₀ hper
    linear_combination -he
  exact_mod_cast hz

private theorem puncture_lift (x : Y) (f : Y → ℂ)
    (cf : ContinuousOn f {x}ᶜ) (nf : ∀ z, z ≠ x → f z ≠ 0) :
    ∃ F : Y → ℂ, ∀ z, z ≠ x → ContinuousAt F z ∧ Complex.exp (F z) = f z := by
  obtain ⟨a,_,eq⟩ := send_to_infty x
  let b : ℂ → Y := fun w => a.symm ↑w
  have cb : Continuous b := a.symm.continuous.comp OnePoint.continuous_coe
  have nb (w : ℂ) : b w ≠ x :=
    fun h => OnePoint.coe_ne_infty _ ((a.symm_apply_eq.mp h).trans eq)
  obtain ⟨B,hB⟩ := plane_lift (f ∘ b) (cf.comp_continuous cb nb) (fun w => nf _ (nb w))
  refine ⟨fun z => B (south (a z)),fun z nz => ?_⟩
  have s : a z ∈ south.source := by
    rw [south_source]
    exact fun h => nz (a.injective ((show a z = OnePoint.infty from h).trans eq.symm))
  refine ⟨B.continuous.continuousAt.comp ((south.continuousAt s).comp
    a.continuous.continuousAt),?_⟩
  have bz : b (south (a z)) = z := a.symm_apply_eq.mpr (south.left_inv s)
  exact (hB _).trans (congrArg f bz)

/-- Coordinates with a simple zero at a specified point and pole at infinity. -/
private structure Coordinate (p x : Y) where
  f : Y → ℂ
  cont : ∀ z, z ≠ p → ContinuousAt f z
  zero : f x = 0
  nz : ∀ z, z ≠ p → z ≠ x → f z ≠ 0
  r : ℂ → Y
  cr : Continuous r
  orig : r 0 = x
  inv : ∀ w, f (r w) = w

private def coordinate (h : x ≠ p) : Coordinate p x := by
  let a := (send_to_infty p).choose
  have eq : a p = OnePoint.infty := (send_to_infty p).choose_spec.2
  have source (z : Y) (nz : z ≠ p) : a z ∈ south.source := by
    rw [south_source]
    exact fun h => nz (a.injective ((show a z = OnePoint.infty from h).trans eq.symm))
  let b := south (a x)
  refine ⟨fun z => south (a z) - b, ?_,sub_self _,?_,
    fun w => a.symm ↑(w+b),a.symm.continuous.comp (OnePoint.continuous_coe.comp
    (continuous_id.add continuous_const)),?_,?_⟩
  · exact fun z nz => ((south.continuousAt (source z nz)).comp
      a.continuous.continuousAt).sub continuousAt_const
  · intro z nz zx e
    exact zx (a.injective (south.injOn (source z nz) (source x h) (sub_eq_zero.mp e)))
  · rw [zero_add]
    exact a.symm_apply_eq.mpr (south.left_inv (source x h))
  · intro w
    rw [a.apply_symm_apply]
    rw [south_coe]
    exact add_sub_cancel_right w b

private theorem closure_mem (hC : Nonempty (↥C ≃ₜ Circle)) (hx : x ∈ Cᶜ)
    (hy : x ∈ closure (side C p)) : x ∈ side C p := by
  obtain ⟨w,hw,hp⟩ := mem_closure_iff.mp hy _ (open_side_of_circle hC x) (mem_connectedComponentIn hx)
  rw [← same hw hp]
  exact mem_connectedComponentIn hx

/-- Splice the product with the constant function 1 outside the side containing x.
This kills the other zero and the pole, leaving a global logarithm off x. -/
private theorem splice (hC : Nonempty (↥C ≃ₜ Circle)) (hp : p ∈ Cᶜ) (hy : y ∈ Cᶜ)
    (np : p ∉ side C x) (ny : y ∉ side C x)
    (F : Coordinate p x) (G : Coordinate p y) (k l : ℤ) (v : ContinuousMap Y ℂ)
    (prod : ∀ z ∈ C, Complex.exp (v z) = F.f z ^ k * G.f z ^ l) :
    ∃ B : Y → ℂ, ∀ z ∈ side C x, z ≠ x →
      ContinuousAt B z ∧ Complex.exp (B z) = F.f z ^ k * G.f z ^ l / Complex.exp (v z) := by
  classical
  let U := side C x
  have avoid (z : Y) (hz : z ∈ closure U) : z ≠ p ∧ z ≠ y :=
    ⟨fun eq => np (closure_mem hC hp (eq ▸ hz)),fun eq => ny (closure_mem hC hy (eq ▸ hz))⟩
  let φ := fun z => F.f z ^ k * G.f z ^ l / Complex.exp (v z)
  let ψ := U.piecewise φ (fun _ => 1)
  have ct : ContinuousOn ψ {x}ᶜ := by
    refine ContinuousOn.piecewise ?_ ?_ continuousOn_const
    · intro z hz
      have bound := hz.2
      rw [(open_side_of_circle hC x).frontier_eq] at bound
      have zc : z ∈ C := by
        by_contra n
        exact bound.2 (closure_mem hC n bound.1)
      exact (congrArg (fun a => a / Complex.exp (v z)) (prod z zc).symm).trans
        (div_self (Complex.exp_ne_zero _))
    · intro z hz
      obtain ⟨zp,zy⟩ := avoid z hz.2
      exact ((((F.cont z zp).zpow₀ k (Or.inl (F.nz z zp hz.1))).mul
        ((G.cont z zp).zpow₀ l (Or.inl (G.nz z zp zy)))).div
        (Complex.continuous_exp.comp v.continuous).continuousAt
        (Complex.exp_ne_zero _)).continuousWithinAt
  have nz : ∀ z, z ≠ x → ψ z ≠ 0 := by
    intro z zx
    by_cases hz : z ∈ U
    · obtain ⟨zp,zy⟩ := avoid z (subset_closure hz)
      rw [show ψ z = φ z from Set.piecewise_eq_of_mem _ _ _ hz]
      exact div_ne_zero (mul_ne_zero (zpow_ne_zero _ (F.nz z zp zx))
        (zpow_ne_zero _ (G.nz z zp zy))) (Complex.exp_ne_zero _)
    · simp [ψ,hz]
  obtain ⟨B,good⟩ := puncture_lift x ψ ct nz
  refine ⟨B,fun z hz zx => ⟨(good z zx).1,?_⟩⟩
  rw [(good z zx).2]
  exact Set.piecewise_eq_of_mem _ _ _ hz

private theorem exponent_zero (hC : Nonempty (↥C ≃ₜ Circle))
    (hp : p ∈ Cᶜ) (hx : x ∈ Cᶜ) (hy : y ∈ Cᶜ)
    (np : p ∉ side C x) (ny : y ∉ side C x)
    (F : Coordinate p x) (G : Coordinate p y) (k l : ℤ) (v : ContinuousMap Y ℂ)
    (prod : ∀ z ∈ C, Complex.exp (v z) = F.f z ^ k * G.f z ^ l) : k = 0 := by
  obtain ⟨B,good⟩ := splice hC hp hy np ny F G k l v prod
  have sx : x ∈ side C x := mem_connectedComponentIn hx
  have xp : x ≠ p := fun e => np (e ▸ sx)
  have xy : x ≠ y := fun e => ny (e ▸ sx)
  have gx := G.nz x xp xy
  let u := fun w => G.f (F.r w) / G.f x
  have cu (w : ℂ) (nw : F.r w ≠ p) : ContinuousAt u w :=
    ((G.cont _ nw).comp F.cr.continuousAt).div_const _
  have a : u 0 ∈ Complex.slitPlane := by
    simp [u,F.orig,gx]
  let L := fun w => B (F.r w) + v (F.r w) -
    l * (Complex.log (u w) + Complex.log (G.f x))
  apply no_log L
  have hu : ∀ᶠ w in 𝓝 (0:ℂ), u w ∈ Complex.slitPlane :=
    (cu 0 (by rw [F.orig]; exact xp)).eventually (Complex.isOpen_slitPlane.mem_nhds a)
  have hr : ∀ᶠ w in 𝓝 (0:ℂ), F.r w ∈ side C x :=
    F.cr.continuousAt.eventually ((open_side_of_circle hC x).mem_nhds (F.orig.symm ▸ sx))
  filter_upwards [hu,hr] with w hw hs
  intro nz
  have wp : F.r w ≠ p := fun e => np (e ▸ hs)
  have wy : F.r w ≠ y := fun e => ny (e ▸ hs)
  have wx : F.r w ≠ x := fun e => nz ((F.inv w).symm.trans ((congrArg F.f e).trans F.zero))
  have gw := G.nz _ wp wy
  obtain ⟨cb,hb⟩ := good _ hs wx
  constructor
  · exact ((cb.comp F.cr.continuousAt).add (v.continuous.comp F.cr).continuousAt).sub
      (continuousAt_const.mul (((cu w wp).clog hw).add continuousAt_const))
  · unfold L
    rw [Complex.exp_sub,Complex.exp_add,hb,div_mul_cancel₀ _ (Complex.exp_ne_zero _),
      Complex.exp_intCast_mul,Complex.exp_add,Complex.exp_log (show u w ≠ 0 from div_ne_zero gw gx),
      Complex.exp_log gx,show u w * G.f x = G.f (F.r w) from div_mul_cancel₀ _ gx,
      F.inv,mul_div_cancel_right₀ _ (zpow_ne_zero _ gw)]

/-- A test for a marked essential circle. For each prescribed point choose
a zero and a pole from opposite sides, both different from that point.
The resulting coordinate has no continuous logarithm along the circle. -/
theorem no_log_between (hC : EssentialCurve P C) (w : Y) :
    ∃ F : Y → ℂ, ContinuousOn F Pᶜ ∧ (∀ z ∉ P, F z ≠ 0) ∧
      ContinuousAt F w ∧ F w ≠ 0 ∧
      ∀ v : ContinuousMap Y ℂ, (∀ z ∈ C, Complex.exp (v z) = F z) → False := by
  obtain ⟨a,ha,b,hb,sep⟩ := separation_of_sphere (Homeomorph.refl _) P C hC.1 hC.2.1
  have choose (a : Y) (ha : a ∈ Cᶜ) :
      ∃ p ∈ P, p ∈ side C a ∧ w ≠ p ∧ ∃ y ∈ P, y ∈ side C a ∧ y ≠ p := by
    obtain ⟨p,hp,y,hy,ne,cp,cy⟩ := hC.2.2 a ha
    by_cases e : w = p
    · exact ⟨y,hy,cy,e.symm ▸ ne,p,hp,cp,ne⟩
    exact ⟨p,hp,cp,e,y,hy,cy,ne.symm⟩
  obtain ⟨p,hp,pa,wp,y,hy,ya,yp⟩ := choose a ha
  obtain ⟨x,hx,xb,wx,_⟩ := choose b hb
  have dis {z : Y} (hz : z ∈ side C a) : z ∉ side C x := by
    intro e
    apply sep
    change b ∈ side C a
    rw [same hz e]
    unfold side
    rw [← connectedComponentIn_eq xb]
    exact mem_connectedComponentIn hb
  have xp : x ≠ p := fun e => dis pa (e ▸ mem_connectedComponentIn (away hC hx))
  let F := coordinate xp
  let G := coordinate yp
  have np {z : Y} (hz : z ∉ P) : z ≠ p := fun e => hz (e ▸ hp)
  refine ⟨F.f,fun z hz => (F.cont z (np hz)).continuousWithinAt,
    fun z hz => F.nz _ (np hz) (fun e => hz (e ▸ hx)),F.cont w wp,F.nz w wp wx,?_⟩
  intro v prod
  apply (one_ne_zero : (1:ℤ) ≠ 0)
  exact exponent_zero hC.1 (away hC hp) (away hC hx) (away hC hy)
    (dis pa) (dis ya) F G 1 0 v (fun z hz => by simpa using prod z hz)

private theorem reverse_side (hyC : y ∈ Cᶜ) (ny : y ∉ side C x) : x ∉ side C y := by
  intro hy
  have eq : side C y = side C x := connectedComponentIn_eq hy
  apply ny
  rw [← eq]
  exact mem_connectedComponentIn hyC

/-- The complement of a simple circle on the sphere has at most two
components. If it had three, take one point from each. Using the third
as infinity, the two coordinate functions at the first two points would
have linearly independent windings on the circle, which is impossible. -/
theorem two_of_circle (hC : Nonempty (↥C ≃ₜ Circle)) (hp : p ∈ Cᶜ)
    (hx : x ∈ Cᶜ) (hy : y ∈ Cᶜ) (nx : x ∉ side C p) (ny : y ∉ side C p) :
    y ∈ side C x := by
  by_contra nxy
  let F := coordinate (show x ≠ p from fun e => nx (e.symm ▸ mem_connectedComponentIn hp))
  let G := coordinate (show y ≠ p from fun e => ny (e.symm ▸ mem_connectedComponentIn hp))
  have neq {z t : Y} (hz : z ∈ C) (ht : t ∈ Cᶜ) : z ≠ t := fun eq => ht (eq ▸ hz)
  obtain ⟨k,l,v,nz,prod⟩ := product_lift hC F.f G.f
    (fun z hz => (F.cont _ (neq hz hp)).continuousWithinAt)
    (fun z hz => (G.cont _ (neq hz hp)).continuousWithinAt)
    (fun z hz => F.nz _ (neq hz hp) (neq hz hx))
    (fun z hz => G.nz _ (neq hz hp) (neq hz hy))
  rcases nz with nk|nl
  · exact nk (exponent_zero hC hp hx hy (reverse_side hx nx) nxy F G k l v prod)
  · exact nl (exponent_zero hC hp hy hx (reverse_side hy ny) (reverse_side hy nxy) G F l k v
      (fun z hz => (prod z hz).trans (mul_comm _ _)))

theorem two (_fin : P.Finite) (hC : EssentialCurve P C) (hp : p ∈ Cᶜ)
    (hx : x ∈ Cᶜ) (hy : y ∈ Cᶜ) (nx : x ∉ side C p) (ny : y ∉ side C p) :
    y ∈ side C x :=
  two_of_circle hC.1 hp hx hy nx ny

theorem attached (hC : EssentialCurve P C) (hp : p ∈ Cᶜ) :
    (closure (side C p) ∩ C).Nonempty := by
  by_contra e
  have dis : closure (side C p) ⊆ Cᶜ := fun y hy hc => e ⟨y,hy,hc⟩
  have inside : closure (side C p) ⊆ side C p :=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hp)) dis
  have cl : IsClopen (side C p) := ⟨isClosed_of_closure_subset inside,open_side hC p⟩
  obtain ⟨z,hz⟩ := point hC
  exact side_sub p C (by rw [cl.eq_univ ⟨p,mem_connectedComponentIn hp⟩]; trivial) hz

theorem outside (hC : EssentialCurve P C) (_hD : EssentialCurve P D)
    (dis : Disjoint C D) (hp : p ∈ Cᶜ) (avoid : Disjoint (side C p) D) :
    side C p ⊆ side D p ∧ C ⊆ side D p := by
  have miss : closure (side C p) ⊆ Dᶜ := by
    intro z hz hd
    have zid : z ∈ Cᶜ := Set.disjoint_right.mp dis hd
    obtain ⟨w,hw,hp'⟩ := mem_closure_iff.mp hz _ (open_side hC z)
      (mem_connectedComponentIn zid)
    exact Set.disjoint_left.mp avoid ((same hw hp') ▸ mem_connectedComponentIn zid) hd
  have sub := isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hp)) miss
  obtain ⟨z,hz,hzc⟩ := attached hC hp
  have tail := (linked hC).subset_connectedComponentIn hzc
    (show C ⊆ Dᶜ from Set.disjoint_left.mp dis)
  refine ⟨subset_closure.trans sub,?_⟩
  rw [show side D p = side D z from connectedComponentIn_eq (sub hz)]
  exact tail

def cluster (P C : Set Y) (p : Y) := P \ side C p

theorem cluster_size (hC : EssentialCurve P C) (_hp : p ∈ P) : (cluster P C p).Nontrivial := by
  obtain ⟨x,mx,y,my,e⟩ := separation_of_sphere (Homeomorph.refl _) P C hC.1 hC.2.1
  have ex : ∃ z ∈ Cᶜ, z ∉ side C p := by
    by_contra! h
    exact e (by rw [← show side C p = connectedComponentIn Cᶜ x from
      connectedComponentIn_eq (h x mx)]; exact h y my)
  obtain ⟨z,hz,avoid⟩ := ex
  obtain ⟨a,ha,b,hb,ne,ca,cb⟩ := hC.2.2 z hz
  have no (t : Y) (ht : t ∈ side C z) : t ∉ side C p :=
    fun h => avoid ((same ht h) ▸ mem_connectedComponentIn hz)
  exact ⟨a,⟨ha,no _ ca⟩,b,⟨hb,no _ cb⟩,ne⟩

theorem both (hC : EssentialCurve P C) (hD : EssentialCurve P D) (dis : Disjoint C D)
    (_hp : p ∈ P) (inter : (cluster P C p ∩ cluster P D p).Nonempty) :
    Disjoint (side C p) D ∨ Disjoint (side D p) C := by
  obtain ⟨x,⟨hx,xc⟩,_,xd⟩ := inter
  by_cases e : Disjoint (side C p) D
  · exact Or.inl e
  obtain ⟨z,zp,zd⟩ := Set.not_disjoint_iff.mp e
  have sub : D ⊆ side C p := by
    have dd := (linked hD).subset_connectedComponentIn zd
      (show D ⊆ Cᶜ from Set.disjoint_right.mp dis)
    rw [show side C p = side C z from connectedComponentIn_eq zp]
    exact dd
  have no : Disjoint (side C x) D := by
    apply Set.disjoint_left.mpr
    intro a ha ad
    exact xc ((same ha (sub ad)) ▸ mem_connectedComponentIn (away hC hx))
  have cd := (outside hC hD dis (away hC hx) no).2
  exact Or.inr (Set.disjoint_left.mpr fun _ h k =>
    xd ((same (cd k) h) ▸ mem_connectedComponentIn (away hD hx)))

theorem nested (hC : EssentialCurve P C) (hD : EssentialCurve P D) (dis : Disjoint C D)
    (hp : p ∈ P) (out : Disjoint (side C p) D) :
    cluster P D p ⊆ cluster P C p :=
  Set.sdiff_subset_sdiff_right (outside hC hD dis (away hC hp) out).1

theorem separate (fin : P.Finite) (hC : EssentialCurve P C) (hD : EssentialCurve P D)
    (dis : Disjoint C D) (hp : p ∈ P) (out : Disjoint (side C p) D)
    (eq : cluster P C p = cluster P D p) :
    ∃ x : Y, p ≠ x ∧ x ∈ side D x ∧ P ⊆ side C p ∪ side D x ∧
      Disjoint (side C p) (side D x) ∧ Disjoint (side D x) C := by
  obtain ⟨x,⟨hx,nx⟩,_⟩ := cluster_size hD hp
  have xp := away hD hx
  obtain ⟨sub,sub'⟩ := outside hC hD dis (away hC hp) out
  have no : Disjoint (side D p) (side D x) :=
    Set.disjoint_left.mpr fun _ a b => nx ((same b a) ▸ mem_connectedComponentIn xp)
  refine ⟨x,fun e => nx (e.symm ▸ mem_connectedComponentIn xp),mem_connectedComponentIn xp,?_,
    no.mono_left sub,no.symm.mono_right sub'⟩
  intro y hy
  by_cases e : y ∈ side C p
  · exact Or.inl e
  have k : y ∈ cluster P D p := by rw [← eq]; exact ⟨hy,e⟩
  exact Or.inr (two fin hD (away hD hp) xp (away hD hy) nx k.2)

end
end Surface.Pants
open Surface Thurston Thurston.Sphere Set Filter Topology
open scoped Thurston.Sphere OnePoint Manifold unitInterval
namespace Surface.Pants
noncomputable section
variable {P U V K : Set Y}

theorem move (op : IsOpen U) (conn : IsPreconnected U)
    {x y t : Y} (hx : x ∈ U) (hy : y ∈ U) (ht : t ∉ U) :
    ∃ e : Y ≃ₜ Y, (∀ z ∉ U, e z = z) ∧ e x = y := by
  obtain ⟨a,_,atop⟩ := send_to_infty t
  let W := OnePoint.some ⁻¹' (a '' U)
  have hf (z : Y) (hz : z ∈ U) : a z ≠ OnePoint.infty :=
    fun he => ht (a.injective (he.trans atop.symm) ▸ hz)
  obtain ⟨u,hu⟩ := OnePoint.ne_infty_iff_exists.mp (hf x hx)
  obtain ⟨v,hv⟩ := OnePoint.ne_infty_iff_exists.mp (hf y hy)
  have co := a.isOpenMap _ op
  have uw : u ∈ W := ⟨x,hx,hu.symm⟩
  have vw : v ∈ W := ⟨y,hy,hv.symm⟩
  obtain ⟨g,fixed,eq⟩ := Jordan.move_point (co.preimage OnePoint.continuous_coe)
    (Jordan.delete_infty co (conn.image _ a.continuous.continuousOn)) uw vw
  have fix (z : Y) (h : z ∉ a '' U) : g.onePointCongr z = z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg OnePoint.some (fixed z h)
  refine ⟨a.trans (g.onePointCongr.trans a.symm),?_,?_⟩
  · intro z hz
    exact a.symm_apply_eq.mpr (fix _ (mt a.injective.mem_set_image.mp hz))
  · apply a.symm_apply_eq.mpr
    change g.onePointCongr (a x) = a y
    rw [← hu,← hv]
    exact congrArg OnePoint.some eq

theorem minus_finite (op : IsOpen U) (conn : IsPreconnected U) (fin : K.Finite) :
    IsPreconnected (U \ K) := by
  induction K, fin using Set.Finite.induction_on with
  | empty => simpa using conn
  | @insert x K _ hk ih =>
    rw [show U \ insert x K = (U \ K) \ {x} by ext; simp; tauto]
    exact Jordan.delete_chart (op.sdiff hk.isClosed) ih (chartAt ℂ x) (mem_chart_source _ _)

theorem squeeze (op : IsOpen U) (conn : IsPreconnected U) {t : Y} (ht : t ∉ U)
    (openV : IsOpen V) (hit : (U ∩ V).Nonempty) (fin : K.Finite) (sub : K ⊆ U) :
    ∃ e : Y ≃ₜ Y, (∀ z ∉ U, e z = z) ∧ MapsTo e K V := by
  induction K, fin using Set.Finite.induction_on with
  | empty => exact ⟨Homeomorph.refl _,fun _ _ => rfl,fun _ h => h.elim⟩
  | @insert x K h hk ih =>
    obtain ⟨e,fix,inside⟩ := ih ((subset_insert _ _).trans sub)
    have image := hk.image e
    have ex : e x ∈ U \ e '' K := by
      exact ⟨by by_contra a; exact a ((e.injective (fix _ a)).symm ▸ sub (mem_insert _ _)),
        mt e.injective.mem_set_image.mp h⟩
    have inf : (U ∩ V).Infinite := by
      obtain ⟨z,hz⟩ := OnePoint.denseRange_coe.exists_mem_open (op.inter openV) hit
      have inf := infinite_of_mem_nhds z
        (((op.inter openV).preimage OnePoint.continuous_coe).mem_nhds hz)
      exact fun small => inf (small.preimage OnePoint.coe_injective.injOn)
    obtain ⟨y,⟨yu,yv⟩,ne⟩ := inf.exists_notMem_finite image
    obtain ⟨g,fixed,eq⟩ := move (op.sdiff image.isClosed) (minus_finite op conn image)
      ex (show y ∈ U \ e '' K from ⟨yu,ne⟩) (show t ∉ U \ e '' K from fun u => ht u.1)
    refine ⟨e.trans g,?_,?_⟩
    · intro z hz
      rw [Homeomorph.trans_apply,fix _ hz,fixed _ (fun a => hz a.1)]
    · rintro z (rfl|zz)
      · rwa [Homeomorph.trans_apply,eq]
      · rw [Homeomorph.trans_apply,fixed _ (fun a => a.2 (mem_image_of_mem _ zz))]
        exact inside zz

/-- A homotopy whose endpoints avoid the two outer sides can be pulled
away from all the marks by moving those marks inside their own sides. -/
theorem avoid_marks (op : IsOpen U) (conn : IsPreconnected U)
    (op' : IsOpen V) (conn' : IsPreconnected V) (dis : Disjoint U V)
    (fin : P.Finite) (sub : P ⊆ U ∪ V) {p x : Y} (hp : p ∈ U) (hx : x ∈ V)
    (H : ContinuousMap (I × I) Y) (miss : ∀ z, H z ≠ p ∧ H z ≠ x) :
    ∃ e : Y ≃ₜ Y, (∀ z ∉ U ∪ V, e z = z) ∧ ∀ z, e (H z) ∉ P := by
  have openK := (isCompact_range H.continuous).isClosed.isOpen_compl
  obtain ⟨a,fa,ma⟩ := squeeze op conn (Set.disjoint_right.mp dis hx) openK
    ⟨p,hp,fun ⟨z,e⟩ => (miss z).1 e⟩ (fin.inter_of_left U) inter_subset_right
  obtain ⟨b,fb,mb⟩ := squeeze op' conn' (Set.disjoint_left.mp dis hp) openK
    ⟨x,hx,fun ⟨z,e⟩ => (miss z).2 e⟩ (fin.inter_of_left V) inter_subset_right
  let g := a.trans b
  have moved : MapsTo g P (range H)ᶜ := by
    intro z hz
    change b (a z) ∉ _
    rcases sub hz with hu|hv
    · have au : a z ∈ U := by by_contra k; exact k ((a.injective (fa _ k)).symm ▸ hu)
      rw [fb _ (Set.disjoint_left.mp dis au)]
      exact ma ⟨hz,hu⟩
    · rw [fa _ (Set.disjoint_right.mp dis hv)]
      exact mb ⟨hz,hv⟩
  refine ⟨g.symm,?_,?_⟩
  · intro z hz
    apply g.symm_apply_eq.mpr
    exact ((congrArg b (fa _ (fun h => hz (Or.inl h)))).trans
      (fb _ (fun h => hz (Or.inr h)))).symm
  · intro z h
    exact moved h ⟨z,(g.apply_symm_apply _).symm⟩

open Surface.Orientation
theorem winding (f : ℝ → ℂ) (cf : Continuous f) (nf : ∀ t, f t ≠ 0)
    (per : Function.Periodic f 1) :
    ∃ (F : ℝ → ℂ) (m : ℤ), Continuous F ∧ (∀ t, Complex.exp (F t) = f t) ∧
      ∀ k : ℤ, F k = F 0 + m * (k * period) := by
  let g : ContinuousMap ℝ {z : ℂ // z ≠ 0} :=
    ⟨fun t => ⟨f t,nf t⟩,cf.subtype_mk nf⟩
  obtain ⟨F,⟨_,eq⟩,_⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0
    (Complex.log (g 0).val) (Subtype.ext (Complex.exp_log (g 0).property))
  have he (t : ℝ) : Complex.exp (F t) = f t := congrArg Subtype.val (congrFun eq t)
  have e (t : ℝ) : Complex.exp (F (t + 1)) = Complex.exp (F t) := by
    rw [he,he,per t]
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (e 0)
  have h : (fun z => F (z + 1)) = fun z => F z + n * period := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq
      (F.continuous.comp (continuous_id.add continuous_const)) (F.continuous.add continuous_const)
      ?_ (0 : ℝ) hn
    funext z
    apply Subtype.ext
    change Complex.exp (F (z + 1)) = Complex.exp (F z + n * period)
    rw [exp_shift, e]
  have step (z : ℝ) : F (z + 1) = F z + n * period := congrFun h z
  have per' : Function.Periodic (fun t : ℝ => F t - (t:ℂ)*n*period) 1 := by
    intro x
    simp only [step,Complex.ofReal_add,Complex.ofReal_one]
    ring
  refine ⟨F,n,F.continuous,he,fun k => ?_⟩
  have t := (per'.zsmul k) 0
  simp at t
  linear_combination t

def Compare (P : Set Y) (f g : ℝ → Y) : Prop :=
  ∃ (k l : ℤ) (H : ContinuousMap (I × I) Y),
    (k ≠ 0 ∨ l ≠ 0) ∧ (∀ z, H z ∉ P) ∧ (∀ t, H (t,0) = H (t,1)) ∧
    (∀ s : I, H (0,s) = f ((k:ℝ) * (s:ℝ))) ∧ ∀ s : I, H (1,s) = g ((l:ℝ) * (s:ℝ))

theorem twice_punctured (p x : Y) (ne : p ≠ x)
    (f g : ℝ → Y) (cf : Continuous f) (cg : Continuous g)
    (pf : Function.Periodic f 1) (pg : Function.Periodic g 1)
    (nf : ∀ t, f t ≠ p ∧ f t ≠ x) (ng : ∀ t, g t ≠ p ∧ g t ≠ x) :
    Compare {p,x} f g := by
  obtain ⟨a,_,eq⟩ := send_to_infty p
  obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp
    (show a x ≠ OnePoint.infty from fun h => ne (a.injective (eq.trans h.symm)))
  let e : ℂ → Y := fun w => a.symm ↑(w+z)
  have ce : Continuous e := a.symm.continuous.comp (OnePoint.continuous_coe.comp
    (continuous_id.add continuous_const))
  have inside (w : ℂ) (nn : w ≠ 0) : e w ∉ ({p,x} : Set Y) := by
    rintro (h|h)
    · exact OnePoint.coe_ne_infty _ ((a.symm_apply_eq.mp h).trans eq)
    · have hg : w+z = z :=
        OnePoint.coe_injective ((a.symm_apply_eq.mp h).trans hz.symm)
      exact nn (add_right_cancel (hg.trans (zero_add _).symm))
  have lift (u : ℝ → Y) (cu : Continuous u) (pu : Function.Periodic u 1)
      (nu : ∀ t, u t ≠ p ∧ u t ≠ x) :
      ∃ (F : ℝ → ℂ) (m : ℤ), Continuous F ∧ (∀ t, e (Complex.exp (F t)) = u t) ∧
        ∀ k : ℤ, F k = F 0 + m * (k * period) := by
    let v : ℝ → ℂ := fun t => south (a (u t)) - z
    have source (t : ℝ) : a (u t) ∈ south.source := by
      rw [south_source]
      exact fun h => (nu t).1 (a.injective ((show a (u t) = OnePoint.infty from h).trans eq.symm))
    have ve (t : ℝ) : e (v t) = u t := by
      apply a.symm_apply_eq.mpr
      simp only [v,sub_add_cancel]
      exact south.left_inv (source t)
    have cv : Continuous v :=
      (south.continuousOn.comp_continuous (a.continuous.comp cu) source).sub continuous_const
    have nn (t : ℝ) : v t ≠ 0 := by
      intro h
      have h' := ve t
      rw [h] at h'
      exact (nu t).2 (h'.symm.trans (a.symm_apply_eq.mpr (by simpa using hz)))
    obtain ⟨F,m,c,h,step⟩ := winding v cv nn (by intro t; simp only [v,pu t])
    exact ⟨F,m,c,fun t => (congrArg e (h t)).trans (ve t),step⟩
  obtain ⟨F,m,cF,hF,sF⟩ := lift f cf pf nf
  obtain ⟨G,n,cG,hG,sG⟩ := lift g cg pg ng
  have solve : ∃ k l : ℤ, (k ≠ 0 ∨ l ≠ 0) ∧ m*k = n*l := by
    by_cases h : m = 0
    · exact ⟨1,0,Or.inl one_ne_zero,by rw [h,zero_mul,mul_zero]⟩
    exact ⟨n,m,Or.inr h,mul_comm _ _⟩
  obtain ⟨k,l,nonzero,tie⟩ := solve
  have step : (m:ℂ) * (k * period) = n * (l * period) := by
    rw [← mul_assoc (m:ℂ) (k:ℂ) period, ← mul_assoc (n:ℂ) (l:ℂ) period, ← Int.cast_mul, ← Int.cast_mul, tie]
  let W : I × I → ℂ := fun b => (1 - ((b.1:ℝ):ℂ)) * F (k*(b.2:ℝ)) +
    ((b.1:ℝ):ℂ) * G (l*(b.2:ℝ))
  have cw : Continuous W := by unfold W; fun_prop
  refine ⟨k,l,⟨fun b => e (Complex.exp (W b)),ce.comp (Complex.continuous_exp.comp cw)⟩,
    nonzero,fun b => inside _ (Complex.exp_ne_zero _),?_,?_,?_⟩
  · intro t
    change e (Complex.exp (W (t,0))) = e (Complex.exp (W (t,1)))
    have j : W (t,1) = W (t,0) + ((n*l:ℤ):ℂ)*period := by
      simp only [W,show ((1:I):ℝ)=1 by rfl,show ((0:I):ℝ)=0 by rfl,mul_zero,mul_one,sF,sG,step,
        Int.cast_mul]
      ring
    rw [j,exp_shift]
  · intro t
    change e (Complex.exp (W (0,t))) = _
    simpa [W] using hF ((k:ℝ)*(t:ℝ))
  · intro t
    change e (Complex.exp (W (1,t))) = _
    simpa [W] using hG ((l:ℝ)*(t:ℝ))

theorem compare (op : IsOpen U) (conn : IsPreconnected U)
    (op' : IsOpen V) (conn' : IsPreconnected V) (dis : Disjoint U V)
    (fin : P.Finite) (sub : P ⊆ U ∪ V) {p x : Y} (hp : p ∈ U) (hx : x ∈ V)
    (f g : ℝ → Y) (cf : Continuous f) (cg : Continuous g)
    (pf : Function.Periodic f 1) (pg : Function.Periodic g 1)
    (nf : ∀ t, f t ∉ U ∪ V) (ng : ∀ t, g t ∉ U ∪ V) :
    Compare P f g := by
  obtain ⟨k,l,H,ne,avoid,loop,first,last⟩ :=
    twice_punctured p x (fun e => Set.disjoint_left.mp dis hp (e.symm ▸ hx)) f g cf cg pf pg
      (fun t => ⟨fun r => nf t (Or.inl (r.symm ▸ hp)),fun r => nf t (Or.inr (r.symm ▸ hx))⟩)
      (fun t => ⟨fun r => ng t (Or.inl (r.symm ▸ hp)),fun r => ng t (Or.inr (r.symm ▸ hx))⟩)
  obtain ⟨e,fix,moved⟩ := avoid_marks op conn op' conn' dis fin sub hp hx H
    (fun z => ⟨fun r => avoid z (Or.inl r),fun r => avoid z (Or.inr r)⟩)
  refine ⟨k,l,⟨e ∘ H,e.continuous.comp H.continuous⟩,ne,moved,fun t => congrArg e (loop t),?_,?_⟩
  · exact fun t => (congrArg e (first t)).trans (fix _ (nf _))
  · exact fun t => (congrArg e (last t)).trans (fix _ (ng _))

end
end Surface.Pants
