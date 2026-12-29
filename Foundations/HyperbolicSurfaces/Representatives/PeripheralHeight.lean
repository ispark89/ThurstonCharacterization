/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.FiniteType
public import Foundations.HyperbolicSurfaces.Representatives.GeodesicCurves
public import Foundations.SurfaceTopology.Covering.Peripheral

@[expose] public section
open Surface Surface.Curves
/-! # Holomorphic representatives of peripheral loops of arbitrary height -/
open Surface Thurston Set Function Filter Topology
open scoped Manifold ContDiff unitInterval
noncomputable section
namespace HyperbolicSurface.Representatives
open Collar Surface.Orientation

/-- A disk from which the center is removed exactly when it is a mark. -/
private def localDisk (r : ℝ) (q : Prop) := {z : ℂ | ‖z‖ < r ∧ (q → z ≠ 0)}

/-- For a puncture choose any representative of the same winding number
sufficiently far to the left in the logarithmic coordinate. -/
private theorem disk_heights {r m : ℝ} (hr : 0 < r) (hm : 0 < m) (q : Prop)
    (f : ℝ → ℂ) (cf : Continuous f) (pf : Periodic f 1) (vf : ∀ t, f t ∈ localDisk r q) :
    ∃ u : ℂ → ℂ, Differentiable ℂ u ∧ MapsTo u (Strip m) (localDisk r q) ∧ Periodic u 1 ∧
      ∃ H : ContinuousMap (I × I) ℂ, (∀ z, H z ∈ localDisk r q) ∧
        (∀ t, H (t,0) = H (t,1)) ∧ (∀ s, H (0,s) = u (s:ℝ)) ∧ ∀ s, H (1,s) = f (s:ℝ) := by
  by_cases hq : q
  · obtain ⟨F,n,cF,expF,step⟩ := Pants.winding f cf (fun t => (vf t).2 hq) pf
    have F1 : F 1 = F 0 + n * period := by simpa using step 1
    let a : ℂ := n * period
    let c := Real.log r - |a.im| * (m/2) - 1
    let G (z : ℂ) := (c:ℂ) + a*z
    have ha : a.re = 0 := by simp [a,period]
    have lo (z : ℂ) (hz : z ∈ Strip m) : (G z).re < Real.log r := by
      have le := neg_le_abs (a.im * z.im)
      rw [abs_mul] at le
      simp only [G,Complex.add_re,Complex.ofReal_re,Complex.mul_re,ha,zero_mul,c]
      linarith [mul_le_mul_of_nonneg_left (show |z.im| ≤ m/2 from le_of_lt hz) (abs_nonneg a.im)]
    have old (t : ℝ) : (F t).re < Real.log r := by
      rw [← Real.exp_lt_exp,Real.exp_log hr,← Complex.norm_exp,expF]
      exact (vf t).1
    have good (z : ℂ) (hz : z.re < Real.log r) : Complex.exp z ∈ localDisk r q := by
      refine ⟨?_,fun _ => Complex.exp_ne_zero z⟩
      rw [Complex.norm_exp]
      exact (Real.exp_lt_exp.mpr hz).trans_eq (Real.exp_log hr)
    let W (b : I × I) := (1-((b.1:ℝ):ℂ))*G (b.2:ℝ) + ((b.1:ℝ):ℂ)*F (b.2:ℝ)
    have cw : Continuous W := by unfold W G; fun_prop
    refine ⟨Complex.exp ∘ G,by unfold G; fun_prop,fun z hz => good _ (lo z hz),?_,
      ⟨Complex.exp ∘ W,Complex.continuous_exp.comp cw⟩,?_,?_,?_,?_⟩
    · intro z
      change Complex.exp (G (z+1)) = Complex.exp (G z)
      rw [show G (z+1) = G z + n * period by unfold G a; ring,exp_shift]
    · intro b
      apply good (W b)
      simp only [W,Complex.mul_re,Complex.sub_re,Complex.one_re,Complex.one_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,zero_mul,sub_zero,Complex.add_re]
      have left := lo _ (Strip.real hm (b.2:ℝ))
      rcases b.1.2.1.eq_or_lt with e|lt
      · simpa [← e] using left
      linarith [mul_lt_mul_of_pos_left (old (b.2:ℝ)) lt,
        mul_le_mul_of_nonneg_left left.le (sub_nonneg.mpr b.1.2.2)]
    · intro t
      change Complex.exp (W (t,0)) = Complex.exp (W (t,1))
      rw [show W (t,1) = W (t,0) + n * period by simp [W,G,F1,a]; ring,exp_shift]
    · intro s
      change Complex.exp (W (0,s)) = Complex.exp (G _)
      simp [W]
    · intro s
      change Complex.exp (W (1,s)) = _
      simp [W,expF]
  · let H (b : I × I) := (b.1:ℝ) • f (b.2:ℝ)
    refine ⟨fun _ => 0,differentiable_const _,fun _ _ => ⟨by simpa using hr,
      fun h => (hq h).elim⟩,fun _ => rfl,⟨H,by unfold H; fun_prop⟩,?_,?_,?_,?_⟩
    · intro b
      refine ⟨?_,fun h => (hq h).elim⟩
      change ‖H b‖ < _
      unfold H
      rw [norm_smul,Real.norm_of_nonneg b.1.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.1.2.2).trans_lt (vf _).1
    · intro t
      change H (t,0) = H (t,1)
      exact congrArg (fun x => (t:ℝ) • x) pf.eq.symm
    · intro s
      change H (0,s) = _
      simp [H]
    · intro s
      change H (1,s) = _
      simp [H]

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.hausdorff
  MarkedRiemannSurface.charted MarkedRiemannSurface.analytic

/-- In the coordinate chart centered at the point of contraction,
all other marks lie outside a sufficiently small disk. -/
private theorem centered_chart (fin : P.Finite) (M : MarkedRiemannSurface S P) (p : S) :
    ∃ (r : ℝ) (b : ℂ → M.X) (d : S → ℂ) (V : Set S), 0 < r ∧ V ∈ 𝓝 p ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) b (localDisk r (p ∈ P)) ∧
      (∀ z ∈ localDisk r (p ∈ P), M.f.symm (b z) ∉ P) ∧ ContinuousOn d V ∧
      (∀ x ∈ V, M.f.symm (b (d x)) = x) ∧
      (∀ x ∈ V, x ∉ P → d x ∈ localDisk r (p ∈ P)) := by
  let a := chartAt ℂ (M.f p)
  let w := a (M.f p)
  let l (z : ℂ) := z + w
  let b := a.symm ∘ l
  let k := M.f.symm ∘ b
  let d (x : S) := a (M.f x) - w
  have src : M.f p ∈ a.source := mem_chart_source _ _
  have tgt : l 0 ∈ a.target := by simpa [l,w] using a.map_source src
  have k0 : k 0 = p := by simp [k,b,l,w,a.left_inv src]
  have cl : Continuous l := by unfold l; fun_prop
  have ck : ContinuousAt k 0 :=
    M.f.symm.continuous.continuousAt.comp ((a.symm.continuousAt tgt).comp cl.continuousAt)
  have near : l ⁻¹' a.target ∩ k ⁻¹' (P \ {p})ᶜ ∈ 𝓝 0 := by
    refine inter_mem (cl.continuousAt.preimage_mem_nhds (a.open_target.mem_nhds tgt))
      (ck.preimage_mem_nhds (fin.sdiff.isClosed.isOpen_compl.mem_nhds ?_))
    simp [k0]
  obtain ⟨r,hr,small⟩ := Metric.mem_nhds_iff.mp near
  have good (z : ℂ) (hz : ‖z‖ < r) : l z ∈ a.target ∧ k z ∉ P \ {p} :=
    small (a := z) (by simpa using hz)
  let V := {x | M.f x ∈ a.source ∧ ‖d x‖ < r}
  have cd : ContinuousAt d p :=
    ((a.continuousAt src).comp M.f.continuous.continuousAt).sub continuousAt_const
  have back (x : S) (hx : x ∈ V) : k (d x) = x := by
    simp [k,b,l,d,a.left_inv hx.1]
  refine ⟨r,b,d,V,hr,?_,?_,?_,?_,back,?_⟩
  · refine inter_mem (M.f.continuous.continuousAt.preimage_mem_nhds
      (a.open_source.mem_nhds src)) (cd.norm.preimage_mem_nhds (Iio_mem_nhds ?_))
    simpa [d,w] using hr
  · have dl : Differentiable ℂ l := by unfold l; fun_prop
    exact (mdifferentiable_chart («I» := 𝓘(ℂ)) (M.f p)).2.comp
      dl.mdifferentiable.mdifferentiableOn (fun z hz => (good z hz.1).1)
  · intro z hz h
    have eq : k z = p := by
      by_contra ne
      exact (good z hz.1).2 ⟨h,ne⟩
    have el : l z = w := (a.right_inv (good z hz.1).1).symm.trans
      (congrArg a (M.f.symm_apply_eq.mp eq))
    exact hz.2 (eq ▸ h : p ∈ P) (by simpa [l] using el)
  · exact (a.continuousOn.comp M.f.continuous.continuousOn
      (fun x (hx : x ∈ V) => hx.1)).sub continuousOn_const
  · intro x hx hn
    refine ⟨hx.2,fun hp e => hn ?_⟩
    rw [← back x hx,e,k0]
    exact hp

/-- Every closed loop in a sufficiently small punctured chart has
representatives on holomorphic strips of arbitrary height. -/
theorem local_heights (fin : P.Finite) (M : MarkedRiemannSurface S P) (p : S) :
    ∃ V ∈ 𝓝 p, ∀ g : ℝ → S, Continuous g → Periodic g 1 → (∀ t, g t ∉ P) →
    (∀ t, g t ∈ V) → ∀ m : ℝ, 0 < m →
    ∃ u : ℂ → M.X, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (Strip m) ∧
      (∀ z ∈ Strip m, M.f.symm (u z) ∉ P) ∧ (∀ z ∈ Strip m, u (z + 1) = u z) ∧
      Free P (fun t : ℝ => M.f.symm (u t)) g := by
  obtain ⟨r,b,d,V,hr,hV,db,avoid,cd,back,good⟩ := centered_chart fin M p
  refine ⟨V,hV,?_⟩
  intro g cont periodic ng vg m pos
  have cg : Continuous (d ∘ g) := cd.comp_continuous (cont) vg
  have pg : Periodic (d ∘ g) 1 := fun t => congrArg d (periodic t)
  obtain ⟨u,du,hit,per,H,inside,loop,first,last⟩ := disk_heights hr pos (p ∈ P)
    (d ∘ g) cg pg (fun t => good _ (vg t) (ng t))
  refine ⟨b ∘ u,db.comp du.mdifferentiable.mdifferentiableOn hit,
    fun z hz => avoid _ (hit hz),fun z _ => congrArg b (per z),free_iff.mpr (Or.inl ?_)⟩
  let k := M.f.symm ∘ b
  have ck : ContinuousOn k (localDisk r (p ∈ P)) :=
    M.f.symm.continuous.comp_continuousOn db.continuousOn
  exact ⟨⟨k ∘ H,ck.comp_continuous H.continuous inside⟩,
    fun z => avoid _ (inside z),fun t => congrArg k (loop t),
    fun s => congrArg k (first s),fun s => (congrArg k (last s)).trans (back _ (vg s))⟩

/-- A nonessential simple loop on a marked surface has a
holomorphic representative on every strip of positive height. -/
theorem peripheral_heights (fin : P.Finite)
    (M : MarkedRiemannSurface S P) (f : ℝ → S) (hf : Simple f) (av : ∀ t, f t ∉ P)
    (bad : ¬ Surface.FiniteType.Essential P (range f)) {m : ℝ} (pos : 0 < m) :
    ∃ u : ℂ → M.X, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (Strip m) ∧
      (∀ z ∈ Strip m, M.f.symm (u z) ∉ P) ∧ (∀ z ∈ Strip m, u (z + 1) = u z) ∧
      Free P (fun t : ℝ => M.f.symm (u t)) f := by
  have small : Surface.FiniteType.Shrinkable P (range f) := by
    by_cases sphere : Nonempty (S ≃ₜ OnePoint ℂ)
    · have notEss := mt (Surface.FiniteType.essential_sphere sphere).mpr bad
      obtain ⟨x,hx,thin⟩ : ∃ x ∈ (range f)ᶜ,
          (P ∩ connectedComponentIn (range f)ᶜ x).Subsingleton := by
        by_contra h
        refine notEss ⟨hf.circle,hf.disjoint av,fun x hx => ?_⟩
        obtain ⟨a,ha,b,hb,ne⟩ := not_subsingleton_iff.mp
          (show ¬ (P ∩ connectedComponentIn (range f)ᶜ x).Subsingleton from
            fun thin => h ⟨x,hx,thin⟩)
        exact ⟨a,ha.1,b,hb.1,ne,ha.2,hb.2⟩
      exact Peripheral.shrink sphere.some fin hf.circle (hf.disjoint av) hx thin
    · by_contra ns
      exact bad ((Surface.FiniteType.essential_other sphere).mpr ⟨hf.circle,hf.disjoint av,ns⟩)
  obtain ⟨p,shrink⟩ := small
  obtain ⟨V,hV,localH⟩ := local_heights fin M p
  obtain ⟨v,iso,small⟩ := shrink V hV
  let g := v ∘ f
  have ng (t : ℝ) : g t ∉ P := by
    intro h
    have eq : v (g t) = v (f t) := eqOn_of_isotopic iso h
    exact av t ((v.injective eq) ▸ h)
  have vg (t : ℝ) : g t ∈ V := small (mem_range_self t)
  obtain ⟨u,hol,avoid,per,free⟩ := localH g (v.continuous.comp hf.cont)
    (fun t => congrArg v (hf.period t)) ng vg m pos
  refine ⟨u,hol,avoid,per,free.trans ?_ (fun t => congrArg v (hf.period t)) hf.period⟩
  apply free_iff.mpr
  left
  obtain ⟨A,hA⟩ := iso
  refine ⟨⟨fun z => A (z.1,f (z.2:ℝ)),A.continuous.comp
    (continuous_fst.prodMk (hf.cont.comp (continuous_subtypeVal.comp continuous_snd)))⟩,
    ?_,fun t => congrArg (fun x => A (t,x)) hf.period.eq.symm,
    fun s => A.apply_zero _,fun s => A.apply_one _⟩
  intro z hz
  have fix : A (z.1,A (z.1,f (z.2:ℝ))) = A (z.1,f (z.2:ℝ)) := A.eq_snd _ hz
  exact av _ ((hA z.1).injective fix ▸ hz)

end HyperbolicSurface.Representatives
