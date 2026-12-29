/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import TeichmullerSpace

@[expose] public section
/-! # Parametrized simple curves and free homotopy on marked surfaces -/
open Surface Thurston Set Function
open scoped Manifold ContDiff unitInterval
noncomputable section
namespace Surface.Curves
variable {S : Type} [TopologicalSpace S] {P : Set S} {f g h : ℝ → S}

structure Simple (f : ℝ → S) : Prop where
  cont : Continuous f
  period : Periodic f 1
  inj : ∀ s t : ℝ, f s = f t → ∃ n : ℤ, s = t + n

def Free (P : Set S) (f g : ℝ → S) : Prop :=
  ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ∃ H : ContinuousMap (I × I) S, (∀ z, H z ∉ P) ∧
      (∀ t, H (t,0) = H (t,1)) ∧ (∀ s, H (0,s) = f (s:ℝ)) ∧
        ∀ s, H (1,s) = g (ε*(s:ℝ))

theorem Simple.param [T2Space S] (hf : Simple f) :
    ∃ e : Circle ≃ₜ ↥(range f),
      ∀ t : ℝ, (e (Circle.exp (2*Real.pi*t)) : S) = f t := by
  let a := 2 * Real.pi
  have ha : a ≠ 0 := Real.two_pi_pos.ne'
  let v (z : Circle) := f ((z:ℂ).arg / a)
  have desc (t : ℝ) : v (Circle.exp t) = f (t / a) := by
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp t))
    unfold v
    rw [hm,show (t + m * (2 * Real.pi)) / a = t/a + m • (1:ℝ) by
      change (t + m * a) / a = _
      rw [zsmul_eq_mul,mul_one,add_div,mul_div_cancel_right₀ _ ha]]
    exact hf.period.zsmul m _
  have cv : Continuous v := by
    apply (Circle.isCoveringMap_exp.isOpenMap.isQuotientMap
      Circle.exp.continuous Circle.exp_surjective).continuous_iff.mpr
    rw [show v ∘ Circle.exp = fun t => f (t/a) from funext desc]
    exact hf.cont.comp (continuous_id.div_const _)
  have inj : Injective v := by
    intro x y h
    obtain ⟨m,hm⟩ := hf.inj _ _ (show f ((x:ℂ).arg / a) = f ((y:ℂ).arg / a) from h)
    have eq : (x:ℂ).arg = (y:ℂ).arg + m*a := by
      field_simp at hm
      linarith
    exact (Circle.exp_arg x).symm.trans ((Circle.exp_eq_exp.mpr ⟨m,eq⟩).trans (Circle.exp_arg y))
  have eq (t : ℝ) : v (Circle.exp (2*Real.pi*t)) = f t :=
    (desc (a*t)).trans (congrArg _ (mul_div_cancel_left₀ _ ha))
  have same : range v = range f := by
    refine Set.Subset.antisymm (fun _ ⟨z,e⟩ => ⟨_,e⟩) ?_
    rintro _ ⟨t,rfl⟩
    exact ⟨_,eq t⟩
  exact ⟨(cv.isClosedEmbedding inj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr same),eq⟩

theorem Simple.circle [T2Space S] (hf : Simple f) : Nonempty (↥(range f) ≃ₜ Circle) :=
  ⟨hf.param.choose.symm⟩

theorem Simple.cover [T2Space S] (hf : Simple f) :
    IsCoveringMap (Set.rangeFactorization f) := by
  obtain ⟨e,eq⟩ := hf.param
  let a := Homeomorph.mulLeft₀ (2*Real.pi) Real.two_pi_pos.ne'
  have same : Set.rangeFactorization f = e ∘ Circle.exp ∘ a :=
    funext fun t => Subtype.ext (eq t).symm
  rw [same]
  exact (Circle.isCoveringMap_exp.comp_homeomorph a).homeomorph_comp e

theorem Simple.disjoint (_hf : Simple f) (av : ∀ t, f t ∉ P) : Disjoint (range f) P :=
  Set.disjoint_left.mpr (by rintro _ ⟨s,rfl⟩; exact av s)

theorem Simple.unique [T2Space S] (hf : Simple f)
    {u v : ℝ → ℝ} (cu : Continuous u) (cv : Continuous v)
    (eq : ∀ t, f (u t) = f (v t)) (a : ℝ) (ha : u a = v a) : u = v :=
  hf.cover.eq_of_comp_eq cu cv (funext fun t => Subtype.ext (eq t)) a ha

theorem Simple.lift [T2Space S] (hf : Simple f) (cg : Continuous g)
    (sub : range g ⊆ range f) (t a : ℝ) (eq : f a = g t) :
    ∃ u : ContinuousMap ℝ ℝ, u t = a ∧ ∀ s, f (u s) = g s := by
  let k : ContinuousMap ℝ (range f) :=
    ⟨fun z => ⟨g z,sub ⟨z,rfl⟩⟩,cg.subtype_mk _⟩
  obtain ⟨u,⟨ht,hu⟩,_⟩ := hf.cover.existsUnique_continuousMap_lifts k t a (Subtype.ext eq)
  exact ⟨u,ht,fun s => congrArg Subtype.val (congrFun hu s)⟩

/-- An angular lift of the reparametrization changes by one period or
its negative. Lift the inverse and use uniqueness of both lifts. -/
theorem Simple.reparam [T2Space S] (hf : Simple f) (hg : Simple g)
    (same : range f = range g) :
    ∃ (u : ContinuousMap ℝ ℝ) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      (∀ t, g (u t) = f t) ∧ u 1 = u 0 + ε := by
  obtain ⟨a,ha⟩ := same.subset (mem_range_self (f := f) 0)
  obtain ⟨u,_,hu⟩ := hg.lift hf.cont same.subset 0 a ha
  obtain ⟨v,hh,hv⟩ := hf.lift hg.cont same.symm.subset (u 0) 0 (hu 0).symm
  have inv : (v ∘ u : ℝ → ℝ) = id :=
    hf.unique (v.continuous.comp u.continuous) continuous_id (fun t => (hv _).trans (hu t)) 0 hh
  obtain ⟨n,hn⟩ := hg.inj _ _ ((hu 1).trans (hf.period.eq.trans (hu 0).symm))
  obtain ⟨m,hm⟩ := hf.inj _ _ ((hv 1).trans (hg.period.eq.trans (hv 0).symm))
  have shift : (fun t : ℝ => v (t+1)) = fun t => v t + m := by
    apply hf.unique (v.continuous.comp (continuous_id.add continuous_const))
      (v.continuous.add continuous_const) _ 0 (by simpa using hm)
    intro t
    change f (v (t+1)) = f (v t + m)
    simpa only [zsmul_eq_mul,mul_one] using
      ((hv (t+1)).trans ((hg.period t).trans (hv t).symm)).trans ((hf.period.zsmul m (v t)).symm)
  have per : Periodic (fun t => v t - m*t) 1 := by
    intro t
    have h : v (t+1) = v t + m := congrFun shift t
    change v (t+1) - m*(t+1) = v t - m*t
    rw [h]
    ring
  have unit : n*m = 1 := by
    have q := per.zsmul n (u 0)
    rw [zsmul_eq_mul,mul_one,← hn,hh,
      show v (u 1) = 1 from congrFun inv 1] at q
    rw [hn,mul_add] at q
    have : (n:ℝ)*m = 1 := by linarith
    exact_mod_cast this
  exact ⟨u,n,by exact_mod_cast Int.eq_one_or_neg_one_of_mul_eq_one unit,hu,hn⟩

def Move (P : Set S) (f g : ℝ → S) : Prop :=
  ∃ H : ContinuousMap (I × I) S, (∀ z, H z ∉ P) ∧
    (∀ t, H (t,0) = H (t,1)) ∧ (∀ s, H (0,s) = f (s:ℝ)) ∧
      ∀ s, H (1,s) = g (s:ℝ)

theorem Move.symm (e : Move P f g) : Move P g f := by
  obtain ⟨H,av,loop,first,last⟩ := e
  refine ⟨⟨fun z => H (σ z.1,z.2),H.continuous.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩,
    fun z => av _,fun t => loop _,?_,?_⟩
  · intro s
    change H (σ 0,s) = _
    rw [unitInterval.symm_zero,last]
  · intro s
    change H (σ 1,s) = _
    rw [unitInterval.symm_one,first]

theorem Move.trans (e : Move P f g) (d : Move P g h) : Move P f h := by
  obtain ⟨H,av,loop,first,last⟩ := e
  obtain ⟨K,av',loop',first',last'⟩ := d
  let a := H.comp (ContinuousMap.prodMk (ContinuousMap.const I 0) (ContinuousMap.id I))
  let b := H.comp (ContinuousMap.prodMk (ContinuousMap.const I 1) (ContinuousMap.id I))
  let c := K.comp (ContinuousMap.prodMk (ContinuousMap.const I 1) (ContinuousMap.id I))
  let ok := fun l : ContinuousMap I S => l 0 = l 1 ∧ ∀ s, l s ∉ P
  have l : ContinuousMap.HomotopicWith a b ok :=
    ⟨⟨⟨H,fun _ => rfl,fun _ => rfl⟩,fun t => ⟨loop t,fun s => av (t,s)⟩⟩⟩
  have r : ContinuousMap.HomotopicWith b c ok :=
    ⟨⟨⟨K,fun s => (first' s).trans (last s).symm,fun _ => rfl⟩,
      fun t => ⟨loop' t,fun s => av' (t,s)⟩⟩⟩
  obtain ⟨L⟩ := l.trans r
  exact ⟨L.toContinuousMap,fun z => (L.prop z.1).2 z.2,fun t => (L.prop t).1,
    fun s => (L.apply_zero s).trans (first s),fun s => (L.apply_one s).trans (last' s)⟩

theorem Move.reverse (e : Move P f g) (hf : Periodic f 1) (hg : Periodic g 1) :
    Move P (fun t => f (-t)) (fun t => g (-t)) := by
  obtain ⟨H,av,loop,first,last⟩ := e
  refine ⟨⟨fun z => H (z.1,σ z.2),H.continuous.comp
    (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))⟩,fun z => av _,?_,?_,?_⟩
  · intro t
    change H (t,σ 0) = H (t,σ 1)
    rw [unitInterval.symm_zero,unitInterval.symm_one,loop]
  · intro s
    change H (0,σ s) = _
    rw [first,unitInterval.coe_symm_eq,hf.sub_eq']
  · intro s
    change H (1,σ s) = _
    rw [last,unitInterval.coe_symm_eq,hg.sub_eq']

theorem free_iff : Free P f g ↔ Move P f g ∨ Move P f (fun t => g (-t)) := by
  constructor
  · rintro ⟨ε,rfl|rfl,H,h₁,h₂,h₃,h₄⟩
    · exact Or.inl ⟨H,h₁,h₂,h₃,by simpa using h₄⟩
    · exact Or.inr ⟨H,h₁,h₂,h₃,by simpa using h₄⟩
  · rintro (⟨H,h₁,h₂,h₃,h₄⟩|⟨H,h₁,h₂,h₃,h₄⟩)
    · exact ⟨1,Or.inl rfl,H,h₁,h₂,h₃,by simpa using h₄⟩
    · exact ⟨-1,Or.inr rfl,H,h₁,h₂,h₃,by simpa using h₄⟩

omit [TopologicalSpace S] in
theorem period_rev (hf : Periodic f 1) : Periodic (fun t => f (-t)) 1 := by
  intro t
  change f (-(t+1)) = f (-t)
  rw [neg_add]
  exact hf.neg _

theorem Free.symm (e : Free P f g) (hf : Periodic f 1) (hg : Periodic g 1) :
    Free P g f := by
  apply free_iff.mpr
  rcases free_iff.mp e with h|h
  · exact Or.inl h.symm
  · exact Or.inr (by simpa using h.symm.reverse (period_rev hg) hf)

theorem Free.trans (e : Free P f g) (d : Free P g h) (hg : Periodic g 1)
    (hh : Periodic h 1) : Free P f h := by
  apply free_iff.mpr
  rcases free_iff.mp e with a|a <;> rcases free_iff.mp d with b|b
  · exact Or.inl (a.trans b)
  · exact Or.inr (a.trans b)
  · exact Or.inr (a.trans (b.reverse hg hh))
  · exact Or.inl (a.trans (by simpa using b.reverse hg (period_rev hh)))

theorem of_iso [T2Space S] (hf : Simple f) (hg : Simple g) (nf : ∀ t, f t ∉ P)
    (iso : CurveIsotopic P (range f) (range g)) : Free P f g := by
  obtain ⟨a,⟨H,hH⟩,eq⟩ := iso
  have move : Move P f (a ∘ f) := by
    refine ⟨⟨fun z => H (z.1,f (z.2:ℝ)),H.continuous.comp
      (continuous_fst.prodMk (hf.cont.comp (continuous_subtypeVal.comp continuous_snd)))⟩,
      ?_,?_,fun s => H.apply_zero _,fun s => H.apply_one _⟩
    · intro z hz
      have fix : H (z.1,H (z.1,f (z.2:ℝ))) = H (z.1,f (z.2:ℝ)) := H.eq_fst _ hz
      exact nf _ ((hH z.1).injective fix ▸ hz)
    · intro t
      exact congrArg (fun x => H (t,x)) hf.period.eq.symm
  have af : Simple (a ∘ f) :=
    ⟨a.continuous.comp hf.cont,fun t => congrArg a (hf.period t),
      fun s t e => hf.inj s t (a.injective e)⟩
  rw [← Set.range_comp] at eq
  have ng (t : ℝ) : g t ∉ P := by
    obtain ⟨s,e⟩ := eq.symm.subset (mem_range_self t)
    rw [← e]
    intro hs
    have fe : H (1,a (f s)) = a (f s) := H.eq_fst _ hs
    rw [H.apply_one] at fe
    exact nf s (a.injective fe ▸ hs)
  obtain ⟨u,ε,sign,hu,he⟩ := af.reparam hg eq
  let V (z : I × I) := (1-(z.1:ℝ)) * u (z.2:ℝ) + z.1 * (ε * (z.2:ℝ))
  have hom : Move P (a ∘ f) (fun t => g (ε*t)) := by
    refine ⟨⟨g ∘ V,hg.cont.comp (by unfold V;fun_prop)⟩,fun z => ng _,?_,?_,?_⟩
    · intro t
      change g (V (t,0)) = g (V (t,1))
      have p : Periodic g ε := by rcases sign with rfl|rfl; exact hg.period;exact hg.period.neg
      rw [show V (t,1) = V (t,0) + ε by simp [V,he]; ring,p]
    · intro s
      change g (V (0,s)) = _
      simp [V,hu]
    · intro s
      change g (V (1,s)) = _
      simp [V]
  exact ⟨ε,sign,move.trans hom⟩

def walk {C : Set S} (e : Circle ≃ₜ C) (t : ℝ) : S :=
  e (Circle.exp (2*Real.pi*t - Real.pi))

theorem walk_simple {C : Set S} (e : Circle ≃ₜ C) : Simple (walk e) := by
  refine ⟨continuous_subtypeVal.comp (e.continuous.comp (Circle.exp.continuous.comp ?_)),
    ?_,?_⟩
  · fun_prop
  · intro t
    apply congrArg (fun z : Circle => (e z : S))
    exact Circle.exp_eq_exp.mpr ⟨1, by simp; ring⟩
  · intro s t h
    obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp
      (e.injective (Subtype.ext (show (e (Circle.exp (2*Real.pi*s - Real.pi)) : S) =
      (e (Circle.exp (2*Real.pi*t - Real.pi)) : S) from h)))
    refine ⟨n,mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    linear_combination hn

theorem walk_range {C : Set S} (e : Circle ≃ₜ C) : range (walk e) = C := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact (e _).property
  · intro x hx
    obtain ⟨t,ht⟩ := Circle.exp_surjective (e.symm ⟨x,hx⟩)
    refine ⟨(t+Real.pi)/(2*Real.pi),?_⟩
    unfold walk
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne',add_sub_cancel_right,ht,e.apply_symm_apply]


end Surface.Curves
end
