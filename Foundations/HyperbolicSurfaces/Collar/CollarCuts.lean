/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.Packing

@[expose] public section
/-! # Cutting a collar along the levels of finitely many marked points

The height of a point is independent of the chosen period. Cutting at
the distinct marked heights gives disjoint periodic strips in the
punctured surface. Their moduli add up to the original modulus.
-/
open Set Filter Topology Thurston
open scoped Manifold ContDiff
noncomputable section
namespace Surface.Collar

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace ℂ X] [ChartedSpace ℂ Y] {P : Finset X} {C : Cover X}

/-- A periodic embedded strip that represents the original geodesic
after the punctures have been filled. -/
structure CutSection (j : Filling Y P) (g : ClosedGeodesic C) (U : Set X)
    (m : ℝ) (f : ℂ → Y) : Prop where
  pos : 0 < m
  hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (Strip m)
  inside : j.incl '' (f '' Strip m) ⊆ U
  period : ∀ z ∈ Strip m, f (z + 1) = f z
  inj : ∀ z ∈ Strip m, ∀ w ∈ Strip m, f z = f w → ∃ k : ℤ, z = w + k
  same : ∃ H : ContinuousMap (unitInterval × unitInterval) X, (∀ t, H (t, 0) = H (t, 1)) ∧
    (∀ s, H (0, s) = g.path (g.length * (s : ℝ))) ∧ ∀ s, H (1, s) = j.incl (f (s : ℝ))

variable [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y]

theorem holomorphic_lift_on {Z : Type} [TopologicalSpace Z] [ChartedSpace ℂ Z]
    [IsManifold 𝓘(ℂ) ω Z] {j : Y → X} (emb : Topology.IsOpenEmbedding j)
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j) {V : Set Z} (op : IsOpen V)
    {f : Z → X} (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V)
    {g : Z → Y} (eq : ∀ z ∈ V, j (g z) = f z) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g V := by
  intro z hz
  have nz := op.mem_nhds hz
  have c : ContinuousAt g z := emb.isInducing.continuousAt_iff.mpr
    ((hf.mdifferentiableAt nz).continuousAt.congr
      (eventually_of_mem nz (fun w hw => (eq w hw).symm)))
  let a := chartAt ℂ (g z)
  let b := chartAt ℂ (j (g z))
  have az : g z ∈ a.source := mem_chart_source _ _
  have bz : j (g z) ∈ b.source := mem_chart_source _ _
  let F := b ∘ j ∘ a.symm
  have an : AnalyticAt ℂ F (a (g z)) := analyticInCharts
    (p := g z) (q := j (g z)) hol az bz
  have t : Tendsto a.symm (𝓝 (a (g z))) (𝓝 (g z)) := by
    simpa only [a.left_inv az] using (a.continuousAt_symm (a.map_source az)).tendsto
  have df : deriv F (a (g z)) ≠ 0 := by
    apply SphereQuadratic.derivative_of_injective an (inter_mem
      (a.open_target.mem_nhds (a.map_source az))
      (((hol _).continuousAt.tendsto.comp t) (b.open_source.mem_nhds bz)))
    rintro x ⟨hx,vx⟩ y ⟨hy,vy⟩ h
    exact a.symm.injOn hx hy (emb.injective (b.injOn vx vy h))
  let d := an.hasStrictDerivAt
  let L := HasStrictDerivAt.localInverse _ _ _ d df
  have dl : DifferentiableAt ℂ L (b (f z)) := by
    have dl' : DifferentiableAt ℂ L (F (a (g z))) :=
      (d.to_localInverse df).hasDerivAt.differentiableAt
    simpa only [F,Function.comp_apply,a.left_inv az,eq _ hz] using dl'
  have inv : ∀ᶠ w in 𝓝 (a (g z)), L (F w) = w := d.eventually_left_inverse df
  have nice : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (a ∘ g) z := by
    have bb : f z ∈ b.source := by rw [← eq z hz]; exact bz
    have ag := ((mdifferentiable_chart (I := 𝓘(ℂ)) (j (g z))).mdifferentiableAt bb).comp
      z (hf.mdifferentiableAt nz)
    apply ((mdifferentiableAt_iff_differentiableAt.mpr dl).comp z ag).congr_of_eventuallyEq
    filter_upwards [nz,c.eventually (a.open_source.mem_nhds az),
      ((a.continuousAt az).comp c).eventually inv] with w hw ha hi
    simpa only [F,Function.comp_apply,a.left_inv ha,eq _ hw] using hi.symm
  have da := (mdifferentiable_chart (I := 𝓘(ℂ)) (g z)).mdifferentiableAt_symm (a.map_source az)
  refine ((da.comp z nice).congr_of_eventuallyEq ?_).mdifferentiableWithinAt
  filter_upwards [c.eventually (a.open_source.mem_nhds az)] with w hw
  exact (a.left_inv hw).symm

namespace Cuts

/-- Successive open intervals after deleting finitely many interior levels. -/
theorem partition (T : Finset ℝ) {a b : ℝ} (ab : a < b)
    (sub : ∀ x ∈ T, a < x ∧ x < b) :
    ∃ (n : ℕ) (l r : Fin n → ℝ), n ≤ T.card + 1 ∧
      (∑ i, (r i - l i)) = b - a ∧
      (∀ i, a ≤ l i ∧ l i < r i ∧ r i ≤ b ∧ ∀ x ∈ Ioo (l i) (r i), x ∉ T) ∧
      ∀ i k, i ≠ k → Disjoint (Ioo (l i) (r i)) (Ioo (l k) (r k)) := by
  induction T using Finset.strongInductionOn generalizing a with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|ne
    · refine ⟨1, fun _ => a, fun _ => b, by simp, by simp, ?_, ?_⟩
      · exact fun _ => ⟨le_rfl, ab, le_rfl, fun _ _ => Finset.notMem_empty _⟩
      · exact fun i k neq => (neq (Subsingleton.elim i k)).elim
    let c := T.min' ne
    have hc : c ∈ T := T.min'_mem ne
    obtain ⟨ac,cb⟩ := sub c hc
    have smaller (x : ℝ) (hx : x ∈ T.erase c) : c < x ∧ x < b := by
      obtain ⟨hne,mem⟩ := Finset.mem_erase.mp hx
      exact ⟨lt_of_le_of_ne (T.min'_le _ mem) (Ne.symm hne), (sub _ mem).2⟩
    obtain ⟨n,l,r,num,sum,ok,sep⟩ := ih _ (Finset.erase_ssubset hc) cb smaller
    refine ⟨n+1, Fin.cons a l, Fin.cons c r, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hc] at num
      have := Finset.card_pos.mpr ne
      omega
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,sum]
      ring
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        exact ⟨le_rfl,ac,cb.le,fun x hx mem => hx.2.not_ge (T.min'_le _ mem)⟩
      | succ i =>
        simp only [Fin.cons_succ]
        obtain ⟨lo,lr,hi,miss⟩ := ok i
        exact ⟨ac.le.trans lo,lr,hi,fun x hx mem =>
          miss x hx (Finset.mem_erase.mpr ⟨(lo.trans_lt hx.1).ne',mem⟩)⟩
    · intro i k h
      have out (j : Fin n) : Disjoint (Ioo a c) (Ioo (l j) (r j)) :=
        Set.disjoint_left.mpr fun _ ht hu => ht.2.not_ge ((ok j).1.trans hu.1.le)
      cases i using Fin.cases <;> cases k using Fin.cases <;>
        simp only [Fin.cons_zero,Fin.cons_succ]
      · exact (h rfl).elim
      · exact out _
      · exact (out _).symm
      · exact sep _ _ (fun e => h (congrArg Fin.succ e))

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem levels {M : ℝ} {u : ℂ → X} (P : Finset X)
    (inj : ∀ z ∈ Strip M, ∀ w ∈ Strip M, u z = u w → ∃ k : ℤ, z = w + k) :
    ∃ T : Finset ℝ, T.card ≤ P.card ∧ (∀ x ∈ T, -(M/2) < x ∧ x < M/2) ∧
      ∀ z ∈ Strip M, u z ∈ P → z.im ∈ T := by
  classical
  let V := u '' Strip M
  have pre (x : X) : ∃ z : ℂ, x ∈ V → z ∈ Strip M ∧ u z = x := by
    by_cases hx : x ∈ V
    · obtain ⟨z,hz,eq⟩ := hx
      exact ⟨z,fun _ => ⟨hz,eq⟩⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose rep hit using pre
  let T := (P.filter (· ∈ V)).image (fun x => (rep x).im)
  refine ⟨T,Finset.card_image_le.trans (Finset.card_filter_le _ _),?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact abs_lt.mp (hit p (Finset.mem_filter.mp hp).2).1
  · intro z hz h
    have mem : u z ∈ V := mem_image_of_mem _ hz
    obtain ⟨hy,eq⟩ := hit (u z) mem
    obtain ⟨k,hk⟩ := inj _ hy _ hz eq
    refine Finset.mem_image.mpr ⟨u z,Finset.mem_filter.mpr ⟨h,mem⟩,?_⟩
    simpa only [Complex.add_im,Complex.intCast_im,add_zero] using congrArg Complex.im hk

def translate (y : ℝ) (z : ℂ) := z + y * Complex.I

theorem vertical (y : ℝ) (z : ℂ) : (translate y z).im = z.im + y := by
  simp [translate]

theorem height {l r : ℝ} {z : ℂ} (hz : z ∈ Strip (r-l)) :
    (translate ((l+r)/2) z).im ∈ Ioo l r := by
  rw [vertical]
  have := abs_lt.mp (show |z.im| < (r-l)/2 from hz)
  exact ⟨by linarith,by linarith⟩

omit [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem slide {M : ℝ} {u : ℂ → X}
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (Strip M))
    (per : ∀ z ∈ Strip M, u (z+1) = u z)
    {y : ℝ} (hy : |y| < M/2) :
    ∃ H : ContinuousMap (unitInterval × unitInterval) X, (∀ t, H (t, 0) = H (t, 1)) ∧
      (∀ s, H (0, s) = u (s : ℝ)) ∧
      ∀ s, H (1, s) = u (translate y (s : ℝ)) := by
  let f (z : unitInterval × unitInterval) := translate (z.1.val*y) z.2.val
  have cf : Continuous f := by unfold f translate; fun_prop
  have inside (z) : f z ∈ Strip M := by
    change |(translate (z.1.val*y) (z.2.val:ℂ)).im| < M/2
    rw [vertical,Complex.ofReal_im,zero_add,abs_mul,abs_of_nonneg z.1.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg y) z.1.property.2).trans_lt hy
  refine ⟨⟨u ∘ f,hol.continuousOn.comp_continuous cf inside⟩,?_,?_,?_⟩
  · intro t
    have e : f (t,1) = f (t,0)+1 := by simp [f,translate,add_comm]
    change u (f (t,0)) = u (f (t,1))
    rw [e,per _ (inside _)]
  · intro s
    change u (f (0,s)) = _
    simp [f,translate]
  · intro s
    change u (f (1,s)) = _
    simp [f]

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem join {u v w : unitInterval → X}
    (H K : ContinuousMap (unitInterval × unitInterval) X)
    (loopH : ∀ t, H (t,0) = H (t,1))
    (loopK : ∀ t, K (t,0) = K (t,1))
    (start : ∀ s, H (0,s) = u s) (mid : ∀ s, H (1,s) = v s)
    (middle : ∀ s, K (0,s) = v s) (last : ∀ s, K (1,s) = w s) :
    ∃ L : ContinuousMap (unitInterval × unitInterval) X,
      (∀ t, L (t,0) = L (t,1)) ∧ (∀ s, L (0,s) = u s) ∧ ∀ s, L (1,s) = w s := by
  let U : C(unitInterval,X) := ⟨u, by
    rw [← funext start]
    exact H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let V : C(unitInterval,X) := ⟨v, by
    rw [← funext mid]
    exact H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let W : C(unitInterval,X) := ⟨w, by
    rw [← funext last]
    exact K.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let cond (p : C(unitInterval,X)) := p 0 = p 1
  have h : U.HomotopicWith V cond := ⟨⟨⟨H,start,mid⟩,loopH⟩⟩
  have k : V.HomotopicWith W cond := ⟨⟨⟨K,middle,last⟩,loopK⟩⟩
  obtain ⟨L⟩ := h.trans k
  exact ⟨L.toContinuousMap,L.prop,L.apply_zero,L.apply_one⟩

omit [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y] in
theorem pick {m : ℝ} (hm : 0 < m) (j : Filling Y P) {v : ℂ → X}
    (av : ∀ z ∈ Strip m, v z ∉ P) :
    ∃ f : ℂ → Y, ∀ z ∈ Strip m, j.incl (f z) = v z := by
  have lift (z : ℂ) (hz : z ∈ Strip m) : v z ∈ range j.incl := by
    rw [j.image]
    exact av z hz
  obtain ⟨p,_⟩ := lift _ (Strip.real hm 0)
  have pre (z : ℂ) : ∃ y : Y, z ∈ Strip m → j.incl y = v z := by
    by_cases hz : z ∈ Strip m
    · obtain ⟨y,eq⟩ := lift z hz
      exact ⟨y,fun _ => eq⟩
    exact ⟨p,fun h => (hz h).elim⟩
  choose f hf using pre
  exact ⟨f,hf⟩

end Cuts

open Cuts

/-- Remove horizontal levels containing punctures. Moving from the central
core to any substrip core is a free homotopy on the filled surface. -/
theorem cut_sections [T2Space X] (j : Filling Y P) (g : ClosedGeodesic C)
    (U : Set X) (hU : IsModelCollar g U) :
    ∃ (n : ℕ) (m : Fin n → ℝ) (f : Fin n → ℂ → Y),
      n ≤ P.card + 1 ∧ (∑ i, m i) = collarModulus g.length ∧
      (∀ i k, i ≠ k → Disjoint (f i '' Strip (m i)) (f k '' Strip (m k))) ∧
      ∀ i, CutSection j g U (m i) (f i) := by
  let M := collarModulus g.length
  obtain ⟨hM,u,hu,image,period,inj,H,loop,first,last⟩ :=
    External.collar_coordinate inferInstance inferInstance g U hU
  obtain ⟨T,num,sub,hit⟩ := levels P inj
  obtain ⟨n,l,r,le,sum,intervals,sep⟩ := partition T (by unfold M; linarith : -(M/2) < M/2) sub
  let m (i : Fin n) := r i - l i
  let y (i : Fin n) := (l i + r i)/2
  let v (i : Fin n) := u ∘ translate (y i)
  have pos (i) : 0 < m i := sub_pos.mpr (intervals i).2.1
  have maps (i) : MapsTo (translate (y i)) (Strip (m i)) (Strip M) := by
    intro z hz
    exact abs_lt.mpr ⟨(intervals i).1.trans_lt (height hz).1,
      (height hz).2.trans_le (intervals i).2.2.1⟩
  have avoid (i) (z : ℂ) (hz : z ∈ Strip (m i)) : v i z ∉ P :=
    fun h => (intervals i).2.2.2 _ (height hz) (hit _ (maps i hz) h)
  choose f eq using fun i => pick (pos i) j (avoid i)
  have coincide {i k : Fin n} {z w : ℂ} (hz : z ∈ Strip (m i))
      (hw : w ∈ Strip (m k)) (same : f i z = f k w) :
      ∃ a : ℤ, translate (y i) z = translate (y k) w + a :=
    inj _ (maps i hz) _ (maps k hw)
      ((eq i z hz).symm.trans ((congrArg j.incl same).trans (eq k w hw)))
  refine ⟨n,m,f,le.trans (Nat.add_le_add_right num _),sum.trans (by change M/2 - -(M/2) = M; ring),?_,?_⟩
  · intro i k ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    obtain ⟨a,ha⟩ := coincide hz hw he.symm
    have same : (translate (y i) z).im = (translate (y k) w).im := by
      simpa only [Complex.add_im,Complex.intCast_im,add_zero] using congrArg Complex.im ha
    exact Set.disjoint_left.mp (sep i k ne) (height hz) (same.symm ▸ height hw)
  intro i
  refine ⟨pos i,?_,?_,?_,?_,?_⟩
  · have d : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (translate (y i)) := by
      intro z
      exact mdifferentiableAt_iff_differentiableAt.mpr
        (differentiableAt_id.add_const _)
    exact holomorphic_lift_on j.embedding j.holomorphic (Strip.isOpen _)
      (hu.comp d.mdifferentiableOn (maps i)) (eq i)
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    rw [eq _ _ hz,← image]
    exact mem_image_of_mem _ (maps i hz)
  · intro z hz
    apply j.embedding.injective
    have plus : z+1 ∈ Strip (m i) := by simpa using Strip.add_int hz 1
    rw [eq _ _ plus,eq _ _ hz]
    unfold v
    rw [Function.comp_apply,Function.comp_apply,
      show translate (y i) (z+1) = translate (y i) z + 1 by unfold translate; ring,
      period _ (maps i hz)]
  · intro z hz w hw he
    obtain ⟨k,hk⟩ := coincide hz hw he
    unfold translate at hk
    exact ⟨k,add_right_cancel (hk.trans (add_right_comm _ _ _))⟩
  · have hy : |y i| < M/2 := by
      obtain ⟨a,b,c,_⟩ := intervals i
      unfold y
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    obtain ⟨K,loop',first',last'⟩ := slide hu period hy
    refine Cuts.join (v := fun s => u (s : ℝ)) H K loop loop' first last first' ?_
    intro s
    rw [last',eq _ _ (Strip.real (pos i) _)]
    rfl

end Surface.Collar
end
