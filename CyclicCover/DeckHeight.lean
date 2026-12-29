/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import CyclicCover.CyclicTopology
@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon Surface.Covering
open Set Function Topology
noncomputable section
namespace Surface.Curves
variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
variable {p : T → S} (cov : IsCoveringMap p) (d : T ≃ₜ T) (over : ∀ x, p (d x) = p x)
include cov over

theorem orbit_number [PreconnectedSpace T] {u : ℝ → T} (inj : Injective u)
    (step : ∀ t, d (u t) = u (t+1)) :
    ∃ a : T → ℝ, ∀ x, a (d x) = a x + 1 := by
  let r := fun x => (deckOrbitMap d x).out
  have ex (x : T) : ∃ i : ℤ, (d^i) (r x) = x :=
    Quotient.exact (s := deckOrbitRel d) (deckOrbitMap d x).out_eq
  choose n hn using ex
  refine ⟨fun x => n x,fun x => ?_⟩
  have q : deckOrbitMap d x = deckOrbitMap d (d x) :=
    Quotient.sound (s:=deckOrbitRel d) ⟨1,by simp⟩
  have e : r x = r (d x) := congrArg Quotient.out q
  have f : (d^(1+n x-n (d x))) (d x) = d x := by
    rw [zpow_sub,Homeomorph.mul_apply,Homeomorph.inv_apply,
      show (d^(n (d x))).symm (d x) = r (d x) from by simpa using congrArg (d^(n (d x))).symm (hn (d x)).symm,← e,zpow_add,Homeomorph.mul_apply,zpow_one,hn]
  have h := deck_eq_id_of_fixed cov _ (deck_zpow_over d over _) f (u 0)
  rw [deck_zpow_step d step] at h
  have t := inj h
  push_cast at t
  linarith

theorem local_number [LocallyConnectedSpace S] (a : T → ℝ)
    (ha : ∀ x, a (d x) = a x + 1) (s : S) :
    ∃ (V : Set S) (g : T → ℝ), IsOpen V ∧ s ∈ V ∧ ContinuousOn g (p ⁻¹' V) ∧
      ∀ x, p x ∈ V → g (d x) = g x + 1 := by
  classical
  obtain ⟨disc,U,hs,ho,_,H,hH⟩ := cov s
  let E := p ⁻¹' U
  let D : E → E := fun x => ⟨d x,by change p (d x) ∈ U; rw [over]; exact x.property⟩
  have cd : Continuous D := (d.continuous.comp continuous_subtypeVal).subtype_mk _
  let z : U := ⟨s,hs⟩
  let f : E → ℝ := fun x => a (H.symm (z,(H x).2))
  have cf : Continuous f :=
    (continuous_of_discreteTopology (f := fun i => a (H.symm (z,i)))).comp H.continuous.snd
  let V := connectedComponentIn U s
  have sub : V ⊆ U := connectedComponentIn_subset _ _
  let g : T → ℝ := fun x => if h : x ∈ E then f ⟨x,h⟩ else 0
  have eg (x : E) : g x = f x := by simp [g,x.property]
  refine ⟨V,g,ho.connectedComponentIn,mem_connectedComponentIn hs,?_,?_⟩
  · apply ContinuousOn.mono (s := E) _ (preimage_mono sub)
    rw [continuousOn_iff_continuous_domRestrict]
    exact cf.congr (fun x => (eg x).symm)
  intro x hx
  let y : E := ⟨x,sub hx⟩
  change g (D y) = g y + 1
  rw [eg,eg]
  let w := H.symm (z,(H y).2)
  have c : IsPreconnected ((Subtype.val : U → S) ⁻¹' V) := by
    have eq : (Subtype.val : U → S) ⁻¹' V = range (Set.inclusion sub) := by
      ext v; exact ⟨fun h => ⟨⟨v,h⟩,rfl⟩,by rintro ⟨w,rfl⟩; exact w.property⟩
    have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
    rw [eq]; exact isPreconnected_range (continuous_inclusion sub)
  have m : (H y).1 ∈ (Subtype.val : U → S) ⁻¹' V := by
    rw [mem_preimage,hH]; exact hx
  have t := c.constant (f := fun v => (H (D (H.symm (v,(H y).2)))).2)
    (by fun_prop) m (show z ∈ _ from mem_connectedComponentIn hs)
  rw [Prod.mk.eta,H.symm_apply_apply] at t
  have eq : (z,(H (D y)).2) = H (D w) := by
    refine Prod.ext ?_ t
    apply Subtype.ext
    rw [hH]
    change s = p (d w)
    rw [over,← hH]
    simp [w,z]
  unfold f
  rw [eq,H.symm_apply_apply]
  exact ha w

theorem deck_height [PreconnectedSpace T] [LocallyConnectedSpace S]
    [NormalSpace S] [ParacompactSpace S] {u : ℝ → T} (inj : Injective u)
    (step : ∀ t, d (u t) = u (t+1)) :
    ∃ h : T → ℝ, Continuous h ∧ ∀ x, h (d x) = h x + 1 := by
  classical
  obtain ⟨a,ha⟩ := orbit_number cov d over inj step
  choose V g op mem cont add using local_number cov d over a ha
  obtain ⟨ρ,sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V op
    (fun x _ => mem_iUnion.mpr ⟨x,mem x⟩)
  let r : PartitionOfUnity S T univ :=
    ⟨fun i => ⟨ρ i ∘ p,(ρ i).continuous.comp cov.continuous⟩,
      ρ.locallyFinite.preimage_continuous cov.continuous,fun i x => ρ.nonneg i (p x),
      fun x _ => ρ.sum_eq_one (mem_univ (p x)),fun x => ρ.sum_le_one (p x)⟩
  have sub' : r.IsSubordinate (fun i => p ⁻¹' V i) :=
    fun i => (tsupport_comp_subset_preimage (ρ i) cov.continuous).trans (preimage_mono (sub i))
  refine ⟨fun x => ∑ᶠ i, r i x • g i x,
    PartitionOfUnity.IsSubordinate.continuous_finsum_smul
      (fun i => (op i).preimage cov.continuous) sub' cont,fun x => ?_⟩
  have eq : r.finsupport (d x) = r.finsupport x := by
    ext i
    rw [r.mem_finsupport,r.mem_finsupport]
    change ρ i (p (d x)) ≠ 0 ↔ ρ i (p x) ≠ 0
    rw [over]
  dsimp only
  rw [← r.sum_finsupport_smul_eq_finsum g,← r.sum_finsupport_smul_eq_finsum g,eq]
  conv_rhs => rhs; rw [← r.sum_finsupport (mem_univ x)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hx : p x ∈ V i := sub' i (subset_tsupport _ ((r.mem_finsupport x).mp hi))
  change ρ i (p (d x)) * g i (d x) = ρ i (p x) * g i x + ρ i (p x)
  rw [over,add i x hx,mul_add,mul_one]

/-- Normalize the additive coordinate on the entire lifted curve by
extending its periodic error on the base. -/
theorem normalized_deck_height [PreconnectedSpace T] [LocallyConnectedSpace S]
    [T2Space S] [NormalSpace S] [ParacompactSpace S]
    {f : ℝ → S} (hf : Simple f) {u : ℝ → T} (cu : Continuous u)
    (proj : ∀ t, p (u t) = f t) (inj : Injective u) (step : ∀ t, d (u t) = u (t+1)) :
    ∃ h : T → ℝ, Continuous h ∧ (∀ x, h (d x) = h x + 1) ∧ ∀ t, h (u t) = t := by
  classical
  obtain ⟨h,ch,add⟩ := deck_height cov d over inj step
  let b := fun t : ℝ => t - h (u t)
  have per : Periodic b 1 := by
    intro t
    unfold b
    rw [← step,add]; ring
  have same (s t : ℝ) (e : f s = f t) : b s = b t := by
    obtain ⟨n,rfl⟩ := hf.inj s t e
    simpa only [zsmul_eq_mul,mul_one] using per.zsmul n t
  let q : unitInterval → range f := fun t => ⟨f t,mem_range_self _⟩
  have cq : Continuous q := (hf.cont.comp continuous_subtypeVal).subtype_mk _
  have sq : Surjective q := by
    rintro ⟨_,t,rfl⟩
    obtain ⟨s,hs⟩ := covers_I hf.period t
    exact ⟨s,Subtype.ext hs⟩
  let a : range f → ℝ := fun y => b y.property.choose
  have val (t : ℝ) : a ⟨f t,mem_range_self _⟩ = b t :=
    same _ _ (mem_range_self (f:=f) t).choose_spec
  have ca : Continuous a := by
    apply (cq.isClosedMap.isQuotientMap cq sq).continuous_iff.mpr
    have eq : a ∘ q = fun t : unitInterval => b t := funext fun t => val t
    rw [eq]; unfold b; fun_prop
  have cl : IsClosed (range f) := by
    have eq : range f = range (fun t : unitInterval => f t) := by
      ext y
      constructor
      · rintro ⟨t,rfl⟩; exact covers_I hf.period t
      · rintro ⟨t,rfl⟩; exact mem_range_self _
    rw [eq]; exact isCompact_range (hf.cont.comp continuous_subtypeVal) |>.isClosed
  have : Nonempty (range f) := ⟨⟨f 0,mem_range_self _⟩⟩
  obtain ⟨g,hg⟩ := ContinuousMap.exists_extension' cl.isClosedEmbedding_subtypeVal
    (⟨a,ca⟩ : C(range f,ℝ))
  refine ⟨fun x => h x + g (p x),ch.add (g.continuous.comp cov.continuous),?_,?_⟩
  · intro x; dsimp only; rw [add,over]; ring
  · intro t
    have e : g (f t) = b t := (congrFun hg ⟨f t,mem_range_self _⟩).trans (val t)
    dsimp only; rw [proj,e]; unfold b; ring


omit cov over in
theorem height_iter {h : T → ℝ} (add : ∀ x, h (d x) = h x + 1) (i : ℤ) (x : T) :
    h ((d^i) x) = h x + i := by
  induction i using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one,Homeomorph.mul_apply,ih,add]
    push_cast
    ring
  | pred n ih =>
    have a := add (d⁻¹ x)
    rw [Homeomorph.inv_apply,d.apply_symm_apply] at a
    rw [zpow_sub_one,Homeomorph.mul_apply,ih,Homeomorph.inv_apply]
    push_cast
    linarith

omit cov over in
theorem level_tiles {h : T → ℝ} (ch : Continuous h) (add : ∀ x, h (d x) = h x + 1) :
    let B := h ⁻¹' Icc 0 1
    (∀ i : ℤ, (d^i) '' B = h ⁻¹' Icc (i:ℝ) (i+1)) ∧
    (⋃ i : ℤ, (d^i) '' B) = univ ∧
    LocallyFinite (fun i : ℤ => (d^i) '' B) ∧
    B ∩ d '' B = h ⁻¹' {1} := by
  intro B
  have eq (i : ℤ) : (d^i) '' B = h ⁻¹' Icc (i:ℝ) (i+1) := by
    ext y
    obtain ⟨x,rfl⟩ := (d^i).surjective y
    rw [(d^i).injective.mem_set_image,mem_preimage,mem_preimage,height_iter d add]
    simp only [mem_Icc]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  refine ⟨eq,?_,?_,?_⟩
  · apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨⌊h x⌋,by rw [eq]; exact ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩⟩
  · intro x
    refine ⟨h ⁻¹' Ioo (h x-1) (h x+1),
      ch.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)),?_⟩
    apply (finite_Icc (⌊h x⌋-2) (⌊h x⌋+2)).subset
    intro i hi
    obtain ⟨y,a,b⟩ := hi
    dsimp only at a
    rw [eq,mem_preimage,mem_Icc] at a
    change h x-1 < h y ∧ h y < h x+1 at b
    have l := Int.floor_le (h x)
    have r := Int.lt_floor_add_one (h x)
    constructor <;> apply Int.cast_le (R := ℝ) |>.mp <;> push_cast <;> linarith
  · have a := eq 1
    rw [zpow_one,Int.cast_one] at a
    rw [a]
    ext x
    simp only [B,mem_inter_iff,mem_preimage,mem_Icc,mem_singleton_iff]
    constructor
    · exact fun t => le_antisymm t.1.2 t.2.1
    · intro t; rw [t]; norm_num

omit cov over in
theorem transverse_segments (D : ℂ ≃ₜ ℂ) {u : ℝ → ℂ} (hu : IsClosedEmbedding u)
    {h : ℂ → ℝ} (ch : Continuous h) (add : ∀ x, h (D x) = h x + 1)
    (norm : ∀ t, h (u t) = t) :
    ∃ (g : ℂ ≃ₜ ℂ) (a : ℝ → ℂ) (ε : ℝ), 0 < ε ∧
      g '' range u = range (Complex.ofReal : ℝ → ℂ) ∧
      Continuous a ∧ Injective a ∧ a 0 = u 0 ∧ (∀ t, (g (a t)).im = t) ∧
      ∀ i j : ℤ, i ≠ j →
        Disjoint ((D^i) '' (a '' Icc (-ε) ε)) ((D^j) '' (a '' Icc (-ε) ε)) := by
  obtain ⟨g,hg⟩ := proper_line_straightening hu
  obtain ⟨r,hr⟩ : g (u 0) ∈ range (Complex.ofReal : ℝ → ℂ) :=
    hg ▸ mem_image_of_mem g (mem_range_self 0 : u 0 ∈ range u)
  let a := fun t : ℝ => g.symm (r + t * Complex.I)
  have ca : Continuous a := by unfold a; fun_prop
  have zero : a 0 = u 0 := by simp [a,hr]
  have im (t : ℝ) : (g (a t)).im = t := by simp [a]
  have small : (h ∘ a) ⁻¹' Ioo (-(1/2)) (1/2) ∈ 𝓝 (0:ℝ) :=
    (ch.comp ca).continuousAt.preimage_mem_nhds (Ioo_mem_nhds
      (by simp [zero,norm]) (by simp [zero,norm]))
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨g,a,ε/2,by positivity,hg,ca,fun s t e => by rw [← im s,e,im],zero,im,?_⟩
  have bound (x : ℂ) (hx : x ∈ a '' Icc (-(ε/2)) (ε/2)) :
      -(1/2) < h x ∧ h x < 1/2 := by
    obtain ⟨t,ht,rfl⟩ := hx
    apply sub (a := t)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  have b := bound x hx
  have c := bound y hy
  have t := congrArg h e
  rw [height_iter D add,height_iter D add] at t
  have m : i < j+1 := by exact_mod_cast (show (i:ℝ) < j+1 by linarith)
  have n : j < i+1 := by exact_mod_cast (show (j:ℝ) < i+1 by linarith)
  omega

omit cov over in
theorem Simple.planar_deck_data [LocallyConnectedSpace S] [T2Space S]
    [NormalSpace S] [ParacompactSpace S] {π : ℂ → S} (cover : IsCoveringMap π)
    {f : ℝ → S} (hf : Simple f) {u : ℝ → ℂ} (cu : Continuous u)
    (proj : ∀ t, π (u t) = f t) (inj : Injective u) :
    ∃ (D : ℂ ≃ₜ ℂ) (h F : ℂ → ℝ),
      (∀ z, π (D z) = π z) ∧ (∀ t, D (u t) = u (t+1)) ∧
      Continuous h ∧ (∀ z, h (D z) = h z + 1) ∧ (∀ t, h (u t) = t) ∧
      (range u ∩ h ⁻¹' Icc 0 1 = u '' Icc 0 1) ∧
      Continuous F ∧ IsOpenMap F ∧ (∀ z, z ∈ range u ↔ F z = 0) ∧
      IsConnected {z | F z < 0} ∧ IsConnected {z | 0 < F z} ∧
      ∃ (g : ℂ ≃ₜ ℂ) (a : ℝ → ℂ) (ε : ℝ), 0 < ε ∧
        g '' range u = range (Complex.ofReal : ℝ → ℂ) ∧
        Continuous a ∧ Injective a ∧ a 0 = u 0 ∧ (∀ t, (g (a t)).im = t) ∧
        ∀ i j : ℤ, i ≠ j →
          Disjoint ((D^i) '' (a '' Icc (-ε) ε)) ((D^j) '' (a '' Icc (-ε) ε)) := by
  obtain ⟨D,ov,st⟩ := periodic_lift_deck cover hf.period cu proj
  obtain ⟨h,ch,add,norm⟩ := normalized_deck_height cover D ov hf cu proj inj st
  have hu := hf.lift_closed_embedding cover cu proj inj
  obtain ⟨F,cF,oF,zero,neg,pos⟩ := proper_line_signed_coordinate hu
  refine ⟨D,h,F,ov,st,ch,add,norm,?_,cF,oF,zero,neg,pos,
    transverse_segments D hu ch add norm⟩
  ext x
  constructor
  · rintro ⟨⟨t,rfl⟩,ht⟩
    rw [mem_preimage,norm] at ht
    exact ⟨t,ht,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨mem_range_self _,by rw [mem_preimage,norm]; exact ht⟩
end Surface.Curves
end
#print axioms Surface.Curves.deck_height
#print axioms Surface.Curves.normalized_deck_height
#print axioms Surface.Curves.level_tiles
#print axioms Surface.Curves.transverse_segments
#print axioms Surface.Curves.Simple.planar_deck_data
