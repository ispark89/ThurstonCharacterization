/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinRadial
@[expose] public section
open HyperbolicSurface.Representatives
/-! Close a local ratio by transporting the opposite pair along the return. Keep the repair away from the core and the second curve. -/
open Set Function Filter Topology Surface Thurston Metric
open scoped unitInterval ComplexConjugate
noncomputable section
namespace Surface.Epstein.Transport
open Surface.Curves
open Surface.Orientation
variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
variable [SecondCountableTopology S] [OrientedSurface S]
open ModTwo

omit [T2Space S] [ChartedSpace Plane S] [SecondCountableTopology S] [OrientedSurface S] in
theorem phase_flip {a b : ℝ} (lt : a < b) {z : ℂ} (n : ratio a b z 1 ≠ 0) :
    ((phase (ratio a b z 1) : ℂ).im < 0 ↔ 0 < z.im) ∧
      (0 < (phase (ratio a b z 1) : ℂ).im ↔ z.im < 0) := by
  have dn : z-a-((1:ℝ):ℂ)*(b-a) ≠ 0 := by intro e; simp only [ratio,e,div_zero,ne_eq,not_true_eq_false] at n
  have d := Complex.normSq_pos.mpr dn
  rw [(phase_sign n).1,(phase_sign n).2,ratio_im,div_lt_iff₀ d,lt_div_iff₀ d,zero_mul,one_mul,neg_mul,
    neg_neg_iff_pos,neg_pos,mul_pos_iff_of_pos_left (sub_pos.mpr lt)]
  have k := mul_lt_mul_iff_right₀ (b:=z.im) (c:=0) (sub_pos.mpr lt)
  rw [mul_zero] at k
  exact ⟨Iff.rfl,k⟩

omit [ChartedSpace Plane S] [SecondCountableTopology S] [OrientedSurface S] in
theorem near_arc (D : Cut S) (w : C(S,Circle)) (j : Circle ≃ₜ Circle) (j1 : j 1 = 1)
    (a b : I) (am : a < mid) (mb : mid < b)
    (near : ∀ᶠ x in 𝓝 (D.b (1,mid)), ∀ z t, x = D.b (j z,t) → a < t → t < b →
      (x ∈ fiber w ↔ z = 1)) :
    ∀ᶠ x in 𝓝 (D.b (1,mid)), ∀ z t, x = D.b (z,t) → (x ∈ fiber w ↔ z = 1) := by
  let K : Set (Circle × I) := Prod.snd ⁻¹' (Ioo a b)ᶜ
  have k : IsClosed K := isOpen_Ioo.isClosed_compl.preimage continuous_snd
  have n : D.b (1,mid) ∉ D.b '' K := by
    rintro ⟨x,hx,e⟩
    rw [D.inj e] at hx
    exact hx ⟨am,mb⟩
  filter_upwards [near,(D.b.continuous.isClosedMap _ k).isOpen_compl.mem_nhds n] with x h m
  rintro z t rfl
  have ht : t ∈ Ioo a b := by by_contra f; exact m ⟨(z,t),f,rfl⟩
  obtain ⟨y,rfl⟩ := j.surjective z
  rw [h y t rfl ht.1 ht.2,← j.injective.eq_iff (a:=y) (b:=1),j1]

theorem detector (D : Cut S) {G : Set S} (cl : IsClosed G) (out : Disjoint (range D.b) G)
    (ret : JoinedIn (D.level mid ∪ G)ᶜ (D.edge false 1).val (D.edge true 1).val) :
    ∃ (w : C(S,Circle)) (j : Circle ≃ₜ Circle), j 1 = 1 ∧
      (∀ t ∈ G, w t = 1) ∧
      (∀ z : Circle, w (D.b (j z,mid)) = Circle.exp Real.pi ↔ z = 1) ∧
      (∀ᶠ x in 𝓝 (D.b (1,mid)), ∀ z t, x = D.b (z,t) → (x ∈ fiber w ↔ z = 1)) ∧
      ∀ᶠ z : Circle in 𝓝 1,
        (((w (D.b (j z,mid)) : ℂ).im < 0 ↔ 0 < z.val.im) ∧
        (0 < (w (D.b (j z,mid)) : ℂ).im ↔ z.val.im < 0)) := by
  obtain ⟨c,j,j1,sub,t,chart⟩ := positive_frame D
  have lm : 0 < mid.val := by norm_num [mid]
  have hm : mid.val < 1 := by norm_num [mid]
  let X (u : I) := D.b (1,u)
  have real (u : I) (l : 0 < u.val) (h : u.val < 1) :
      X u ∈ c.source ∧ c (X u) = ((1+u.val:ℝ):ℂ) := by
    simpa only [X,j1,Circle.coe_one,mul_one] using chart 1 u l h
  obtain ⟨cm,em⟩ := real mid lm hm
  obtain ⟨r,rp,s,u⟩ := chart_radius c cm cl.isOpen_compl
    (show X mid ∈ Gᶜ from disjoint_left.mp out (sub cm))
  obtain ⟨a,b,am,mb,k⟩ := samples D c cm t rp
  obtain ⟨al,ah,ta,ka⟩ := k a (by simp)
  obtain ⟨bl,bh,tb,kb⟩ := k b (by simp)
  obtain ⟨ca,ea⟩ := real a al ah
  obtain ⟨cb,eb⟩ := real b bl bh
  have ne : X a ≠ X b := fun eq => (am.trans mb).ne (Prod.mk.inj (D.inj eq)).2
  obtain ⟨F,ρ,p,off,formula,_,one,bound⟩ := local_pair c _ cl.isOpen_compl s u ca cb ka kb ne ta tb
  have joined := return_between D out ret am mb
  have op := ((D.closed_level mid).union cl).isOpen_compl
  let := ChartedSpace.locallyCompactSpace Plane S
  obtain ⟨path,avoid⟩ := joined
  obtain ⟨K,kc,inc,small⟩ := exists_compact_between (isCompact_range path.continuous) op
    (by rintro _ ⟨t,rfl⟩; exact avoid t)
  have jp : JoinedIn (interior K) (X b) (X a) := ⟨path,fun t => inc (mem_range_self t)⟩
  obtain ⟨H,ch,nz,fix⟩ := close_pair p isOpen_interior jp.target_mem jp.source_mem ne
    (transport isOpen_interior jp)
  have fixed (z) (n : z ∉ (D.level mid ∪ G)ᶜ) := fix z (fun h => n (small (interior_subset h)))
  let w : C(S,Circle) := ⟨phase ∘ H,continuous_iff_continuousAt.mpr
    (fun z => (phase_cont (nz z)).comp ch.continuousAt)⟩
  let R := 1+mid.val
  have pos : 0 < R := by unfold R; linarith
  let Z (z : Circle) := D.b (j z,mid)
  have im (z : Circle) : c (Z z) = (R:ℂ)*z.val := (chart z mid lm hm).2
  have form (z : Circle) : H (Z z) =
      ratio ((1+a.val:ℝ):ℂ) ((1+b.val:ℝ):ℂ) (c (Z z)) (ρ (Z z)) := by
    rw [fixed _ (fun n => n (Or.inl ⟨j z,rfl⟩)),formula _ (chart z mid lm hm).1,ea,eb]
  have l : 1+a.val < R := add_lt_add_right (show a.val < mid.val from am) 1
  have h : R < 1+b.val := add_lt_add_right (show mid.val < b.val from mb) 1
  refine ⟨w,j,j1,?_,?_,?_,?_⟩
  · intro z hz
    change phase (H z) = _
    rw [fixed z (fun m => m (Or.inr hz)),off z (fun n => n hz)]
    simp [phase]
  · intro z
    change phase (H (Z z)) = _ ↔ _
    have e := nz (Z z)
    rw [form] at e ⊢
    have norm : ‖c (Z z)‖ = R := by rw [im,norm_mul,Complex.norm_of_nonneg pos.le,Circle.norm_coe,mul_one]
    have center : c (Z z) = (R:ℂ) → ρ (Z z) = 1 := fun eq =>
      one _ (chart z mid lm hm).1 (by rw [eq,em]; exact mem_ball_self rp)
    rw [ratio_cross (by linarith) l h _ norm _ (bound _) center e,im]
    constructor
    · intro m
      apply Subtype.ext
      rw [Circle.coe_one]
      exact mul_left_cancel₀ (show (R:ℂ) ≠ 0 by exact_mod_cast pos.ne') (m.trans (mul_one _).symm)
    · rintro rfl; rw [Circle.coe_one,mul_one]
  · apply near_arc D w j j1 a b am mb
    have avoidK : X mid ∉ K := fun m => small m (Or.inl ⟨1,rfl⟩)
    filter_upwards [kc.isClosed.isOpen_compl.mem_nhds avoidK,c.open_source.mem_nhds cm,
      (c.continuousAt cm).preimage_mem_nhds (ball_mem_nhds _ rp)] with x kx cx bx
    intro z t eq at' tb'
    have et := (chart z t (al.trans at') (lt_trans (show t.val < b.val from tb') bh)).2
    have v : H x = ratio ((1+a.val:ℝ):ℂ) ((1+b.val:ℝ):ℂ) (c x) 1 := by
      rw [fix x (fun m => kx (interior_subset m)),formula x cx,one x cx bx,ea,eb]
    have e := nz x
    change phase (H x) = Circle.exp Real.pi ↔ z = 1
    rw [v] at e ⊢
    have pt : 0 < 1+t.val := by linarith [t.property.1]
    have nt : ‖c x‖ = 1+t.val := by rw [eq,et,norm_mul,Complex.norm_of_nonneg pt.le,Circle.norm_coe,mul_one]
    rw [ratio_cross (by linarith) (add_lt_add_right (show a.val < t.val from at') 1)
      (add_lt_add_right (show t.val < b.val from tb') 1) _ nt _ ⟨zero_le_one,le_rfl⟩ (fun _ => rfl) e,eq,et]
    constructor
    · intro m
      apply Subtype.ext
      rw [Circle.coe_one]
      exact mul_left_cancel₀ (show ((1+t.val:ℝ):ℂ) ≠ 0 by exact_mod_cast pt.ne') (m.trans (mul_one _).symm)
    · rintro rfl; rw [Circle.coe_one,mul_one]
  · have cz : Continuous Z := D.b.continuous.comp (j.continuous.prodMk continuous_const)
    have eq : Z 1 = X mid := by simp [Z,X,j1]
    have near : ∀ᶠ z in 𝓝 (1:Circle), c (Z z) ∈ ball (c (X mid)) r :=
      ((c.continuousAt (show Z 1 ∈ c.source from (chart 1 mid lm hm).1)).comp (cz.continuousAt (x:=1))).eventually
        (isOpen_ball.eventually_mem (by change c (Z 1) ∈ _; rw [eq]; exact mem_ball_self rp))
    filter_upwards [near] with z hz
    have a := form z
    rw [one _ (chart z mid lm hm).1 hz] at a
    have e := nz (Z z)
    rw [a] at e
    have flip := phase_flip (l.trans h) e
    rw [im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,
      mul_pos_iff_of_pos_left pos] at flip
    have b := mul_lt_mul_iff_right₀ (b:=z.val.im) (c:=0) pos
    rw [mul_zero] at b
    rw [b] at flip
    rw [im] at a
    simp only [w,ContinuousMap.coe_mk,comp_apply]
    unfold Z at a
    rw [a]
    exact flip
end Surface.Epstein.Transport
end
#print axioms Surface.Epstein.Transport.detector
