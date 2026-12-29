/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.SingularDissection
public import Foundations.RiemannSurfaces.Flat.MeshAssembly

@[expose] public section
/-! # Subdividing the sides of a singular flat dissection

At each regular point the change from a face to a natural chart is
affine up to and including the sides. Two open sides of disjoint faces
can only meet tangentially. Cutting every side at a common finite set
of vertices therefore identifies an entire open edge at a time.
-/
open Complex Set Topology Filter Surface Surface.FiniteType
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat.Mesh
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  {P : Set X} {q : QuadraticDifferential P} {π : ℂ → X}

namespace Face

variable (R : Face q π)

def rect := box R.a R.b R.c R.d

theorem rect_open : IsOpen R.rect := box_open _ _ _ _

theorem region_open : IsOpen R.region := by
  let : ChartedSpace Plane ℂ := Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.chartedSpace
  exact Surface.Disk.plane_surface_open R.rect_open (R.ct.mono subset_closure) (R.inj.mono subset_closure)

theorem region_closure : closure R.region = R.f '' closure R.rect := by
  refine Subset.antisymm (closure_minimal (image_mono subset_closure) ?_) R.ct.image_closure
  exact ((box_compact R.ab R.cd).image_of_continuousOn R.ct).isClosed

theorem region_frontier : frontier R.region = R.f '' frontier R.rect := by
  rw [frontier,region_closure,R.region_open.interior_eq,frontier,R.rect_open.interior_eq]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨z,hz,rfl⟩,out⟩
    exact ⟨z,⟨hz,fun h => out (mem_image_of_mem _ h)⟩,rfl⟩
  · rintro _ ⟨z,⟨hz,out⟩,rfl⟩
    refine ⟨mem_image_of_mem _ hz,?_⟩
    rintro ⟨w,hw,e⟩
    exact out ((R.inj (subset_closure hw) hz e) ▸ hw)

/-- Express a face in a single regular natural chart at any regular
point on its closed rectangle. The input `flat` equation of a face is
only assumed on the open rectangle. -/
theorem affine_at [T2Space X] [IsManifold 𝓘(ℂ) ω X] (loc : IsLocalHomeomorph π)
    {U : Set X} {V : Set ℂ} {φ : X → ℂ} {g : ℂ → X}
    (ou : IsOpen U) (ov : IsOpen V) (mv : MapsTo φ U V)
    (li : LeftInvOn g φ U) (ct : ContinuousOn φ U) (ng : NaturalDevelopment q V g)
    {z : ℂ} (hz : z ∈ closure R.rect) (hzU : π (R.f z) ∈ U) :
    ∃ s : ℂ, s^2 = R.sign ∧
      ∀ᶠ w in 𝓝 z, w ∈ closure R.rect →
        φ (π (R.f w)) = φ (π (R.f z)) + s*(w-z) := by
  let h := π ∘ R.f
  let k := φ ∘ h
  have hc : ContinuousOn h (closure R.rect) := loc.continuous.comp_continuousOn R.ct
  obtain ⟨r,rp,near⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (show ∀ᶠ w in 𝓝[closure R.rect] z, h w ∈ U from (hc z hz) (ou.mem_nhds hzU)))
  let W := Metric.ball z r ∩ R.rect
  let K := Metric.ball z r ∩ closure R.rect
  have wk : W ⊆ K := inter_subset_inter_right _ subset_closure
  have wo : IsOpen W := Metric.isOpen_ball.inter R.rect_open
  have pc : IsPreconnected W :=
    ((convex_ball z r).inter (transverseRect_convex _ _ _ _)).isPreconnected
  have ku : MapsTo h K U := fun _ hw => near hw.1 hw.2
  have kc : ContinuousOn k K := ct.comp (hc.mono inter_subset_right) ku
  have der (w : ℂ) (hw : w ∈ W) : DifferentiableAt ℂ k w ∧ (deriv k w)^2 = R.sign := by
    obtain ⟨e,he,de,unit⟩ := R.flat w hw.2
    have vu : k w ∈ V := mv (ku (wk hw))
    have eq : g (k w) = h w := li (ku (wk hw))
    have ge : g (k w) ∈ e.val.source := eq.symm ▸ he
    have un := ng.unit _ vu e ge
    have dn : deriv (e.val ∘ g) (k w) ≠ 0 := by
      intro d
      simp [d] at un
    have eg : (e.val ∘ g) ∘ k =ᶠ[𝓝 w] (e.val ∘ h) := by
      filter_upwards [wo.mem_nhds hw] with v hv
      exact congrArg e.val (li (ku (wk hv)))
    have dk := HasDerivAt.of_comp_left ((kc.mono wk).continuousAt (wo.mem_nhds hw))
      (analyticAt_chart_comp ov ng.hol vu e ge).differentiableAt.hasDerivAt
      de.hasDerivAt dn eg
    refine ⟨dk.differentiableAt,?_⟩
    rw [dk.deriv,div_pow,div_eq_mul_inv,← one_mul (_^2),← un,eq]
    rw [mul_assoc,mul_assoc,mul_left_comm (_^2) (_^2),mul_inv_cancel₀ (pow_ne_zero 2 dn),mul_one]
    exact unit
  have an (w : ℂ) (hw : w ∈ W) : AnalyticAt ℂ k w :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((show ∀ᶠ v in 𝓝 w, v ∈ W from wo.mem_nhds hw).mono (fun v hv => (der v hv).1))
  have cont : ContinuousOn (deriv k) W :=
    fun w hw => (an w hw).deriv.continuousAt.continuousWithinAt
  have zK : z ∈ K := ⟨Metric.mem_ball_self rp,hz⟩
  have sub : K ⊆ closure W := Metric.isOpen_ball.inter_closure
  obtain ⟨w,-,hw⟩ := mem_closure_iff.mp (sub zK) univ isOpen_univ (mem_univ _)
  let T : Set ℂ := {deriv k w,-deriv k w}
  have disc : IsDiscrete T := ((finite_singleton _).insert _).isDiscrete
  have mt : MapsTo (deriv k) W T := by
    intro v hv
    exact sq_eq_sq_iff_eq_or_eq_neg.mp ((der v hv).2.trans (der w hw).2.symm)
  obtain ⟨s,_,ds⟩ := pc.eqOn_const_of_mapsTo disc cont mt ⟨_,Or.inl rfl⟩
  let L := fun v : ℂ => k w + s*(v-w)
  have dl (v) : HasDerivAt L s v := by
    simpa [L] using (((hasDerivAt_id' v).sub_const w).const_mul s).const_add (k w)
  have eq : EqOn k L W := wo.eqOn_of_deriv_eq pc
    (fun v hv => (der v hv).1.differentiableWithinAt)
    (fun v _ => (dl v).differentiableAt.differentiableWithinAt)
    (fun v hv => (ds hv).trans (dl v).deriv.symm) hw (by simp [L])
  have eqK : EqOn k L K := eq.of_subset_closure kc
    (fun v _ => (dl v).continuousAt.continuousWithinAt) wk sub
  refine ⟨s,by rw [← show deriv k w = s from ds hw]; exact (der w hw).2,?_⟩
  filter_upwards [Metric.ball_mem_nhds z rp] with v hv hv'
  change k v = k z + s*(v-z)
  rw [eqK (show v ∈ K from ⟨hv,hv'⟩),eqK zK]
  dsimp [L]
  ring

/-- Counterclockwise parametrization. A positive imaginary increment
in the side coordinate points into the face. -/
structure Side where
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  z : ℝ → ℂ
  dir : ℂ
  nz : dir ≠ 0
  shift : ∀ t r : ℝ, z (t+r) = z t + dir*r
  bd : ∀ t ∈ Icc lo hi, z t ∈ frontier R.rect
  inward : ∀ t ∈ Ioo lo hi, ∀ᶠ w in 𝓝 (0:ℂ), 0 < w.im → z t + dir*w ∈ R.rect

private theorem inward_near {l r t d : ℝ} (ht : t ∈ Ioo l r) (hd : 0 < d) :
    ∀ᶠ w in 𝓝 (0:ℂ), t+w.re ∈ Ioo l r ∧ w.im < d := by
  have ct : Continuous (fun w : ℂ => t+w.re) := continuous_const.add continuous_re
  exact (ct.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa using ht))).and
    (continuous_im.continuousAt.eventually (gt_mem_nhds (by simpa using hd)))

def bottom : R.Side where
  lo := R.a
  hi := R.b
  lt := R.ab
  z := fun t => ⟨t,R.c⟩
  dir := 1
  nz := one_ne_zero
  shift := by intro t r; apply Complex.ext <;> simp
  bd := by
    intro t ht
    rw [frontier,R.rect_open.interior_eq,rect,box_closure R.ab R.cd]
    exact ⟨⟨ht,le_rfl,R.cd.le⟩,fun h => (lt_irrefl _ h.2.2.1)⟩
  inward := by
    intro t ht
    filter_upwards [inward_near ht (sub_pos.mpr R.cd)] with w hw pos
    rw [one_mul]
    exact ⟨hw.1.1,hw.1.2,lt_add_of_pos_right _ pos,by simp; linarith [hw.2]⟩

def right : R.Side where
  lo := R.c
  hi := R.d
  lt := R.cd
  z := fun t => ⟨R.b,t⟩
  dir := I
  nz := I_ne_zero
  shift := by intro t r; apply Complex.ext <;> simp
  bd := by
    intro t ht
    rw [frontier,R.rect_open.interior_eq,rect,box_closure R.ab R.cd]
    exact ⟨⟨⟨R.ab.le,le_rfl⟩,ht⟩,fun h => (lt_irrefl _ h.2.1)⟩
  inward := by
    intro t ht
    filter_upwards [inward_near ht (sub_pos.mpr R.ab)] with w hw pos
    change R.a < _ ∧ _ < R.b ∧ R.c < _ ∧ _ < R.d
    simp
    exact ⟨by linarith [hw.2],pos,hw.1⟩

def top : R.Side where
  lo := -R.b
  hi := -R.a
  lt := neg_lt_neg R.ab
  z := fun t => ⟨-t,R.d⟩
  dir := -1
  nz := neg_ne_zero.mpr one_ne_zero
  shift := by intro t r; apply Complex.ext <;> simp; ring
  bd := by
    intro t ht
    rw [frontier,R.rect_open.interior_eq,rect,box_closure R.ab R.cd]
    exact ⟨⟨⟨le_neg.mp ht.2,neg_le.mp ht.1⟩,R.cd.le,le_rfl⟩,fun h => (lt_irrefl _ h.2.2.2)⟩
  inward := by
    intro t ht
    filter_upwards [inward_near ht (sub_pos.mpr R.cd)] with w hw pos
    change R.a < _ ∧ _ < R.b ∧ R.c < _ ∧ _ < R.d
    simp
    exact ⟨by linarith [hw.1.2],by linarith [hw.1.1],by linarith [hw.2],pos⟩

def left : R.Side where
  lo := -R.d
  hi := -R.c
  lt := neg_lt_neg R.cd
  z := fun t => ⟨R.a,-t⟩
  dir := -I
  nz := neg_ne_zero.mpr I_ne_zero
  shift := by intro t r; apply Complex.ext <;> simp; ring
  bd := by
    intro t ht
    rw [frontier,R.rect_open.interior_eq,rect,box_closure R.ab R.cd]
    exact ⟨⟨⟨le_rfl,R.ab.le⟩,le_neg.mp ht.2,neg_le.mp ht.1⟩,fun h => (lt_irrefl _ h.1)⟩
  inward := by
    intro t ht
    filter_upwards [inward_near ht (sub_pos.mpr R.ab)] with w hw pos
    change R.a < _ ∧ _ < R.b ∧ R.c < _ ∧ _ < R.d
    simp
    exact ⟨pos,by linarith [hw.2],by linarith [hw.1.2],by linarith [hw.1.1]⟩

def sides : Set R.Side := {R.bottom,R.right,R.top,R.left}

theorem sides_finite : R.sides.Finite := (((finite_singleton _).insert _).insert _).insert _

theorem boundary_covered {w : ℂ} (hw : w ∈ frontier R.rect) :
    ∃ E ∈ R.sides, w ∈ E.z '' Icc E.lo E.hi := by
  have h := hw.1
  rw [rect,box_closure R.ab R.cd] at h
  change w.re ∈ Icc R.a R.b ∧ w.im ∈ Icc R.c R.d at h
  rcases box_edge R.ab R.cd hw with e|e|e|e
  · exact ⟨R.left,by simp [sides],-w.im,⟨neg_le_neg h.2.2,neg_le_neg h.2.1⟩,
      Complex.ext e.symm (neg_neg _)⟩
  · exact ⟨R.right,by simp [sides],w.im,h.2,Complex.ext e.symm rfl⟩
  · exact ⟨R.bottom,by simp [sides],w.re,h.1,Complex.ext rfl e.symm⟩
  · exact ⟨R.top,by simp [sides],-w.re,⟨neg_le_neg h.1.2,neg_le_neg h.1.1⟩,
      Complex.ext (neg_neg _) e.symm⟩

end Face

namespace Face.Side

variable {R S : Face q π} (E : R.Side) (F : S.Side)

def path := R.f ∘ E.z

theorem cont : Continuous E.z := by
  have eq : E.z = fun t : ℝ => E.z 0 + E.dir*t := by
    funext t
    simpa using E.shift 0 t
  rw [eq]
  exact continuous_const.add (continuous_const.mul continuous_ofReal)

theorem zinj : Function.Injective E.z := by
  intro t u e
  have h := E.shift t (u-t)
  rw [add_sub_cancel,← e] at h
  have hu : E.dir*((u-t:ℝ):ℂ) = 0 := by linear_combination -h
  exact (sub_eq_zero.mp (ofReal_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left E.nz))).symm

theorem path_cont : ContinuousOn E.path (Icc E.lo E.hi) :=
  R.ct.comp E.cont.continuousOn (fun t ht => (E.bd t ht).1)

theorem path_inj : InjOn E.path (Icc E.lo E.hi) := by
  intro t ht u hu eq
  exact E.zinj (R.inj (E.bd t ht).1 (E.bd u hu).1 eq)

theorem path_frontier {t : ℝ} (ht : t ∈ Icc E.lo E.hi) : E.path t ∈ frontier R.region :=
  R.region_frontier.symm ▸ mem_image_of_mem R.f (E.bd t ht)

theorem path_outside (apart : R.region = S.region ∨ Disjoint R.region S.region)
    {t : ℝ} (ht : t ∈ Icc E.lo E.hi) : E.path t ∉ S.region := by
  intro h
  rcases apart with e|ds
  · exact (E.path_frontier ht).2 (by rwa [R.region_open.interior_eq,e])
  · obtain ⟨_,a,b⟩ := mem_closure_iff.mp (E.path_frontier ht).1 _ S.region_open h
    exact disjoint_left.mp ds b a

end Face.Side

namespace Face.Side

variable {R S : Face q π} (E : R.Side) (F : S.Side)

private theorem real_of_tangent (a : ℂ) (h : ∀ᶠ r : ℝ in 𝓝 0, ¬0 < (a*r).im) :
    a.im = 0 := by
  obtain ⟨δ,hd,sub⟩ := Metric.eventually_nhds_iff.mp h
  have pos := sub (show dist (δ/2) 0 < δ by rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith)
  have neg := sub (show dist (-(δ/2)) 0 < δ by rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos (by positivity)]; linarith)
  simp at pos neg
  nlinarith

/-- If two sides meet at a regular point of both relative interiors,
each follows the other for a full neighborhood. A nonreal transition
would put one of the tails of the first side inside the second face. -/
theorem contact [T2Space X] [IsManifold 𝓘(ℂ) ω X] (loc : IsLocalHomeomorph π)
    (apart : R.region = S.region ∨ Disjoint R.region S.region)
    {t u : ℝ} (ht : t ∈ Ioo E.lo E.hi) (hu : u ∈ Ioo F.lo F.hi)
    (m : E.path t = F.path u) (reg : π (E.path t) ∉ singularSet q) :
    ∃ a : ℝ, ∀ᶠ v in 𝓝 t, E.path v = F.path (u + a*(v-t)) := by
  obtain ⟨U,V,φ,g,ou,ov,yu,-,-,-,mv,-,li,-,ct,ng,-⟩ := regular_local_development reg
  obtain ⟨O,op,yo,inj⟩ := loc.isLocallyInjective (E.path t)
  have et := (E.bd t (Ioo_subset_Icc_self ht)).1
  have fu := (F.bd u (Ioo_subset_Icc_self hu)).1
  have yu' : π (F.path u) ∈ U := by rwa [← m]
  obtain ⟨s,ss,es⟩ := R.affine_at loc ou ov mv li ct ng et yu
  obtain ⟨d,dd,fd⟩ := S.affine_at loc ou ov mv li ct ng fu yu'
  have dn : d ≠ 0 := by
    intro h
    have bs := S.sq
    rw [← dd,h] at bs
    simp at bs
  let a := (s*E.dir)/(d*F.dir)
  let Z := fun r : ℝ => F.z u + F.dir*(a*r)
  have cz : Continuous Z := continuous_const.add
    (continuous_const.mul (continuous_const.mul continuous_ofReal))
  have Z0 : Z 0 = F.z u := by simp [Z]
  let B := O ∩ π ⁻¹' U
  have ob : IsOpen B := op.inter (ou.preimage loc.continuous)
  have nb : B ∈ 𝓝 (E.path t) := ob.mem_nhds ⟨yo,yu⟩
  have b₁ := eventually_nhdsWithin_iff.mp
    (show ∀ᶠ w in 𝓝[closure R.rect] (E.z t), R.f w ∈ B from (R.ct _ et) nb)
  have b₂ := eventually_nhdsWithin_iff.mp
    (show ∀ᶠ w in 𝓝[closure S.rect] (F.z u), S.f w ∈ B from (S.ct _ fu) (show B ∈ 𝓝 (F.path u) from m ▸ nb))
  have ev₁ : Tendsto (fun r : ℝ => E.z (t+r)) (𝓝 0) (𝓝 (E.z t)) := by
    simpa [Function.comp_def] using ((E.cont.comp (continuous_const.add continuous_id' :
      Continuous (fun r : ℝ => t+r))).continuousAt (x := (0:ℝ))).tendsto
  have ev₂ : Tendsto Z (𝓝 0) (𝓝 (F.z u)) := Z0 ▸ cz.continuousAt (x := (0:ℝ))
  have ev₃ : ∀ᶠ r : ℝ in 𝓝 0, t+r ∈ Icc E.lo E.hi :=
    (show Continuous (fun r : ℝ => t+r) from continuous_const.add continuous_id').continuousAt.eventually
      (Icc_mem_nhds (by simpa using ht.1) (by simpa using ht.2))
  have match' : ∀ᶠ r : ℝ in 𝓝 0, Z r ∈ closure S.rect → E.path (t+r) = S.f (Z r) := by
    filter_upwards [ev₁.eventually (es.and b₁),ev₂.eventually (fd.and b₂),ev₃] with r e f rt zr
    have zt := (E.bd _ rt).1
    have eb := e.2 zt
    have fb := f.2 zr
    apply inj eb.1 fb.1
    apply li.injOn eb.2 fb.2
    rw [e.1 zt,f.1 zr,E.shift]
    change φ (π (E.path t)) + _ = φ (π (F.path u)) + _
    rw [m]
    congr 1
    have non := F.nz
    dsimp [Z,a]
    field_simp
    ring
  have ai : a.im = 0 := by
    apply real_of_tangent
    have tr : Tendsto (fun r : ℝ => a*r) (𝓝 0) (𝓝 0) := by
      simpa using! ((continuous_const.mul continuous_ofReal : Continuous (fun r : ℝ => a*r)).continuousAt
        (x := (0:ℝ))).tendsto
    filter_upwards [match',ev₃,tr.eventually (F.inward u hu)] with r e rt inS pos
    have z : Z r ∈ S.rect := inS pos
    exact E.path_outside apart rt ⟨Z r,z,(e (subset_closure z)).symm⟩
  have tr : Tendsto (fun r : ℝ => u + a.re*r) (𝓝 0) (𝓝 u) := by
    simpa using! ((continuous_const.add (continuous_const.mul continuous_id') :
      Continuous (fun r : ℝ => u + a.re*r)).continuousAt (x := (0:ℝ))).tendsto
  have eq : ∀ᶠ r : ℝ in 𝓝 0, E.path (t+r) = F.path (u+a.re*r) := by
    filter_upwards [match',tr.eventually (Icc_mem_nhds hu.1 hu.2)] with r e h
    have aux : F.z (u+a.re*r) = Z r := by
      rw [F.shift,ofReal_mul,show (a.re:ℂ) = a from Complex.ext rfl ai.symm]
    change E.path (t+r) = S.f (F.z (u+a.re*r))
    rw [aux]
    apply e
    rw [← aux]
    exact (F.bd _ h).1
  have ts : Tendsto (fun v : ℝ => v-t) (𝓝 t) (𝓝 0) := by
    simpa using! ((continuous_id'.sub continuous_const :
      Continuous (fun v : ℝ => v-t)).continuousAt (x := t)).tendsto
  refine ⟨a.re,?_⟩
  filter_upwards [ts.eventually eq] with v h
  simpa using h

end Face.Side

namespace Face.Side
variable {R S : Face q π} (E : R.Side) (F : S.Side) {V C D : Set ℂ}

/-- Open edges between successive vertex preimages. Points in the
global vertex set are removed even if strictly inside a face side. -/
def pieces (V : Set ℂ) : Set (Set ℂ) :=
  {L | ∃ l r, E.lo ≤ l ∧ r ≤ E.hi ∧ l < r ∧ E.path l ∈ V ∧ E.path r ∈ V ∧
    (∀ t ∈ Ioo l r, E.path t ∉ V) ∧ L = E.path '' Ioo l r}

theorem cuts_finite (fin : V.Finite) :
    (Icc E.lo E.hi ∩ E.path ⁻¹' V).Finite := by
  apply Set.Finite.of_finite_image (f := E.path) _ (E.path_inj.mono inter_subset_left)
  exact fin.subset (image_subset_iff.mpr inter_subset_right)

theorem pieces_finite (fin : V.Finite) : (E.pieces V).Finite := by
  have c := E.cuts_finite fin
  apply ((c.prod c).image (fun p : ℝ × ℝ => E.path '' Ioo p.1 p.2)).subset
  rintro _ ⟨l,r,ll,rr,lr,vl,vr,_,rfl⟩
  exact ⟨(l,r),⟨⟨⟨ll,lr.le.trans rr⟩,vl⟩,⟨⟨ll.trans lr.le,rr⟩,vr⟩⟩,rfl⟩

theorem pieces_cover (fin : V.Finite) (lv : E.path E.lo ∈ V) (rv : E.path E.hi ∈ V)
    {t : ℝ} (ht : t ∈ Icc E.lo E.hi) (out : E.path t ∉ V) :
    ∃ C ∈ E.pieces V, E.path t ∈ C := by
  classical
  let L := (E.cuts_finite fin).toFinset
  have mem (x : ℝ) : x ∈ L ↔ x ∈ Icc E.lo E.hi ∧ E.path x ∈ V := Set.Finite.mem_toFinset _
  have ti : t ∈ Ioo E.lo E.hi := ⟨lt_of_le_of_ne ht.1 (fun e => out (e ▸ lv)),
    lt_of_le_of_ne ht.2 (fun e => out (e.symm ▸ rv))⟩
  obtain ⟨l,r,⟨hl,hr,lr,n⟩,h⟩ := gap_through
    ((mem E.lo).mpr ⟨⟨le_rfl,E.lt.le⟩,lv⟩) ((mem E.hi).mpr ⟨⟨E.lt.le,le_rfl⟩,rv⟩)
    ti (fun p => out ((mem _).mp p).2)
  obtain ⟨ls,vl⟩ := (mem l).mp hl
  obtain ⟨rs,vr⟩ := (mem r).mp hr
  refine ⟨_,⟨l,r,ls.1,rs.2,lr,vl,vr,?_,rfl⟩,mem_image_of_mem _ h⟩
  intro s hs vs
  exact n _ ((mem s).mpr ⟨⟨ls.1.trans hs.1.le,hs.2.le.trans rs.2⟩,vs⟩) hs

theorem piece_trace (h : C ∈ E.pieces V) {x : ℂ} (hx : x ∈ C) :
    x ∈ frontier R.region ∧ x ∉ V := by
  obtain ⟨l,r,ll,rr,_,_,_,n,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := hx
  exact ⟨E.path_frontier ⟨ll.trans ht.1.le,ht.2.le.trans rr⟩,n t ht⟩

theorem piece_closure (h : C ∈ E.pieces V) :
    ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ closure C = insert x (insert y C) := by
  obtain ⟨l,r,ll,rr,lr,vl,vr,n,rfl⟩ := h
  have sub : Icc l r ⊆ Icc E.lo E.hi := Icc_subset_Icc ll rr
  have inj := E.path_inj.mono sub
  have ct := E.path_cont.mono sub
  have ne : E.path l ≠ E.path r := fun eq => lr.ne (inj ⟨le_rfl,lr.le⟩ ⟨lr.le,le_rfl⟩ eq)
  have eq : closure (E.path '' Ioo l r) = E.path '' Icc l r := by
    refine Subset.antisymm (closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image_of_continuousOn ct).isClosed) ?_
    rw [← closure_Ioo lr.ne] at ct ⊢
    exact ct.image_closure
  refine ⟨_,vl,_,vr,ne,?_⟩
  rw [eq,← insert_left_Ioc lr.le,← insert_right_Ioo lr, image_insert_eq,image_insert_eq]

end Face.Side

namespace Face.Side

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X]
  {R S : Face q π} (E : R.Side) (F : S.Side) {V C D : Set ℂ}

/-- Propagation along one whole edge. The endpoint condition supplies
relative closedness, and the straight-side calculation supplies openness. -/
theorem piece_subset (loc : IsLocalHomeomorph π)
    (apart : R.region = S.region ∨ Disjoint R.region S.region)
    (hC : C ∈ E.pieces V) (hD : D ∈ F.pieces V)
    (reg : ∀ y ∈ C, π y ∉ singularSet q) (meet : (C ∩ D).Nonempty) : C ⊆ D := by
  obtain ⟨p,pv,w,wv,_,closed⟩ := F.piece_closure hD
  obtain ⟨l,r,ll,rr,lr,vl,vr,n,rfl⟩ := hC
  have sub : Ioo l r ⊆ Ioo E.lo E.hi := Ioo_subset_Ioo ll rr
  have ct : ContinuousOn E.path (Ioo l r) := E.path_cont.mono (sub.trans Ioo_subset_Icc_self)
  have ev (t : ℝ) (ht : t ∈ Ioo l r) : ∀ᶠ v in 𝓝 t, E.path t ∈ D ↔ E.path v ∈ D := by
    by_cases hit : E.path t ∈ D
    · obtain ⟨a,b,aa,bb,_,_,_,_,rfl⟩ := hD
      obtain ⟨u,hu,eq⟩ := hit
      obtain ⟨s,follow⟩ := E.contact F loc apart (sub ht) (Ioo_subset_Ioo aa bb hu)
        eq.symm (reg _ (mem_image_of_mem _ ht))
      have near : ∀ᶠ v in 𝓝 t, u+s*(v-t) ∈ Ioo a b :=
        (show Continuous (fun v : ℝ => u+s*(v-t)) from
          continuous_const.add (continuous_const.mul (continuous_id'.sub continuous_const))).continuousAt.eventually
          (isOpen_Ioo.mem_nhds (by simpa using hu))
      filter_upwards [follow,near] with v hv h
      exact iff_of_true ⟨u,hu,eq⟩ ⟨_,h,hv.symm⟩
    · have out : E.path t ∉ closure D := by
        rw [closed]
        rintro (e|e|h)
        · exact n t ht (e.symm ▸ pv)
        · exact n t ht (e.symm ▸ wv)
        · exact hit h
      have c := ct.continuousAt (isOpen_Ioo.mem_nhds ht)
      filter_upwards [c (isClosed_closure.isOpen_compl.mem_nhds out)] with v h
      exact iff_of_false hit (fun d => h (subset_closure d))
  obtain ⟨_,⟨w,hw,rfl⟩,wd⟩ := meet
  rintro _ ⟨t,ht,rfl⟩
  have trans := isPreconnected_Ioo.induction₂' (fun x y => E.path x ∈ D ↔ E.path y ∈ D)
    (fun x hx => ((ev x hx).filter_mono nhdsWithin_le_nhds).mono (fun y h => ⟨h,h.symm⟩))
    (fun _ _ _ _ _ _ h k => h.trans k) hw ht
  exact trans.mp wd

theorem piece_eq (loc : IsLocalHomeomorph π)
    (apart : R.region = S.region ∨ Disjoint R.region S.region)
    (hC : C ∈ E.pieces V) (hD : D ∈ F.pieces V)
    (reg : ∀ y ∈ C ∪ D, π y ∉ singularSet q) (meet : (C ∩ D).Nonempty) : C = D := by
  exact Subset.antisymm (E.piece_subset F loc apart hC hD
      (fun y h => reg y (Or.inl h)) meet)
    (F.piece_subset E loc (apart.imp Eq.symm (fun h => h.symm)) hD hC
      (fun y h => reg y (Or.inr h)) (inter_comm _ _ ▸ meet))

end Face.Side

namespace Tiling
variable {B V C D : Set ℂ} (T : Tiling q π B)

/-- The global cutting set includes endpoints even when their images
are interior points of a different side. -/
def vertices := ⋃ i : T.J, ⋃ E ∈ (T.face i).sides, {E.path E.lo, E.path E.hi}

/-- Unoriented open edges as actual subsets of the covering plane. -/
def edges (V : Set ℂ) := ⋃ i : T.J, ⋃ E ∈ (T.face i).sides, E.pieces V

theorem vertices_finite : T.vertices.Finite :=
  finite_iUnion (fun i => (T.face i).sides_finite.biUnion
    (fun _ _ => (finite_singleton _).insert _))

theorem endpoints {i : T.J} {E : (T.face i).Side} (h : E ∈ (T.face i).sides) :
    E.path E.lo ∈ T.vertices ∧ E.path E.hi ∈ T.vertices := by
  exact ⟨mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨E,h,Or.inl rfl⟩⟩,
    mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨E,h,Or.inr rfl⟩⟩⟩

theorem vertices_subset : T.vertices ⊆ ⋃ i, frontier (T.face i).region := by
  intro y hy
  obtain ⟨i,h⟩ := mem_iUnion.mp hy
  obtain ⟨E,_,hE⟩ := mem_iUnion₂.mp h
  apply mem_iUnion.mpr
  refine ⟨i,?_⟩
  rcases hE with e | e
  · exact e.symm ▸ E.path_frontier ⟨le_rfl,E.lt.le⟩
  · exact (show y = E.path E.hi from e).symm ▸ E.path_frontier ⟨E.lt.le,le_rfl⟩

theorem frontier_subset (i : T.J) : frontier (T.face i).region ⊆ B := by
  intro y hy
  exact T.cover.subset (mem_iUnion.mpr ⟨i,(T.face i).region_closure.subset hy.1⟩)

theorem edges_finite (fin : V.Finite) : (T.edges V).Finite :=
  finite_iUnion (fun i => (T.face i).sides_finite.biUnion
    (fun E _ => E.pieces_finite fin))

theorem mem_edges : C ∈ T.edges V ↔ ∃ i : T.J, ∃ E ∈ (T.face i).sides, C ∈ E.pieces V := by
  simp only [edges,mem_iUnion,exists_prop]

theorem edge_trace (h : C ∈ T.edges V) :
    ∃ i : T.J, C ⊆ frontier (T.face i).region \ V := by
  obtain ⟨i,E,_,p⟩ := T.mem_edges.mp h
  exact ⟨i,fun _ hy => E.piece_trace p hy⟩

theorem edges_cover (fin : V.Finite) (inc : T.vertices ⊆ V) :
    ⋃₀ T.edges V = (⋃ i, frontier (T.face i).region) \ V := by
  ext y
  constructor
  · intro hy
    obtain ⟨A,hA,ha⟩ := mem_sUnion.mp hy
    obtain ⟨i,p⟩ := T.edge_trace hA
    exact ⟨mem_iUnion.mpr ⟨i,(p ha).1⟩,(p ha).2⟩
  · rintro ⟨m,out⟩
    obtain ⟨i,h⟩ := mem_iUnion.mp m
    rw [Face.region_frontier] at h
    obtain ⟨w,hw,rfl⟩ := h
    obtain ⟨E,hE,t,ht,rfl⟩ := (T.face i).boundary_covered hw
    have ends := T.endpoints hE
    obtain ⟨C,hC,hc⟩ := E.pieces_cover fin (inc ends.1) (inc ends.2) ht out
    exact mem_sUnion.mpr ⟨C,T.mem_edges.mpr ⟨i,E,hE,hC⟩,hc⟩

theorem edge_closure (h : C ∈ T.edges V) :
    ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ closure C = insert x (insert y C) := by
  obtain ⟨_,E,_,p⟩ := T.mem_edges.mp h
  exact E.piece_closure p

theorem edge_regular (inc : T.vertices ⊆ V) (av : ∀ y ∈ B, π y ∉ P)
    (h : C ∈ T.edges V) {y : ℂ} (hy : y ∈ C) : π y ∉ singularSet q := by
  obtain ⟨i,sub⟩ := T.edge_trace h
  obtain ⟨fr,out⟩ := sub hy
  rintro (p|z)
  · exact av _ (T.frontier_subset _ fr) p
  · obtain ⟨w,hw,rfl⟩ := (T.face i).region_closure ▸ fr.1
    obtain ⟨s,t⟩ := (T.face i).zero_corner w hw z
    have bot : (T.face i).bottom ∈ (T.face i).sides := by simp [Face.sides]
    apply out
    have eq : w = (T.face i).bottom.z (T.face i).bottom.lo := Complex.ext s t
    rw [eq]
    exact inc (T.endpoints bot).1

/-- Open sides that meet after cutting at the global vertices agree
as sets. This also works after adding further vertices to the cut. -/
theorem edges_pairwise [T2Space X] [IsManifold 𝓘(ℂ) ω X]
    (loc : IsLocalHomeomorph π) (inc : T.vertices ⊆ V) (av : ∀ y ∈ B, π y ∉ P) :
    (T.edges V).PairwiseDisjoint id := by
  intro C c D d ne
  apply disjoint_left.mpr
  intro y cy dy
  obtain ⟨i,E,_,ec⟩ := T.mem_edges.mp c
  obtain ⟨j,F,_,fd⟩ := T.mem_edges.mp d
  apply ne
  apply E.piece_eq F loc _ ec fd _ ⟨y,cy,dy⟩
  · by_cases e : i = j
    · exact Or.inl (e ▸ rfl)
    · exact Or.inr (T.separate e)
  · intro x hx
    exact hx.elim (fun z => T.edge_regular inc av c z) (fun z => T.edge_regular inc av d z)

/-- A parametrization of a closed edge, including both vertices.
Open parameters give exactly the points of the open edge. -/
theorem edge_arc (h : C ∈ T.edges V) :
    ∃ γ : unitInterval → ℂ, Continuous γ ∧ Function.Injective γ ∧
      range γ = closure C ∧ γ 0 ∈ V ∧ γ 1 ∈ V ∧
      ∀ t, γ t ∈ C ↔ t ≠ 0 ∧ t ≠ 1 := by
  obtain ⟨i,E,_,l,r,ll,rr,lr,vl,vr,n,rfl⟩ := T.mem_edges.mp h
  have sub : Icc l r ⊆ Icc E.lo E.hi := Icc_subset_Icc ll rr
  have inj := E.path_inj.mono sub
  have ct := E.path_cont.mono sub
  let f := fun t : unitInterval => l+t.val*(r-l)
  have cf : Continuous f := continuous_const.add (continuous_subtypeVal.mul continuous_const)
  have f0 : f 0 = l := by simp [f]
  have f1 : f 1 = r := by simp [f]
  have mono : StrictMono f := fun i j h =>
    add_lt_add_right (mul_lt_mul_of_pos_right (show (i:ℝ) < (j:ℝ) from h) (sub_pos.mpr lr)) l
  have bound (t : unitInterval) : f t ∈ Icc l r := by
    rw [← f0,← f1]
    exact ⟨mono.monotone (unitInterval.nonneg _),mono.monotone (unitInterval.le_one _)⟩
  have rf : range f = Icc l r := by
    refine Subset.antisymm (range_subset_iff.mpr bound) ?_
    rw [← f0,← f1]
    exact intermediate_value_univ 0 1 cf
  refine ⟨E.path ∘ f,ct.comp_continuous cf bound,
    fun x y he => mono.injective (inj (bound x) (bound y) he),?_,?_,?_,?_⟩
  · rw [range_comp,rf]
    symm
    refine Subset.antisymm (closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image_of_continuousOn ct).isClosed) ?_
    rw [← closure_Ioo lr.ne] at ct ⊢
    exact ct.image_closure
  · rwa [Function.comp_apply,f0]
  · rwa [Function.comp_apply,f1]
  · intro t
    constructor
    · rintro ⟨x,hx,e⟩
      have eq : x = f t := inj (Ioo_subset_Icc_self hx) (bound t) e
      exact ⟨fun h => hx.1.ne' (eq.trans (h.symm ▸ f0)),fun h => hx.2.ne (eq.trans (h.symm ▸ f1))⟩
    · rintro ⟨a,b⟩
      apply mem_image_of_mem
      rw [← f0,← f1]
      exact ⟨mono (lt_of_le_of_ne (unitInterval.nonneg t) a.symm),
        mono (lt_of_le_of_ne (unitInterval.le_one t) b)⟩

theorem closed_edges_inter_subset [T2Space X] [IsManifold 𝓘(ℂ) ω X]
    (loc : IsLocalHomeomorph π) (inc : T.vertices ⊆ V) (av : ∀ y ∈ B, π y ∉ P)
    (c : C ∈ T.edges V) (d : D ∈ T.edges V) (ne : C ≠ D) : closure C ∩ closure D ⊆ V := by
  have elem {A : Set ℂ} (h : A ∈ T.edges V) {y : ℂ} (hy : y ∈ closure A) (out : y ∉ V) :
      y ∈ A := by
    obtain ⟨s,sv,t,tv,-,eq⟩ := T.edge_closure h
    rw [eq] at hy
    rcases hy with e|e|m
    · exact (out (e.symm ▸ sv)).elim
    · exact (out (e.symm ▸ tv)).elim
    · exact m
  intro y hy
  by_contra out
  exact disjoint_left.mp (T.edges_pairwise loc inc av c d ne)
    (elem c hy.1 out) (elem d hy.2 out)

end Tiling
end RiemannSurface.Flat.Mesh
