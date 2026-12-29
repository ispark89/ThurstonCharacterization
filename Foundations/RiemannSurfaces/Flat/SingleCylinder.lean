/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FiniteStrebel
public import Foundations.TeichmullerSpaces.Extremal.ExtremalCriterion
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section
open Teichmuller.Extremal Surface Surface.FiniteType
/-! # The height of a one-cylinder foliation

Use a half-open period cell to pull arbitrary disjoint chart packings back
to a single Euclidean rectangle. The flat core length bound then applies
to every competing embedded cylinder representing the same marked class. -/
open Surface Thurston Set MeasureTheory Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat

section Marked
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted

theorem _root_.Surface.FiniteType.Cylinder.represents_height {M : MarkedRiemannSurface S P} {C : Set S}
    (A : Cylinder (M.f '' P)) (core : CurveIsotopic (M.f '' P) A.core (M.f '' C)) :
    RepresentsCylinder M C true A.modulus := by
  let d (z : ℂ) := z * (A.c : ℂ)
  have cp := A.cpos
  have ne : (A.c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr cp.ne'
  have mem (z : ℂ) : d z ∈ strip A.h ↔ z ∈ strip A.modulus := by
    simp only [d, strip, mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, abs_mul, abs_of_pos cp, Cylinder.modulus]
    rw [← lt_div_iff₀ cp, div_right_comm]
  have emb (z : ℂ) (hz : z ∈ strip A.modulus) (w : ℂ) (hw : w ∈ strip A.modulus) :
      A.g (d z) = A.g (d w) ↔ ∃ n : ℤ, z = w + n := by
    rw [A.embedded _ ((mem _).mpr hz) _ ((mem _).mpr hw)]
    exact exists_congr fun n => by
      dsimp [d]
      rw [← add_mul,mul_left_inj' ne]
  have hp : 0 < A.modulus := div_pos A.hpos cp
  have real (x : ℝ) : (x : ℂ) ∈ strip A.modulus := by simpa [strip] using half_pos hp
  refine ⟨hp,A.g ∘ d,A.hol.comp ?_ (fun z hz => (mem z).mpr hz),
    fun z hz => A.avoids _ ((mem z).mpr hz),?_,?_,?_,fun _ z hz w hw => (emb z hz w hw).mp⟩
  · exact (show Differentiable ℂ d by unfold d; fun_prop).mdifferentiable.mdifferentiableOn
  · intro z hz
    exact (emb _ (by simpa [strip] using hz) z hz).mpr ⟨1,by simp⟩
  · intro x y h
    obtain ⟨n,hn⟩ := (emb _ (real x) _ (real y)).mp h
    exact ⟨n,Complex.ofReal_injective (by push_cast; exact hn)⟩
  · apply (CurveIsotopic.image_iff M.f rfl).mp
    rw [← range_comp]
    have eq : range (M.f ∘ fun t : ℝ => M.f.symm ((A.g ∘ d) t)) = A.core := by
      ext x
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨t*A.c,by simp [d]⟩
      · rintro ⟨t,rfl⟩
        refine ⟨t/A.c,?_⟩
        simp [d,div_mul_cancel₀ _ ne]
    rw [eq]
    exact core.symm

theorem height_to_cylinder {M : MarkedRiemannSurface S P} {C : Set S} {h : ℝ}
    (test : RepresentsCylinder M C true h) :
    ∃ B : Cylinder (M.f '' P), B.modulus = h ∧ CurveIsotopic (M.f '' P) B.core (M.f '' C) := by
  obtain ⟨p,u,hol,av,per,_,core,emb⟩ := test
  have trans (z : ℂ) (hz : z ∈ strip h) (n : ℤ) : u (z+n) = u z := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [Int.cast_add,Int.cast_one,← add_assoc,per _ (by simpa [strip] using hz),ih]
    | pred n ih =>
      rw [Int.cast_sub,Int.cast_one,← add_sub_assoc]
      have eq := per (z + (↑(-↑n : ℤ) : ℂ) - 1) (by simpa [strip] using hz)
      rw [sub_add_cancel,ih] at eq
      exact eq.symm
  have deck (z : ℂ) (hz : z ∈ strip h) (w : ℂ) (hw : w ∈ strip h) :
      u z = u w ↔ ∃ n : ℤ, z = w + n * ((1:ℝ):ℂ) := by
    simp only [Complex.ofReal_one,mul_one]
    refine ⟨emb rfl z hz w hw,?_⟩
    rintro ⟨n,rfl⟩
    exact trans w hw n
  refine ⟨⟨h,1,p,one_pos,u,hol,av,deck⟩,div_one _,?_⟩
  have iso := core.symm.image M.f rfl
  rw [← range_comp] at iso
  simpa [Cylinder.core,Function.comp_def] using iso
end Marked

section Area
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {P : Set X}

private def periodCell (A : Cylinder P) := {z : ℂ | z ∈ strip A.h ∧ z.re ∈ Ico 0 A.c}

private theorem cell_meas (A : Cylinder P) : MeasurableSet (periodCell A) :=
  (isOpen_lt Complex.continuous_im.abs continuous_const).measurableSet.inter
    (measurableSet_Ico.preimage Complex.continuous_re.measurable)

private theorem cell_volume (A : Cylinder P) :
    volume (periodCell A) = ENNReal.ofReal (A.modulus * A.c ^ 2) := by
  rw [show periodCell A =
      Complex.measurableEquivRealProd ⁻¹' (Ico 0 A.c ×ˢ Ioo (-(A.h / 2)) (A.h / 2)) by
    ext z
    change |z.im| < A.h / 2 ∧ z.re ∈ Ico 0 A.c ↔
      z.re ∈ Ico 0 A.c ∧ z.im ∈ Ioo (-(A.h / 2)) (A.h / 2)
    rw [and_comm,abs_lt]; rfl]
  have hp := A.cpos
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ioo).nullMeasurableSet]
  change (volume.prod volume) _ = _
  rw [Measure.prod_prod,Real.volume_Ico,Real.volume_Ioo,sub_zero,
    show A.h / 2 - -(A.h / 2) = A.h by ring,← ENNReal.ofReal_mul hp.le]
  congr 1
  unfold Cylinder.modulus
  field_simp

private theorem cell_inj (A : Cylinder P) : InjOn A.g (periodCell A) := by
  intro z hz w hw eq
  obtain ⟨k,hk⟩ := (A.embedded z hz.1 w hw.1).mp eq
  have re : z.re - k • A.c = w.re := by rw [hk]; simp [zsmul_eq_mul]
  obtain ⟨m,_,uniq⟩ := existsUnique_sub_zsmul_mem_Ico A.cpos z.re 0
  have hm : k = m := uniq _ (by dsimp only; rw [re, zero_add]; exact hw.2)
  have h0 : 0 = m := uniq _ (by dsimp only; rw [zero_smul, sub_zero, zero_add]; exact hz.2)
  simpa [hm.trans h0.symm] using hk

private theorem cell_cover (A : Cylinder P) : A.g '' periodCell A = A.region := by
  refine Set.Subset.antisymm (image_mono fun _ h => h.1) ?_
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico A.cpos w.re 0
  let z := w - (k : ℂ) * (A.c : ℂ)
  have hz : z ∈ strip A.h := by simpa [z,strip] using hw
  refine ⟨z,⟨hz,?_⟩,((A.embedded _ hw _ hz).mpr ⟨k,by simp [z]⟩).symm⟩
  simpa [z,zsmul_eq_mul] using hk

variable [IsManifold 𝓘(ℂ) ω X]

private theorem pull_piece (q : QuadraticDifferential P) (A : Cylinder P)
    (hor : q.horizontal A)
    (full : (Presentation.charts X).Almost (fun x => x ∈ A.region))
    (e : Coordinate X) {s : Set ℂ} (m : MeasurableSet s) (sub : s ⊆ e.val.target) :
    ∃ t : Set ℂ, MeasurableSet t ∧ t ⊆ periodCell A ∧ A.g '' t ⊆ e.val.symm '' s ∧
      (∫ z in s, ‖q.coeff e z‖) = ∫ _ in t, (1:ℝ) := by
  classical
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  let f := e.val ∘ A.g
  let V := strip A.h ∩ A.g ⁻¹' e.val.source
  have op : IsOpen (strip A.h) := isOpen_lt Complex.continuous_im.abs continuous_const
  have ov : IsOpen V := A.hol.continuousOn.isOpen_inter_preimage op e.val.open_source
  have cv : ContinuousOn f V :=
    e.val.continuousOn.comp (A.hol.continuousOn.mono inter_subset_left) (fun _ h => h.2)
  let t := periodCell A ∩ V ∩ f ⁻¹' s
  have mt : MeasurableSet t := by
    have cc : Measurable (V.piecewise f (fun _ => 0)) :=
      cv.measurable_piecewise continuousOn_const ov.measurableSet
    have eq : t = periodCell A ∩ V ∩ ((V.piecewise f (fun _ => 0)) ⁻¹' s) := by
      ext z
      by_cases h : z ∈ V <;> simp [t,h]
    rw [eq]
    exact ((cell_meas A).inter ov.measurableSet).inter (m.preimage cc)
  have tc : t ⊆ periodCell A := fun _ h => h.1.1
  have src {z : ℂ} (h : z ∈ t) : A.g z ∈ e.val.source := h.1.2.2
  have inj : InjOn f t := e.val.injOn.comp ((cell_inj A).mono tc) (fun _ h => src h)
  have di (z : ℂ) (hz : z ∈ t) : DifferentiableAt ℂ f z :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) e.property (src hz)).comp z
        (A.hol.mdifferentiableAt (op.mem_nhds (tc hz).1)))
  have eq : s =ᵐ[volume] f '' t := by
    filter_upwards [full e] with w hw
    refine ⟨fun h => ?_,?_⟩
    · have hit : e.val.symm w ∈ A.g '' periodCell A := (cell_cover A).symm ▸ hw (sub h)
      obtain ⟨z,hz,he⟩ := hit
      have val : f z = w := by rw [show f z = e.val (A.g z) from rfl,he,e.val.right_inv (sub h)]
      exact ⟨z,⟨⟨hz,hz.1,show A.g z ∈ e.val.source from he.symm ▸ e.val.map_target (sub h)⟩,
        show f z ∈ s from val.symm ▸ h⟩,val⟩
    · rintro ⟨z,hz,rfl⟩
      exact hz.2
  refine ⟨t,mt,tc,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨f z,hz.2,e.val.left_inv (src hz)⟩
  let F (z : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ
  have hf : ∀ z ∈ t, HasFDerivWithinAt f (F z) t z := fun z hz =>
    ((di z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [setIntegral_congr_set eq, integral_image_eq_integral_abs_det_fderiv_smul volume mt hf inj]
  apply setIntegral_congr_fun mt
  intro z hz
  have det : (F z).det = ‖deriv f z‖^2 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two,
      ← Complex.normSq_eq_norm_sq]
    simp [F,LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
      Complex.normSq_apply]
  have val := congrArg norm (hor z (tc hz).1 e (src hz))
  rw [norm_mul,norm_pow,norm_one] at val
  dsimp only
  rw [det,abs_of_nonneg (sq_nonneg _),smul_eq_mul,mul_comm]
  exact val

/-- A full horizontal cylinder gives an upper bound for every packing,
including packings intersecting its seam. -/
theorem area_bound_of_full_cylinder (q : QuadraticDifferential P) (A : Cylinder P)
    (hor : q.horizontal A)
    (full : (Presentation.charts X).Almost (fun x => x ∈ A.region))
    (U : Set X) : q.area U ≤ A.modulus * A.c ^ 2 := by
  have pos : 0 < A.modulus * A.c ^ 2 :=
    mul_pos (div_pos A.hpos A.cpos) (pow_pos A.cpos 2)
  apply Real.sSup_le _ pos.le
  rintro _ ⟨n,e,s,hs,dis,rfl⟩
  choose t mt tc im eq using fun i => pull_piece q A hor full (e i) (hs i).1 (hs i).2.1
  have ds : Pairwise (Function.onFun Disjoint t) := by
    intro i j ne
    refine disjoint_left.mpr fun z h k => ?_
    exact disjoint_left.mp (dis i j ne) (im i ⟨z,h,rfl⟩) (im j ⟨z,k,rfl⟩)
  have int : IntegrableOn (fun _ => (1:ℝ)) (periodCell A) :=
    integrableOn_const (by rw [cell_volume]; exact ENNReal.ofReal_ne_top)
  simp_rw [eq]
  rw [← integral_iUnion_fintype mt ds (fun i => int.mono_set (tc i))]
  refine (setIntegral_mono_set int (Eventually.of_forall fun _ => zero_le_one)
    (Eventually.of_forall fun _ h => iUnion_subset tc h)).trans_eq ?_
  rw [setIntegral_const,Measure.real,cell_volume,ENNReal.toReal_ofReal pos.le,smul_eq_mul,mul_one]

end Area

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S] {P : Set S}

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

/-- A full maximal horizontal cylinder realizes the supremum over all
embedded cylinders and over all representatives of the marked class. -/
theorem single_cylinder_height (M : MarkedRiemannSurface S P) (C : Set S)
    (fin : P.Finite) (neg : Negative M.X (M.f '' P))
    (q : QuadraticDifferential (M.f '' P)) (A : Cylinder (M.f '' P))
    (maximal : (Presentation.charts M.X).Maximal q A)
    (core : CurveIsotopic (M.f '' P) A.core (M.f '' C))
    (full : (Presentation.charts M.X).Almost (fun x => x ∈ A.region)) :
    cylinderHeight (TeichmullerSpace.mk M) C true = A.modulus := by
  let := M.f.compactSpace
  let H := {h : ℝ | ∃ N : MarkedRiemannSurface S P,
    TeichmullerSpace.mk N = TeichmullerSpace.mk M ∧ RepresentsCylinder N C true h}
  have mem : A.modulus ∈ H := ⟨M,rfl,A.represents_height core⟩
  have closed : (Presentation.charts M.X).ClosedLeaves q :=
    (Presentation.charts M.X).almost_mono full (fun _ h => ⟨A,maximal,h⟩)
  have ub : A.modulus ∈ upperBounds H := by
    rintro h ⟨N,eq,test⟩
    obtain ⟨B,rfl,iso⟩ := height_to_cylinder (same_test eq test)
    have cmp := External.finite_strebel_area (.charts M.X) (fin.image M.f) neg q
      closed A B maximal (iso.trans core.symm)
    have bound := area_bound_of_full_cylinder q A maximal.1 full B.region
    exact le_of_mul_le_mul_right (cmp.1.trans bound) (pow_pos A.cpos 2)
  exact le_antisymm (csSup_le (s := H) ⟨_,mem⟩ ub) (le_csSup ⟨_,ub⟩ mem)


section Transport
variable {T V : Type} [TopologicalSpace T] [TopologicalSpace V] {R D : Set T}

private theorem group_inverse (a : T ≃ₜ V) {x : T} {y : V} (h : a x = y) (j : a.symm y = x) :
    (FundamentalGroup.mapOfEq a.symm.toContinuousMap j).comp
      (FundamentalGroup.mapOfEq a.toContinuousMap h) = MonoidHom.id (FundamentalGroup T x) := by
  apply MonoidHom.ext
  rintro ⟨p⟩
  change Path.Homotopic.Quotient x x at p
  induction p with
  | mk γ =>
    erw [MonoidHom.comp_apply,FundamentalGroup.mapOfEq_apply,FundamentalGroup.mapOfEq_apply]
    change FundamentalGroup.fromPath
      (.mk (((γ.map a.continuous).cast h.symm h.symm).map a.symm.continuous |>.cast j.symm j.symm)) =
      FundamentalGroup.fromPath (.mk γ)
    congr 2
    ext t
    exact a.symm_apply_apply _

theorem _root_.Surface.FiniteType.Negative.image (neg : Negative T R) (a : T ≃ₜ V) : Negative V (a '' R) := by
  unfold Negative
  rw [ncard_image_of_injective R a.injective]
  rcases neg with ⟨⟨e⟩,hp⟩|⟨g,⟨p,⟨f⟩⟩,h⟩
  · exact .inl ⟨⟨a.symm.trans e⟩,hp⟩
  let k : FundamentalGroup T p ≃* FundamentalGroup V (a p) :=
    MonoidHom.toMulEquiv _ _ (group_inverse a rfl (a.symm_apply_apply p))
      (group_inverse a.symm (a.symm_apply_apply p) rfl)
  exact .inr ⟨g,⟨a p,⟨k.symm.abelianizationCongr.trans f⟩⟩,h⟩

theorem _root_.Surface.FiniteType.Essential.image (hc : Essential R D) (a : T ≃ₜ V) : Essential (a '' R) (a '' D) := by
  by_cases h : Nonempty (T ≃ₜ OnePoint ℂ)
  · exact (essential_sphere ⟨a.symm.trans h.some⟩).mpr
      (((essential_sphere h).mp hc).image a rfl)
  have no : ¬ Nonempty (V ≃ₜ OnePoint ℂ) := fun e => h ⟨a.trans e.some⟩
  obtain ⟨⟨e⟩,d,ess⟩ := (essential_other h).mp hc
  refine (essential_other no).mpr
    ⟨⟨(a.image D).symm.trans e⟩,disjoint_image_of_injective a.injective d,?_⟩
  rintro ⟨y,sh⟩
  apply ess
  refine ⟨a.symm y,?_⟩
  intro W hW
  obtain ⟨u,hu,sub⟩ := sh (a.symm ⁻¹' W) (a.symm.continuous.continuousAt hW)
  have eq : a.symm '' (a '' R) = R := by rw [a.image_symm,preimage_image_eq _ a.injective]
  have iso := (hu.postcomp a.symm).precompMarking a.symm eq
  have left : (a.symm.toContinuousMap.comp (Homeomorph.refl V).toContinuousMap).comp
      a.toContinuousMap = (Homeomorph.refl T).toContinuousMap := by
    ext x
    exact a.symm_apply_apply x
  change SurfaceIsotopicRel _ ((a.symm.toContinuousMap.comp (Homeomorph.refl V).toContinuousMap).comp
    a.toContinuousMap) R at iso
  rw [left] at iso
  exact ⟨a.trans (u.trans a.symm),iso,fun _ hz => sub (mem_image_of_mem _ hz)⟩

end Transport

/-- For any essential class the one-cylinder Jenkins–Strebel theorem
provides an actual maximizer of the embedded height. -/
theorem height_attained (M : MarkedRiemannSurface S P) {C : Set S}
    (fin : P.Finite) (neg : Negative S P) (hc : Essential P C) :
    ∃ A : Cylinder (M.f '' P), CurveIsotopic (M.f '' P) A.core (M.f '' C) ∧
      cylinderHeight (TeichmullerSpace.mk M) C true = A.modulus := by
  let := M.f.compactSpace
  let Γ : CurveSystem (M.f '' P) 1 :=
    ⟨one_pos,fun _ => M.f '' C,fun _ => hc.image M.f,
      fun i j ne => (ne (Subsingleton.elim i j)).elim,
      fun i j ne => (ne (Subsingleton.elim i j)).elim⟩
  obtain ⟨q,⟨⟨_,A,_,_,info,_,all⟩,_⟩,_⟩ :=
    strebel_on_surface (fin.image M.f) (neg.image M.f) Γ (fun _ => 1) (fun _ => one_pos)
  refine ⟨A 0,(info 0).2.1,single_cylinder_height M C fin (neg.image M.f)
    q (A 0) (info 0).1 (info 0).2.1 ?_⟩
  apply (Presentation.charts M.X).almost_mono all
  rintro x ⟨i,hi⟩
  simpa [show i = 0 from Subsingleton.elim _ _] using hi

theorem embedded_height_positive (M : MarkedRiemannSurface S P) {C : Set S}
    (fin : P.Finite) (neg : Negative S P) (hc : Essential P C) :
    0 < cylinderHeight (TeichmullerSpace.mk M) C true := by
  obtain ⟨A,_,eq⟩ := height_attained M fin neg hc
  rw [eq]
  exact div_pos A.hpos A.cpos

theorem represents_height_sup (M : MarkedRiemannSurface S P) {C : Set S}
    (fin : P.Finite) (neg : Negative S P) (hc : Essential P C) :
    RepresentsCylinder M C true (cylinderHeight (TeichmullerSpace.mk M) C true) := by
  obtain ⟨A,iso,eq⟩ := height_attained M fin neg hc
  rw [eq]
  exact A.represents_height iso

end RiemannSurface.Flat
end


