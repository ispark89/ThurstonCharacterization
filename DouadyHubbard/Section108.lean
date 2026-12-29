/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import DouadyHubbard.Section08
public import Foundations.RiemannSurfaces.QuadraticDifferentials.CylinderSystems
public import Foundations.HyperbolicSurfaces.ParallelPacking
public import DouadyHubbard.InitialSystem

@[expose] public section
open Surface Thurston Thurston.Sphere Set Filter Topology Function MeasureTheory
open scoped Manifold ContDiff OnePoint Thurston.Sphere NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1000000
namespace DouadyHubbard.Section108
open SphereQuadratic
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted MarkedRiemannSurface.hausdorff MarkedRiemannSurface.analytic MarkedRiemannSurface.secondCountable
attribute [local instance] Punctured.topology Punctured.hausdorff Punctured.charted Punctured.analytic

variable (B : ThurstonMap Y) {n m : ℕ} (Γ : StableMulticurve B n)

/-- A commuting square gives the annular covering data with different
markings on source and target. -/
theorem lift_column_between {a b : Y ≃ₜ Y} {R : Y → Y}
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) R) (comm : ∀ x, R (b x) = a (B.f x))
    (j : Fin n) (A : Cylinder (a '' B.P))
    (iso : CurveIsotopic (a '' B.P) A.core (a '' Γ.curve j)) :
    ∃ L : Set Y → Cylinder (b '' B.P),
      (∀ D ∈ Γ.lifts j, CurveIsotopic (b '' B.P) (L D).core (b '' D) ∧
        (L D).h = A.h ∧ (L D).c = (Γ.degree j D : ℝ) * A.c ∧
        ∀ z ∈ strip (L D).h, R ((L D).g z) = A.g z) ∧
      ∀ D ∈ Γ.lifts j, ∀ E ∈ Γ.lifts j, D ≠ E → Disjoint (L D).region (L E).region := by
  classical
  have iso' : CurveIsotopic B.P (Γ.curve j) (a.symm '' A.core) := by
    apply (CurveIsotopic.image_iff a rfl).mp
    simpa [image_image] using iso.symm
  obtain ⟨u,v,hu,hv,lift,card⟩ := iso'.lift_components (F := B)
  have pre (C : Set Y) : b '' (B.f ⁻¹' C) = R ⁻¹' (a '' C) := by
    ext x
    obtain ⟨x,rfl⟩ := b.surjective x
    rw [b.injective.mem_set_image, mem_preimage, mem_preimage, comm,a.injective.mem_set_image]
  have preA : b '' (B.f ⁻¹' (a.symm '' A.core)) = R ⁻¹' A.core := by
    rw [pre,image_image]; simp
  have fin (y : Y) : (R ⁻¹' {y}).Finite := by
    obtain ⟨x,rfl⟩ := a.surjective y
    rw [← show a '' {x} = {a x} by simp,← pre]
    exact (B.fiber_finite x).image _
  have sur : Surjective R := by
    intro y
    obtain ⟨y,rfl⟩ := a.surjective y
    have non : (B.f ⁻¹' {y}).Nonempty := by
      by_contra h
      have he : B.f ⁻¹' {y} = ∅ := not_nonempty_iff_eq_empty.mp h
      have ec : (B.fiber_finite y).toFinset = ∅ := by
        ext x; simp [he]
      have d := B.degree_formula y
      rw [ec,Finset.sum_empty] at d
      exact (by have hd := B.degree_ge_two; omega : B.degree ≠ 0) d.symm
    obtain ⟨x,hx⟩ := non
    exact ⟨b x,by rw [comm,show B.f x = y from hx]⟩
  have cov : IsCoveringMapOn R (a '' B.P)ᶜ := by
    have e : R = a ∘ B.f ∘ b.symm := by
      funext z; obtain ⟨x,rfl⟩ := b.surjective z; simp [comm]
    have h := (B.covering_off_P.comp_homeomorph b.symm).homeomorph_comp a
    rw [e,← a.image_compl,Homeomorph.image_eq_preimage_symm]
    exact h
  have marks : MapsTo R (b '' B.P) (a '' B.P) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [comm]
    exact mem_image_of_mem a (B.mapsTo_P hx)
  obtain ⟨L,info,dis⟩ := External.annulus_sheets_between R hol fin cov marks sur A
  have comp (D : Set Y) (hD : D ∈ Γ.lifts j) :
      ∃ x ∈ R ⁻¹' A.core, connectedComponentIn (R ⁻¹' A.core) x = b '' (v '' D) := by
    obtain ⟨x,hx,he⟩ := ((lift D).mp ((Γ.mem_lifts _ _).mp hD)).1
    refine ⟨b x,preA ▸ mem_image_of_mem b hx,?_⟩
    rw [← preA,← b.image_connectedComponentIn hx,he]
  refine ⟨fun D => L (b '' (v '' D)),?_,?_⟩
  · intro D hD
    obtain ⟨core,height,circ,proj⟩ := info _ (comp D hD)
    obtain ⟨e⟩ := (Γ.essential j).1
    let y := e.symm 1
    have hy : a (u y.val) ∈ A.core := by
      have h : u y.val ∈ a.symm '' A.core := hu ▸ mem_image_of_mem u y.property
      obtain ⟨z,hz,eq⟩ := h
      rwa [← eq,a.apply_symm_apply]
    refine ⟨core.symm ▸ ((hv D).symm.image b rfl),height,?_,proj⟩
    rw [circ _ hy,← show a '' {u y.val} = {a (u y.val)} by simp,← pre,← image_inter b.injective,
      ncard_image_of_injective _ b.injective,← card,Γ.fiber_card _ _ hD _ y.property]
  · intro D hD E hE ne
    exact dis _ _ (comp D hD) (comp E hE) (b.injective.image_injective.ne (v.injective.image_injective.ne ne))


/-- Finite annular families indexed by the supported classes. Parallel
components are retained instead of merged. Their total moduli are the
quantity used in the forward-invariance argument. -/
structure AnnularSystem (e : Fin m ↪ Fin n) (a : Y ≃ₜ Y) where
  size : Fin m → ℕ
  cyl : ∀ i, Fin (size i) → Cylinder (a '' B.P)
  core : ∀ i t, CurveIsotopic (a '' B.P) (cyl i t).core (a '' Γ.curve (e i))
  separate : ∀ (x y : Σ i, Fin (size i)), x ≠ y →
    Disjoint (cyl x.1 x.2).region (cyl y.1 y.2).region

namespace AnnularSystem
variable {B Γ} {e : Fin m ↪ Fin n} {a : Y ≃ₜ Y}
def mass (A : AnnularSystem B Γ e a) (i : Fin m) : ℝ :=
  ∑ t, (A.cyl i t).modulus

/-- Pullback of all parallel components, with one sheet per actual lift.
There is no assumption that the positive support is stable on its own. -/
theorem pullback (A : AnnularSystem B Γ e a) {b : Y ≃ₜ Y} {R : Y → Y}
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) R) (comm : ∀ x, R (b x) = a (B.f x)) :
    ∃ D : AnnularSystem B Γ e b, ∀ i,
      D.mass i = ∑ j, Γ.matrix (e i) (e j) * A.mass j := by
  classical
  choose L info dis using fun (j : Fin m) (t : Fin (A.size j)) =>
    lift_column_between B Γ hol comm (e j) (A.cyl j t) (A.core j t)
  let J (i : Fin m) := Σ j : Fin m, Σ _t : Fin (A.size j), ↥(Strebel.entries Γ (e i) (e j))
  let k (i : Fin m) := Fintype.card (J i)
  let f (i : Fin m) : Fin (k i) ≃ J i := (Fintype.equivFin (J i)).symm
  let E (i : Fin m) (x : J i) : Cylinder (b '' B.P) := L x.1 x.2.1 x.2.2.val
  have data (i : Fin m) (x : J i) := (Strebel.entry_mem Γ _ _ _).mp x.2.2.property
  have Ecore (i : Fin m) (x : J i) :
      CurveIsotopic (b '' B.P) (E i x).core (b '' Γ.curve (e i)) :=
    (info x.1 x.2.1 _ (data i x).1).1.trans ((data i x).2.image b rfl)
  have maps (i : Fin m) (x : J i) : MapsTo R (E i x).region (A.cyl x.1 x.2.1).region := by
    obtain ⟨_,h,_,proj⟩ := info x.1 x.2.1 _ (data i x).1
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,h ▸ hz,(proj _ hz).symm⟩
  have sep (i i' : Fin m) (x : J i) (y : J i')
      (ne : (⟨i,x⟩ : Σ i, J i) ≠ ⟨i',y⟩) : Disjoint (E i x).region (E i' y).region := by
    rcases x with ⟨j,t,C,hC⟩
    rcases y with ⟨l,s,D,hD⟩
    by_cases h : (⟨j,t⟩ : Σ j, Fin (A.size j)) = ⟨l,s⟩
    · have h1 := congrArg Sigma.fst h
      dsimp at h1
      subst l
      obtain rfl : t = s := by simpa using h
      have hd : C ≠ D := by
        rintro rfl
        have ii : i = i' := by
          by_contra bad
          exact Γ.distinct _ _ (e.injective.ne bad)
            (((Strebel.entry_mem Γ _ _ _).mp hC).2.symm.trans ((Strebel.entry_mem Γ _ _ _).mp hD).2)
        subst i'
        exact ne rfl
      exact dis j t C ((Strebel.entry_mem Γ _ _ _).mp hC).1 D
        ((Strebel.entry_mem Γ _ _ _).mp hD).1 hd
    · exact disjoint_left.mpr fun _ hx hy =>
        disjoint_left.mp (A.separate _ _ h) (maps i _ hx) (maps i' _ hy)
  let D : AnnularSystem B Γ e b :=
    { size := k
      cyl := fun i t => E i (f i t)
      core := fun i t => Ecore i (f i t)
      separate := by
        rintro ⟨i,t⟩ ⟨j,s⟩ ne
        apply sep i j (f i t) (f j s)
        intro h
        have ij := congrArg Sigma.fst h
        dsimp at ij
        subst j
        have eq : f i t = f i s := by simpa using h
        exact ne (by rw [(f i).injective eq]) }
  refine ⟨D,?_⟩
  intro i
  change ∑ t, (E i (f i t)).modulus = _
  calc
    _ = ∑ x : J i, (E i x).modulus := (f i).sum_comp (fun x => (E i x).modulus)
    _ = _ := ?_
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_sigma, mass]
  have mat : Γ.matrix (e i) (e j) =
      ∑ C : ↥(Strebel.entries Γ (e i) (e j)), (1 : ℝ) / (Γ.degree (e j) C.val : ℝ) :=
    (Finset.sum_coe_sort _ _).symm
  rw [mat,Finset.sum_mul,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨_,h,c,_⟩ := info j t C.val ((Strebel.entry_mem Γ _ _ _).mp C.property).1
  change (L j t C.val).h / (L j t C.val).c =
    (1 / (Γ.degree (e j) C.val : ℝ)) * ((A.cyl j t).h / (A.cyl j t).c)
  rw [h,c]
  ring


/-- The cyclic-cover height bounds the total modulus of all the parallel
annuli even when there is no single enclosing annulus in the family. -/
theorem mass_le (A : AnnularSystem B Γ e a) (ha : PositiveMarking a) (i : Fin m) :
    A.mass i ≤ cylinderHeight (TeichmullerSpace.mk (ha.marked B.P)) (Γ.curve (e i)) false := by
  let M := ha.marked B.P
  have hc := Γ.essential (e i)
  have hp : 3 ≤ B.P.ncard := le_trans (by decide) (hc.four_le B.sphere.some B.pcf)
  obtain ⟨U,hu⟩ := External.punctured_uniformization B.sphere B.pcf hp M
  obtain ⟨g,hg,iso⟩ := U.straightens _ ((Surface.FiniteType.essential_sphere B.sphere).mpr hc)
  obtain ⟨H,_,scale,_,top⟩ := U.maximal B.pcf hu hc.2.1 hc.1.some.symm g hg iso
  have bd := U.pack_cylinders B.pcf hu g hg iso (fun t => (A.cyl i t).toFT)
    (fun t => by
      apply (CurveIsotopic.image_iff a rfl).mp
      rw [image_image]
      change CurveIsotopic (a '' B.P) ((a ∘ a.symm) '' (A.cyl i t).core) (a '' Γ.curve (e i))
      simpa using A.core i t)
    (fun t s ne => A.separate ⟨i,t⟩ ⟨i,s⟩ (fun h => ne (by simpa using h)))
  change A.mass i ≤ cylinderHeight (TeichmullerSpace.mk M) _ _
  have hH : cylinderHeight (TeichmullerSpace.mk M) (Γ.curve (e i)) false = H := top.csSup_eq
  rw [hH]
  exact bd.trans_eq ((div_eq_iff (mul_pos (by norm_num) g.pos).ne').mpr (by linarith [scale]))

end AnnularSystem

variable {B Γ} (e : Fin m ↪ Fin n)

/-- The thick annular locus of Hubbard's Lemma 10.8.3; in this
variant the total of a finite disjoint collection of parallel annuli is
used. No straightness or q-area inequality enters forward invariance. -/
def AnnularLocus (v : Fin m → ℝ) (x : TeichmullerSpace Y B.P) : Prop :=
  ∃ (a : Y ≃ₜ Y) (ha : PositiveMarking a), x = TeichmullerSpace.mk (ha.marked B.P) ∧
    ∃ A : AnnularSystem B Γ e a, ∀ i, v i ≤ A.mass i

theorem locus_forward {v : Fin m → ℝ} {r : ℝ}
    (hr : ∀ i, r * v i ≤ ∑ j, Γ.matrix (e i) (e j) * v j)
    (x : TeichmullerSpace Y B.P) (hx : AnnularLocus (Γ := Γ) e v x) :
    AnnularLocus (Γ := Γ) e (fun i => r * v i) (B.sigma x) := by
  obtain ⟨a,ha,rfl,A,bd⟩ := hx
  obtain ⟨b,hb,R,eq,rat,comm⟩ := proposition_2_2 B ha
  obtain ⟨D,hm⟩ := A.pullback rat.mdifferentiable comm
  refine ⟨b,hb,eq,D,fun i => (hr i).trans ?_⟩
  rw [hm]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bd j) (Γ.matrix_nonneg _ _)

theorem locus_invariant {v : Fin m → ℝ} {r : ℝ} (r1 : 1 ≤ r)
    (v0 : ∀ i, 0 ≤ v i)
    (hr : ∀ i, r * v i ≤ ∑ j, Γ.matrix (e i) (e j) * v j)
    (x : TeichmullerSpace Y B.P) (hx : AnnularLocus (Γ := Γ) e v x) :
    AnnularLocus (Γ := Γ) e v (B.sigma x) := by
  obtain ⟨a,ha,eq,A,bd⟩ := locus_forward e hr x hx
  exact ⟨a,ha,eq,A,fun i => (show v i ≤ r * v i by simpa using mul_le_mul_of_nonneg_right r1 (v0 i)).trans (bd i)⟩

theorem locus_height {v : Fin m → ℝ} {x : TeichmullerSpace Y B.P}
    (hx : AnnularLocus (Γ := Γ) e v x) (i : Fin m) :
    v i ≤ cylinderHeight x (Γ.curve (e i)) false := by
  obtain ⟨a,ha,rfl,A,bd⟩ := hx
  exact (bd i).trans (A.mass_le ha i)

/-- Realize the required bounds by disjoint round annuli after changing
the marking, using just one annulus per supported class. -/
theorem locus_nonempty (hm : 0 < m) (v : Fin m → ℝ) (hv : ∀ i, 0 < v i) (T : ℝ) :
    ∃ x, AnnularLocus (Γ := Γ) e (fun i => T * v i) x := by
  classical
  have four := (Γ.essential (e ⟨0,hm⟩)).four_le B.sphere.some B.pcf
  obtain ⟨p,hp⟩ := (Set.ncard_pos B.pcf).mp (lt_of_lt_of_le (by decide : 0 < 4) four)
  obtain ⟨b,hb,D,info,sep⟩ := Initial.initial_system B.pcf hp (fun i => Γ.curve (e i))
    (fun i => Γ.essential (e i)) (fun i j ne => Γ.disjoint _ _ (e.injective.ne ne))
    (fun i => max 1 T * v i)
    (fun i => mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (hv i))
  let E : AnnularSystem B Γ e b :=
    { size := fun _ => 1
      cyl := fun i _ => D i
      core := fun i _ => (info i).2
      separate := by
        rintro ⟨i,t⟩ ⟨j,u⟩ ne
        have ij : i ≠ j := by
          intro e; subst j
          exact ne (by congr; exact Subsingleton.elim _ _)
        exact sep i j ij }
  refine ⟨TeichmullerSpace.mk (hb.marked B.P),b,hb,rfl,E,?_⟩
  intro i
  change T * v i ≤ ∑ _ : Fin 1, (D i).modulus
  rw [Fin.sum_univ_one,(info i).1]
  exact mul_le_mul_of_nonneg_right (le_max_right 1 T) (hv i).le

section Dynamics
local instance : MetricSpace (TeichmullerSpace Y B.P) := teichMetric B

private theorem height_pos (i : Fin m) (x : TeichmullerSpace Y B.P) :
    0 < cylinderHeight x (Γ.curve (e i)) false := by
  have hc := Γ.essential (e i)
  have hp : 3 ≤ B.P.ncard := le_trans (by decide) (hc.four_le B.sphere.some B.pcf)
  obtain ⟨h,hp',_,top⟩ := External.simple_cyclic_cover B.sphere B.pcf hp hc hc.1.some.symm x
  have eq : cylinderHeight x (Γ.curve (e i)) false = h := top.csSup_eq
  rwa [eq]

/-- The standard Teichmüller modulus bound on a bounded metric ball,
expressed via the cyclic height, not the maximal embedded modulus. -/
theorem height_bound (i : Fin m) (x y : TeichmullerSpace Y B.P) :
    cylinderHeight y (Γ.curve (e i)) false ≤
       Real.exp (2 * dist x y) * cylinderHeight x (Γ.curve (e i)) false := by
  let C := Γ.curve (e i)
  have hc := Γ.essential (e i)
  have hp : 3 ≤ B.P.ncard := le_trans (by decide) (hc.four_le B.sphere.some B.pcf)
  have p (z : TeichmullerSpace Y B.P) : 0 < cylinderHeight z C false := height_pos (Γ := Γ) e i z
  have logeq (z : TeichmullerSpace Y B.P) :
      logWeight z C = Real.log (cylinderHeight z C false) + Real.log 2 - Real.log Real.pi := by
    unfold logWeight geodesicLength
    rw [Real.log_div Real.pi_pos.ne' (mul_pos (by norm_num) (p z)).ne',
      Real.log_mul (by norm_num) (p z).ne']
    ring
  have bd := (abs_sub_le_iff.mp (proposition_7_2_simple B.sphere B.pcf hp hc y x)).1
  have bd' : logWeight y C - logWeight x C ≤ 2 * dist x y := calc
    _ ≤ 2 * extremalDistance y x := bd
    _ = _ := congrArg (fun t : ℝ => 2*t) ((teichMetric_dist B y x).symm.trans (dist_comm y x))
  rw [logeq,logeq] at bd'
  have h : Real.log (cylinderHeight y C false) ≤ 2 * dist x y + Real.log (cylinderHeight x C false) := by
    linarith
  have exp := Real.exp_le_exp.mpr h
  rw [Real.exp_add,Real.exp_log (p y),Real.exp_log (p x)] at exp
  exact exp

/-- Invariant large-modulus sets cannot meet the attracting basin of a
fixed point in the hyperbolic orbifold case (Hubbard 10.8.2–3). -/
theorem strict_of_fixed (hm : 0 < m) (v : Fin m → ℝ) (hv : ∀ i, 0 < v i)
    (r : ℝ) (grow : ∀ i, r * v i ≤ ∑ j, Γ.matrix (e i) (e j) * v j)
    (hyp : B.HyperbolicOrbifold) (x₀ : TeichmullerSpace Y B.P) (fix : IsFixedPt B.sigma x₀) :
    r < 1 := by
  by_contra! r1
  let i : Fin m := ⟨0,hm⟩
  let H := cylinderHeight x₀ (Γ.curve (e i)) false
  have hH : 0 < H := height_pos (Γ := Γ) e i x₀
  let T := (Real.exp 1 * H + 1) / v i
  have hpT : 0 < T := div_pos (by positivity) (hv i)
  let w (j : Fin m) := T * v j
  have wpos (j : Fin m) : 0 ≤ w j := mul_nonneg hpT.le (hv j).le
  have wgrow (j : Fin m) : r * w j ≤ ∑ k, Γ.matrix (e j) (e k) * w k := by
    calc
      r * w j = T * (r * v j) := by unfold w; ring
      _ ≤ T * (∑ k, Γ.matrix (e j) (e k) * v k) := mul_le_mul_of_nonneg_left (grow j) hpT.le
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by unfold w; ring
  obtain ⟨x,hx⟩ := locus_nonempty e hm v hv T
  have iter (k : ℕ) : AnnularLocus (Γ := Γ) e w (B.sigma^[k] x) := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [iterate_succ_apply']
      exact locus_invariant e r1 wpos wgrow _ ih
  have conv : Tendsto (fun k : ℕ => B.sigma^[k] x₀) atTop (𝓝 x₀) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun k => (fix.iterate k).eq.symm)
  have comp : CompactProjection B x₀ := (proposition_5_1 B hyp x₀).1.mp ⟨x₀,conv⟩
  obtain ⟨s,L,sp,s1,bd⟩ := geometric_pair B hyp x₀ comp x
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one sp.le s1).const_mul L
  rw [mul_zero] at lim
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
  have near : dist x₀ (B.sigma^[k] x) < 1/2 := by
    have h := bd k
    rw [(fix.iterate k).eq] at h
    exact h.trans_lt hk
  have upper := height_bound (Γ := Γ) e i x₀ (B.sigma^[k] x)
  have upper' : cylinderHeight (B.sigma^[k] x) (Γ.curve (e i)) false ≤ Real.exp 1 * H :=
    upper.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hH.le)
  have lower := locus_height e (iter k) i
  have ww : w i = Real.exp 1 * H + 1 := by
    unfold w T
    exact div_mul_cancel₀ _ (hv i).ne'
  rw [ww] at lower
  linarith

/-- The nonexpanding case also precludes an eigenvalue greater than one:
the same annular locus grows by powers of the eigenvalue while its
distance to the fixed point is bounded. -/
theorem weak_of_fixed (hm : 0 < m) (v : Fin m → ℝ) (hv : ∀ i, 0 < v i)
    (r : ℝ) (grow : ∀ i, r * v i ≤ ∑ j, Γ.matrix (e i) (e j) * v j)
    (x₀ : TeichmullerSpace Y B.P) (fix : IsFixedPt B.sigma x₀) :
    r ≤ 1 := by
  by_contra! r1
  let i : Fin m := ⟨0,hm⟩
  obtain ⟨x,hx⟩ := locus_nonempty e hm v hv 1
  have iter (k : ℕ) : AnnularLocus (Γ := Γ) e (fun j => r^k * v j) (B.sigma^[k] x) := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [iterate_succ_apply']
      have g (j : Fin m) : r * (r^k * v j) ≤ ∑ l, Γ.matrix (e j) (e l) * (r^k * v l) := by
        calc
          _ = r^k * (r * v j) := by ring
          _ ≤ r^k * (∑ l, Γ.matrix (e j) (e l) * v l) :=
            mul_le_mul_of_nonneg_left (grow j) (pow_nonneg (by linarith) _)
          _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      have h := locus_forward e g _ ih
      have eq : (fun j : Fin m => r^(k+1)*v j) = (fun j : Fin m => r*(r^k*v j)) := by
        funext j
        rw [pow_succ]; ring
      rw [eq]
      exact h
  have Hpos := height_pos (Γ := Γ) e i x₀
  let U := Real.exp (2*dist x₀ x) * cylinderHeight x₀ (Γ.curve (e i)) false
  have bd (k : ℕ) : cylinderHeight (B.sigma^[k] x) (Γ.curve (e i)) false ≤ U := by
    have lip := (sigma_nonexpanding B).iterate k
    have h := lip.dist_le_mul x₀ x
    rw [(fix.iterate k).eq] at h
    simp at h
    exact (height_bound (Γ := Γ) e i x₀ (B.sigma^[k] x)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) Hpos.le)
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt r1).eventually
    (eventually_gt_atTop (U / v i))).exists
  have low := locus_height e (iter k) i
  exact (not_lt_of_ge (low.trans (bd k))) ((div_lt_iff₀ (hv i)).mp hk)


/-- Full eigenvalue criterion at a fixed point, in the form of Hubbard
Volume II, Theorem 10.8.2. -/
theorem theorem_10_8_2 (x₀ : TeichmullerSpace Y B.P) (fix : IsFixedPt B.sigma x₀) :
    Γ.radius ≤ 1 ∧ (B.HyperbolicOrbifold → Γ.radius < 1) := by
  obtain ⟨r,m,e,v,eq,hm,hv,grow⟩ := Strebel.support_vector Γ
  have le := weak_of_fixed e hm v hv r grow x₀ fix
  have lt (hyp : B.HyperbolicOrbifold) := strict_of_fixed e hm v hv r grow hyp x₀ fix
  rw [← eq]
  exact ⟨ENNReal.coe_le_one_iff.mpr (NNReal.coe_le_coe.mp le),
    fun hyp => ENNReal.coe_lt_one_iff.mpr (NNReal.coe_lt_coe.mp (lt hyp))⟩

end Dynamics
end DouadyHubbard.Section108
