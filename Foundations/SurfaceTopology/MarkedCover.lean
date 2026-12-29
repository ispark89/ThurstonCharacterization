/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Nonexpansion
public import Foundations.TeichmullerSpaces.Intermediate
public import Foundations.TeichmullerSpaces.Iterate
public import Foundations.TeichmullerSpaces.ConnectedTeich

@[expose] public section
/-! # Monodromy and marked pullback

The labels in a punctured fiber and the permutations of the sheets lie in
finite sets. Equality of their codes produces a lift fixing the prescribed
labels. Its action intertwines pullbacks on the marked quotient. -/

open Surface Thurston Set Function Filter Topology
open scoped Manifold Thurston.Sphere
noncomputable section
open scoped OnePoint

/-! ## Two slit charts and extension over the omitted points

Move all labels in a plane chart to the real axis. The domains obtained
by cutting the plane along either the upwards or the downwards rays are
contractible. Number the sheets on both domains from the same fiber over
the leftmost overlap component. Each further vertical strip contributes
one permutation. The resulting transport extends over the finite exceptional
set by compactness and connectedness of the punctured neighborhoods.
The marking code is computed by comparison to one representative per tuple
of permutations. This also works for the empty marked set. -/

namespace Surface.MarkedCover
variable {S : Type} [TopologicalSpace S]

/-- Send a finite set in a plane chart to the real line. -/
theorem straighten {K : Set ℂ} (fin : K.Finite) :
    ∃ e : ℂ ≃ₜ ℂ, ∀ z ∈ K, (e z).im = 0 := by
  induction K, fin using Set.Finite.induction_on with
  | empty => exact ⟨Homeomorph.refl _,by simp⟩
  | @insert z K hz fin ih =>
    obtain ⟨e,he⟩ := ih
    let A := e '' K
    have fA : A.Finite := fin.image _
    obtain ⟨x,hx⟩ := (fA.image Complex.re).exists_notMem
    have hz' : e z ∈ univ \ A := ⟨trivial,mt e.injective.mem_set_image.mp hz⟩
    have hx' : (x : ℂ) ∈ univ \ A := ⟨trivial,fun h => hx ⟨_,h,Complex.ofReal_re _⟩⟩
    obtain ⟨u,fix,eq⟩ := Jordan.move_point (isOpen_univ.sdiff fA.isClosed)
      (Jordan.delete_finite isOpen_univ isPreconnected_univ fA) hz' hx'
    refine ⟨e.trans u,?_⟩
    rintro w (rfl|hw)
    · rw [Homeomorph.trans_apply,eq,Complex.ofReal_im]
    · rw [Homeomorph.trans_apply,fix _ (fun h => h.2 (mem_image_of_mem e hw)),he w hw]

/-- Delete half-lines of slope infinity from the points with abscissae in M. -/
def slit (M : Set ℝ) (c : ℝ) : Set ℂ := {z | z.re ∉ M ∨ 0 < c * z.im}

theorem slit_open {M : Set ℝ} (fin : M.Finite) (c : ℝ) : IsOpen (slit M c) :=
  (fin.isClosed.isOpen_compl.preimage Complex.continuous_re).union
    (isOpen_lt (continuous_const (y := (0:ℝ))) ((continuous_const (y := c)).mul Complex.continuous_im))

theorem mcont {X : Type} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x => Complex.mk (a x) (b x)) := by
  have eq : (fun x => Complex.mk (a x) (b x)) =
      (fun x => (a x : ℂ) + (b x : ℂ) * Complex.I) :=
    funext fun x => (Complex.re_add_im (Complex.mk (a x) (b x))).symm
  rw [eq]
  exact (Complex.continuous_ofReal.comp ha).add
    ((Complex.continuous_ofReal.comp hb).mul continuous_const)

theorem slit_contract (M : Set ℝ) (c : ℝ) (hc : c ≠ 0) :
    ContractibleSpace (slit M c) := by
  let U := slit M c
  have top (x : ℝ) : Complex.mk x c ∈ U := Or.inr (mul_self_pos.mpr hc)
  let endpt : U := ⟨_,top 0⟩
  let flat : ContinuousMap U U := ⟨fun z => ⟨_,top z.val.re⟩,
    (mcont (Complex.continuous_re.comp continuous_subtypeVal) continuous_const).subtype_mk _⟩
  have stay (t : unitInterval) (z : U) :
      Complex.mk z.val.re ((1-(t:ℝ))*z.val.im + (t:ℝ)*c) ∈ U := by
    rcases z.property with h|h
    · exact Or.inl h
    · right
      change 0 < c * ((1-(t:ℝ))*z.val.im + (t:ℝ)*c)
      rcases eq_or_ne (t:ℝ) 0 with hz|hz
      · simpa [hz] using h
      have u := mul_nonneg (sub_nonneg.mpr t.property.2) h.le
      have v := mul_pos (lt_of_le_of_ne t.property.1 hz.symm) (mul_self_pos.mpr hc)
      linarith
  let h1 : (ContinuousMap.id U).Homotopy flat := {
    toFun := fun p => ⟨_,stay p.1 p.2⟩
    continuous_toFun := (mcont (by fun_prop) (by fun_prop)).subtype_mk _
    map_zero_left := fun z => Subtype.ext (by
      change Complex.mk z.val.re ((1-((0:unitInterval):ℝ))*z.val.im + ((0:unitInterval):ℝ)*c) = z.val
      simp)
    map_one_left := fun z => Subtype.ext (by
      change Complex.mk z.val.re ((1-((1:unitInterval):ℝ))*z.val.im + ((1:unitInterval):ℝ)*c) = Complex.mk z.val.re c
      simp) }
  let h2 : flat.Homotopy (ContinuousMap.const _ endpt) := {
    toFun := fun p => ⟨_,top ((1-(p.1:ℝ))*p.2.val.re)⟩
    continuous_toFun := (mcont (by fun_prop) continuous_const).subtype_mk _
    map_zero_left := fun z => Subtype.ext (by
      change Complex.mk ((1-((0:unitInterval):ℝ))*z.val.re) c = Complex.mk z.val.re c
      simp)
    map_one_left := fun z => Subtype.ext (by
      change Complex.mk ((1-((1:unitInterval):ℝ))*z.val.re) c = Complex.mk 0 c
      simp) }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨_,⟨h1.trans h2⟩⟩

def rankAt (M : Set ℝ) (z : ℂ) := (M ∩ Iio z.re).ncard

theorem overlap {M : Set ℝ} (z : ℂ) :
    z ∈ slit M 1 ∩ slit M (-1) ↔ z.re ∉ M := by
  change (_ ∨ 0 < (1:ℝ)*z.im) ∧ (_ ∨ 0 < (-1:ℝ)*z.im) ↔ _
  constructor
  · rintro ⟨h,k⟩ hz
    linarith [h.resolve_left (not_not.mpr hz), k.resolve_left (not_not.mpr hz)]
  exact fun h => ⟨Or.inl h,Or.inl h⟩

theorem strip_between {M : Set ℝ} (fin : M.Finite) {x y : ℂ}
    (eq : rankAt M x = rankAt M y) (le : x.re ≤ y.re) :
    ∀ z : ℂ, x.re ≤ z.re → z.re < y.re → z.re ∉ M := by
  intro z h k hz
  apply (ne_of_lt (show rankAt M x < rankAt M y from ?_)) eq
  refine Set.ncard_lt_ncard ⟨inter_subset_inter_right _ (Iio_subset_Iio le),?_⟩ (fin.inter_of_left _)
  intro rev
  exact h.not_gt (rev (show z.re ∈ M ∩ Iio y.re from ⟨hz,k⟩)).2

theorem overlap_conn {M : Set ℝ} (fin : M.Finite) {x y : ℂ}
    (hx : x ∈ slit M 1 ∩ slit M (-1)) (hy : y ∈ slit M 1 ∩ slit M (-1))
    (eq : rankAt M x = rankAt M y) :
    ∃ B : Set ℂ, IsPreconnected B ∧ x ∈ B ∧ y ∈ B ∧ B ⊆ slit M 1 ∩ slit M (-1) := by
  have step (x y : ℂ) (hy : y.re ∉ M) (eq : rankAt M x = rankAt M y) (le : x.re ≤ y.re) :
      ∀ z ∈ segment ℝ x y, z.re ∉ M := by
    rintro _ ⟨a,b,ha,hb,h,rfl⟩
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have lo : x.re ≤ a*x.re + b*y.re := by linarith [congrArg (fun t => t*x.re) h,mul_le_mul_of_nonneg_left le hb]
    have hi : a*x.re + b*y.re ≤ y.re := by linarith [congrArg (fun t => t*y.re) h,mul_le_mul_of_nonneg_left le ha]
    rcases hi.eq_or_lt with e|e
    · rwa [e]
    · exact strip_between fin eq le (Complex.mk (a*x.re+b*y.re) 0) lo e
  refine ⟨segment ℝ x y,(convex_segment x y).isPreconnected,left_mem_segment _ _ _,
    right_mem_segment _ _ _,fun z hz => (overlap _).mpr ?_⟩
  rcases le_total x.re y.re with h|h
  · exact step x y ((overlap _).mp hy) eq h z hz
  · rw [segment_symm] at hz
    exact step y x ((overlap _).mp hx) eq.symm h z hz

theorem start {M : Set ℝ} (fin : M.Finite) :
    ∃ z, z ∈ slit M 1 ∩ slit M (-1) ∧ rankAt M z = 0 := by
  obtain ⟨b,hb⟩ := fin.bddBelow
  let z := Complex.mk (b-1) 0
  have outside : z.re ∉ M := fun h => (show ¬ b ≤ b-1 by linarith) (hb h)
  refine ⟨z,(overlap _).mpr outside,?_⟩
  have e : M ∩ Iio z.re = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    (show ¬ x < b-1 by linarith [show b ≤ x from hb hx.1]) hx.2
  rw [rankAt,e,ncard_empty]

/-- A plane coordinate omitting one point. All labels in the chart are real. -/
theorem cuts {P : Set S} (sphere : Nonempty (S ≃ₜ OnePoint ℂ)) (fin : P.Finite) :
    ∃ (φ : ℂ → S) (M : Set ℝ) (B : Set S),
      IsOpenEmbedding φ ∧ M.Finite ∧ M.ncard ≤ P.ncard ∧ B.Finite ∧
      (∀ z ∈ slit M 1 ∪ slit M (-1), φ z ∉ P) ∧
      ∀ x ∉ B, ∃ z ∈ slit M 1 ∪ slit M (-1), φ z = x := by
  obtain ⟨e⟩ := sphere
  let f := fun x : ℂ => e.symm (x : OnePoint ℂ)
  have emb : IsOpenEmbedding f := e.symm.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have fK := fin.preimage emb.injective.injOn
  obtain ⟨u,hu⟩ := straighten fK
  let φ := f ∘ u.symm
  have hem : IsOpenEmbedding φ := emb.comp u.symm.isOpenEmbedding
  let M := Complex.re '' (φ ⁻¹' P)
  have small := fin.preimage hem.injective.injOn
  refine ⟨φ,M,insert (e.symm ∞) P,hem,small.image _,
    (ncard_image_le small).trans (ncard_le_ncard_of_injOn φ (fun _ h => h) hem.injective.injOn fin),
    fin.insert _,?_,?_⟩
  · intro z hz h
    have hz' : z.re ∈ M := mem_image_of_mem Complex.re h
    have zero : z.im = 0 := by simpa using hu (u.symm z) h
    rcases hz with h|h <;> linarith [h.resolve_left (not_not.mpr hz')]
  intro x hx
  have ne : e x ≠ ∞ := fun h => hx (Or.inl (e.eq_symm_apply.mpr h))
  obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp ne
  have eq : φ (u w) = x := by
    change e.symm (u.symm (u w) : OnePoint ℂ) = x
    rw [u.symm_apply_apply,hw,e.symm_apply_apply]
  refine ⟨u w,?_,eq⟩
  by_cases h : (u w).re ∈ M
  · obtain ⟨v,hv,ev⟩ := h
    have zero : v.im = 0 := by simpa using hu (u.symm v) hv
    rcases lt_trichotomy (u w).im 0 with lo|e|hi
    · exact Or.inr (Or.inr (by linarith))
    · have same : v = u w := Complex.ext ev (zero.trans e.symm)
      exact (hx (Or.inr (by rw [←eq,←same];exact hv))).elim
    · exact Or.inl (Or.inr (by linarith))
  exact Or.inl (Or.inl h)

def site (M : Set ℝ) (b : Bool) := slit M (if b then 1 else -1)

theorem in_open {M : Set ℝ} (fin : M.Finite) (b : Bool) : IsOpen (site M b) :=
  slit_open fin _

theorem site_sub (M : Set ℝ) (b : Bool) : site M b ⊆ slit M 1 ∪ slit M (-1) := by
  cases b
  · exact subset_union_right
  · exact subset_union_left

variable {f g : S → S} {φ : ℂ → S} {M : Set ℝ} {d : ℕ} {P : Set S}

/-- Number the sheets of a covering in two slit charts. The numbers agree
in the leftmost strip. -/
structure System (f : S → S) (φ : ℂ → S) (M : Set ℝ) (d : ℕ) where
  sheet : Bool → Fin d → ℂ → S
  cont : ∀ b i, ContinuousOn (sheet b i) (site M b)
  proj : ∀ b i z, z ∈ site M b → f (sheet b i z) = φ z
  unique : ∀ b z, z ∈ site M b → Injective (fun i => sheet b i z)
  full : ∀ b z, z ∈ site M b → ∀ x, f x = φ z → ∃ i, sheet b i z = x
  base : ∃ z, z ∈ slit M 1 ∩ slit M (-1) ∧ rankAt M z = 0 ∧ ∀ i, sheet true i z = sheet false i z

theorem system_exists (cov : IsCoveringMapOn f Pᶜ) (finite : ∀ x, (f ⁻¹' {x}).Finite)
    (fib : ∀ x ∉ P, (f ⁻¹' {x}).ncard = d)
    (co : Continuous φ) (fin : M.Finite) (avoid : ∀ z ∈ slit M 1 ∪ slit M (-1), φ z ∉ P) :
    Nonempty (System f φ M d) := by
  classical
  obtain ⟨t,ht,zero⟩ := start fin
  have atSite (b : Bool) : t ∈ site M b := by cases b; exact ht.2; exact ht.1
  have safe (b : Bool) (z : ℂ) (hz : z ∈ site M b) : φ z ∉ P :=
    avoid z (site_sub _ _ hz)
  let := (finite (φ t)).fintype
  let e : Fin d ≃ ↥(f ⁻¹' {φ t}) := (Fintype.equivFinOfCardEq
    ((fintypeCard_eq_ncard _).trans (fib _ (safe _ _ (atSite true))))).symm
  have lift (b : Bool) (i : Fin d) : ∃ a : ℂ → S, ContinuousOn a (site M b) ∧
      (∀ z ∈ site M b, f (a z) = φ z) ∧ a t = (e i).val := by
    let U := site M b
    let : ContractibleSpace U := slit_contract _ _ (by split <;> norm_num)
    let : LocallyPathConnectedSpace U := (in_open fin _).locallyPathConnectedSpace
    let u : ContinuousMap U S := ⟨_,co.continuousOn.domRestrict⟩
    obtain ⟨v,⟨st,pr⟩,_⟩ := cov.existsUnique_continuousMap_lifts u
      (a₀:=⟨t,atSite b⟩) (e₀:=(e i).val) (e i).property (fun z => safe b z z.property)
    let a (z : ℂ) := if hz : z ∈ U then v ⟨z,hz⟩ else (e i).val
    have val (z : ℂ) (hz : z ∈ U) : a z = v ⟨z,hz⟩ := dite_eq_left hz
    exact ⟨a, continuousOn_iff_continuous_domRestrict.mpr
      (v.continuous.congr fun z => (val _ z.property).symm),
      fun z hz => (congrArg f (val z hz)).trans (congrFun pr ⟨z,hz⟩),
      (val t (atSite b)).trans st⟩
  choose A ct pr orig using lift
  have inj (b) (z) (hz : z ∈ site M b) : Injective (fun i => A b i z) := by
    intro i j eq
    let U := site M b
    let : ContractibleSpace U := slit_contract _ _ (by split <;> norm_num)
    let : LocallyPathConnectedSpace U := (in_open fin _).locallyPathConnectedSpace
    let u : ContinuousMap U S := ⟨_,co.continuousOn.domRestrict⟩
    obtain ⟨_,_,uniq⟩ := cov.existsUnique_continuousMap_lifts u
      (a₀:=⟨z,hz⟩) (e₀:=A b j z) (pr b j z hz) (fun z => safe b z z.property)
    have hi := uniq ⟨_,(ct b i).domRestrict⟩ ⟨eq,funext fun z => pr b i z z.property⟩
    have hj := uniq ⟨_,(ct b j).domRestrict⟩ ⟨rfl,funext fun z => pr b j z z.property⟩
    apply e.injective
    apply Subtype.ext
    rw [←orig b i,←orig b j]
    exact DFunLike.congr_fun (hi.trans hj.symm) ⟨_,atSite b⟩
  refine ⟨A,ct,pr,inj,?_,t,ht,zero,fun i => (orig true i).trans (orig false i).symm⟩
  intro b z hz x hx
  let := (finite (φ z)).fintype
  let g : Fin d → ↥(f ⁻¹' {φ z}) := fun i => ⟨A b i z, pr b i z hz⟩
  have bij : Bijective g := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => inj b z hz (congrArg Subtype.val h),
      (Fintype.card_fin _).trans (((fintypeCard_eq_ncard _).trans (fib _ (safe b z hz))).symm)⟩
  obtain ⟨i,hi⟩ := bij.2 ⟨x,hx⟩
  exact ⟨i,congrArg Subtype.val hi⟩

namespace System

theorem trans_perm (A : System f φ M d) (z : ℂ) (hz : z ∈ slit M 1 ∩ slit M (-1)) :
    ∃ σ : Equiv.Perm (Fin d), ∀ i, A.sheet true i z = A.sheet false (σ i) z := by
  choose h eq using fun i => A.full false z hz.2 (A.sheet true i z) (A.proj true i z hz.1)
  have bij : Bijective h := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j he => A.unique true z hz.1 ((eq i).symm.trans
      ((congrArg (fun k => A.sheet false k z) he).trans (eq j))),rfl⟩
  exact ⟨Equiv.ofBijective h bij,fun i => (eq i).symm⟩

theorem across (A : System f φ M d) (fin : M.Finite)
    (cov : IsCoveringMapOn f Pᶜ) (avoid : ∀ z ∈ slit M 1 ∪ slit M (-1), φ z ∉ P)
    {x y : ℂ} (hx : x ∈ slit M 1 ∩ slit M (-1)) (hy : y ∈ slit M 1 ∩ slit M (-1))
    (eq : rankAt M x = rankAt M y) {i j : Fin d}
    (atx : A.sheet true i x = A.sheet false j x) :
    A.sheet true i y = A.sheet false j y := by
  obtain ⟨B,hB,xB,yB,sub⟩ := overlap_conn fin hx hy eq
  let D := f ⁻¹' Pᶜ
  have lift (b) (k : Fin d) : ∃ l : ℂ → D, ContinuousOn l B ∧
      ∀ z ∈ B, (l z).val = A.sheet b k z := by
    classical
    have hz (z) (m : z ∈ B) : z ∈ site M b := by cases b; exact (sub m).2; exact (sub m).1
    have mem (z) (m : z ∈ B) : A.sheet b k z ∈ D := by
      change f _ ∉ P
      rw [A.proj b k z (hz z m)]
      exact avoid _ (Or.inl (sub m).1)
    let l (z) : D := if m : z ∈ B then ⟨_, mem z m⟩ else ⟨_, mem x xB⟩
    have val (z) (m : z ∈ B) : (l z).val = A.sheet b k z := by simp [l,m]
    exact ⟨l, IsInducing.subtypeVal.continuousOn_iff.mpr
      (((A.cont b k).mono (fun _ h => hz _ h)).congr (fun _ h => val _ h)),val⟩
  obtain ⟨l,cL,eL⟩ := lift true i
  obtain ⟨r,cR,eR⟩ := lift false j
  have h : EqOn (Pᶜ.restrictPreimage f ∘ l) (Pᶜ.restrictPreimage f ∘ r) B := by
    intro z hz
    apply Subtype.ext
    change f (l z).val = f (r z).val
    rw [eL z hz,eR z hz,A.proj true i z (sub hz).1,A.proj false j z (sub hz).2]
  have hy' := (cov.isCoveringMap_restrictPreimage _).eqOn_of_comp_eqOn hB cL cR h xB
    (Subtype.ext ((eL x xB).trans (atx.trans (eR x xB).symm))) yB
  rw [←eL y yB,←eR y yB,hy']

/-- The leftmost overlap has identity transition. Each other overlap
contributes at most one permutation, indexed by its rank minus one. -/
theorem codes (A : System f φ M d) (fin : M.Finite) {n : ℕ} (le : M.ncard ≤ n)
    (cov : IsCoveringMapOn f Pᶜ) (avoid : ∀ z ∈ slit M 1 ∪ slit M (-1), φ z ∉ P) :
    ∃ code : Fin n → Equiv.Perm (Fin d), ∀ z ∈ slit M 1 ∩ slit M (-1), ∀ i j,
      A.sheet true i z = A.sheet false j z ↔
        (∀ _ : rankAt M z = 0, i = j) ∧
        ∀ k : Fin n, rankAt M z = k.val + 1 → code k i = j := by
  classical
  have assign (k : Fin n) : ∃ σ : Equiv.Perm (Fin d), ∀ z ∈ slit M 1 ∩ slit M (-1),
      rankAt M z = k.val + 1 → ∀ i, A.sheet true i z = A.sheet false (σ i) z := by
    by_cases h : ∃ x ∈ slit M 1 ∩ slit M (-1), rankAt M x = k.val + 1
    · obtain ⟨x,hx,rx⟩ := h
      obtain ⟨σ,hσ⟩ := A.trans_perm x hx
      exact ⟨σ,fun z hz rz i => A.across fin cov avoid hx hz (rx.trans rz.symm) (hσ i)⟩
    · exact ⟨1,fun z hz rz => (h ⟨z,hz,rz⟩).elim⟩
  choose code good using assign
  obtain ⟨t,ht,zero,st⟩ := A.base
  refine ⟨code,?_⟩
  intro z hz i j
  have baseCase (rz : rankAt M z = 0) : A.sheet true i z = A.sheet false i z :=
    A.across fin cov avoid ht hz (zero.trans rz.symm) (st i)
  constructor
  · intro he
    exact ⟨fun rz => A.unique false z hz.2 ((baseCase rz).symm.trans he),
      fun k rk => A.unique false z hz.2 ((good k z hz rk i).symm.trans he)⟩
  · rintro ⟨h0,h1⟩
    by_cases e : rankAt M z = 0
    · rw [←h0 e]; exact baseCase e
    have lim : rankAt M z ≤ n := (ncard_inter_le_ncard_left _ _ fin).trans le
    let k : Fin n := ⟨rankAt M z - 1, by omega⟩
    have rk : rankAt M z = k.val + 1 := by unfold k; simp only; omega
    rw [←h1 k rk]
    exact good k z hz rk i

/-- Equality of all transition permutations identifies the two sheet systems. -/
def Agree (A : System f φ M d) (B : System g φ M d) : Prop :=
  ∀ b c z, z ∈ site M b → z ∈ site M c → ∀ i j,
    A.sheet b i z = A.sheet c j z ↔ B.sheet b i z = B.sheet c j z

theorem agree_of_overlap (A : System f φ M d) (B : System g φ M d)
    (h : ∀ z ∈ slit M 1 ∩ slit M (-1), ∀ i j,
      A.sheet true i z = A.sheet false j z ↔ B.sheet true i z = B.sheet false j z) :
    Agree A B := by
  intro b c z hz hz' i j
  by_cases e : b = c
  · subst c
    exact (A.unique b z hz).eq_iff.trans (B.unique b z hz).eq_iff.symm
  cases b <;> cases c
  · exact (e rfl).elim
  · rw [eq_comm, @eq_comm _ (B.sheet false i z)]
    exact h z ⟨hz',hz⟩ j i
  · exact h z ⟨hz,hz'⟩ i j
  · exact (e rfl).elim

def Transport (A : System f φ M d) (B : System g φ M d) (u : S → S) : Prop :=
  ∀ b i z, z ∈ site M b → u (A.sheet b i z) = B.sheet b i z

theorem glue {A : System f φ M d} {B : System g φ M d}
    (emb : IsOpenEmbedding φ) (h : Agree A B) : ∃ u, Transport A B u := by
  classical
  have chooseOne (x : S) : ∃ y, ∀ b i z, z ∈ site M b →
      A.sheet b i z = x → B.sheet b i z = y := by
    by_cases m : ∃ b i z, z ∈ site M b ∧ A.sheet b i z = x
    · obtain ⟨b,i,z,hz,rfl⟩ := m
      refine ⟨B.sheet b i z,?_⟩
      intro c j w hw e
      have eq := emb.injective ((A.proj c j w hw).symm.trans
        ((congrArg f e).trans (A.proj b i z hz)))
      subst w
      exact (h c b z hw hz j i).mp e
    · exact ⟨x,fun b i z hz e => (m ⟨b,i,z,hz,e⟩).elim⟩
  choose u hu using chooseOne
  exact ⟨u,fun b i z hz => (hu _ b i z hz rfl).symm⟩

theorem represented (A : System f φ M d) {x : S}
    (mem : ∃ z ∈ slit M 1 ∪ slit M (-1), φ z = f x) :
    ∃ b i z, z ∈ site M b ∧ A.sheet b i z = x := by
  obtain ⟨z,hz,eq⟩ := mem
  rcases hz with h|h
  · obtain ⟨i,hi⟩ := A.full true z h x eq.symm
    exact ⟨true,i,z,h,hi⟩
  · obtain ⟨i,hi⟩ := A.full false z h x eq.symm
    exact ⟨false,i,z,h,hi⟩

theorem on_sheet {A : System f φ M d} {B : System g φ M d} {u : S → S}
    (emb : IsOpenEmbedding φ) (fin : M.Finite)
    (cov : IsCoveringMapOn f Pᶜ) (avoid : ∀ z ∈ slit M 1 ∪ slit M (-1), φ z ∉ P)
    (transport : Transport A B u) (b : Bool) (i : Fin d) (z : ℂ) (hz : z ∈ site M b) :
    ContinuousAt u (A.sheet b i z) := by
  let x := A.sheet b i z
  have mem : f x ∉ P := by
    rw [show f x = φ z from A.proj b i z hz]
    exact avoid _ (site_sub M b hz)
  obtain ⟨e,ex,ef⟩ := cov.isLocalHomeomorphOn x mem
  let ψ := emb.toOpenPartialHomeomorph φ
  let h := ψ.symm ∘ f
  have eq : f x = φ z := A.proj b i z hz
  have ps : f x ∈ ψ.target := by rw [eq]; exact ψ.map_source (show z ∈ ψ.source from trivial)
  have hc : ContinuousAt h x :=
    (ψ.continuousAt_symm ps).comp (show ContinuousAt f x by rw [ef]; exact e.continuousAt ex)
  have xz : h x = z := by
    change ψ.symm (f x) = z
    rw [eq]
    exact emb.toOpenPartialHomeomorph_left_inv φ
  have hx : h x ∈ site M b := by rwa [xz]
  have ca := ((A.cont b i).continuousAt ((in_open fin b).mem_nhds hx)).comp hc
  have cb := ((B.cont b i).continuousAt ((in_open fin b).mem_nhds hx)).comp hc
  change ContinuousAt u x
  apply cb.congr
  have cax : (A.sheet b i ∘ h) x ∈ e.source := by rw [comp_apply,xz];exact ex
  have cf : ContinuousAt f x := by rw [ef]; exact e.continuousAt ex
  filter_upwards [ca.tendsto (e.open_source.mem_nhds cax),e.open_source.mem_nhds ex,
    hc.tendsto ((in_open fin b).mem_nhds hx),cf.tendsto (ψ.open_target.mem_nhds ps)] with y hy ey dy py
  have same : A.sheet b i (h y) = y := by
    apply e.injOn hy ey
    rw [←ef,comp_apply,A.proj b i _ dy]
    exact ψ.right_inv py
  exact (transport b i _ dy).symm.trans (congrArg u same)

end System

variable [T2Space S] [ChartedSpace Plane S]

theorem dense_off {A : Set S} (fin : A.Finite) : Dense Aᶜ := by
  intro x
  let a := Orientation.center (chartAt Plane x) x
  have ax : x ∈ a.source := ⟨⟨mem_chart_source _ _,trivial⟩,trivial⟩
  have at' := a.map_source ax
  have ht : Tendsto a.symm (𝓝[≠] a x) (𝓝[≠] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [a.left_inv ax] using (a.continuousAt_symm at').tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({a x} : Set ℂ)ᶜ))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (a.open_target.mem_nhds at')]
      with w hw h
    exact fun eq => hw ((a.right_inv h).symm.trans (congrArg a eq))
  have away : (A \ {x})ᶜ ∈ 𝓝 x := fin.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  have : (𝓝[≠] x).NeBot := ht.neBot
  apply mem_closure_iff_nhdsWithin_neBot.mpr
  refine neBot_of_le (show 𝓝[≠] x ≤ 𝓝[Aᶜ] x from nhdsWithin_le_of_mem ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds away] with z hz out
  exact fun m => out ⟨m,hz⟩

omit [T2Space S] in
/-- Intersect a neighborhood with the complement of a finite set, retaining
a relatively open connected neighborhood of the associated end. -/
theorem connected_near {A U : Set S} (fin : A.Finite) {x : S} (h : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝[Aᶜ] x, V ⊆ U ∩ Aᶜ ∧ IsPreconnected V := by
  let a := Orientation.center (chartAt Plane x) x
  have ax : x ∈ a.source := ⟨⟨mem_chart_source _ _,trivial⟩,trivial⟩
  have at' := a.map_source ax
  have mem : a.target ∩ a.symm ⁻¹' U ∈ 𝓝 (a x) :=
    inter_mem (a.open_target.mem_nhds at')
      ((a.continuousAt_symm at').tendsto (by rwa [a.left_inv ax]))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp mem
  let D := Metric.ball (a x) r
  have into : D ⊆ a.target := sub.trans inter_subset_left
  let E := A ∩ a.source
  have A' := (fin.inter_of_left a.source).image a
  have conn : IsPreconnected (D \ (a '' E)) :=
    Jordan.delete_finite Metric.isOpen_ball (convex_ball _ _).isPreconnected A'
  let V := a.symm '' (D \ (a '' E))
  have touch : V ∈ 𝓝[Aᶜ] x := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (a.open_source.mem_nhds ax),
      nhdsWithin_le_nhds ((a.continuousAt ax).tendsto
        (Metric.ball_mem_nhds (a x) hr))] with z hz az m
    refine ⟨a z,⟨m,?_⟩,a.left_inv az⟩
    rintro ⟨y,⟨hy,ay⟩,eq⟩
    exact hz ((a.injOn ay az eq) ▸ hy)
  refine ⟨V,touch,?_,conn.image _ (a.symm.continuousOn.mono (sdiff_subset.trans into))⟩
  rintro _ ⟨w,⟨hw,nw⟩,rfl⟩
  exact ⟨(sub hw).2,fun bad => nw ⟨_,⟨bad,a.map_target (into hw)⟩,a.right_inv (into hw)⟩⟩

variable [CompactSpace S]

/-- A lift outside finitely many points extends continuously. The image of a
connected end cannot accumulate at two points of the finite fiber. -/
theorem extend_lift {A : Set S} (fin : A.Finite)
    (cf : Continuous f) (cg : Continuous g) (fg : ∀ x, (g ⁻¹' {x}).Finite)
    (u : S → S) (cu : ContinuousOn u Aᶜ) (comm : ∀ z ∈ Aᶜ, g (u z) = f z) :
    ∃ U : S → S, Continuous U ∧ EqOn U u Aᶜ ∧ ∀ z, g (U z) = f z := by
  have dense := dense_off fin
  have limits (x : S) : ∃ y, Tendsto u (𝓝[Aᶜ] x) (𝓝 y) := by
    let L := 𝓝[Aᶜ] x
    have : L.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense x)
    obtain ⟨y,_,cl⟩ := isCompact_univ.exists_mapClusterPt
      (f:=L) (u:=u) (le_principal_iff.mpr univ_mem)
    refine ⟨y,tendsto_def.mpr ?_⟩
    intro W hW
    have diff : (g ⁻¹' {f x} \ {y})ᶜ ∈ 𝓝 y :=
      (fg _).sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨C,hy,hc,sub⟩ := exists_mem_nhds_isClosed_subset (inter_mem hW diff)
    have cover : g ⁻¹' {f x} ⊆ interior C ∪ Cᶜ := by
      intro z hz
      by_cases m : z ∈ C
      · have zy : z = y := by
          by_contra ne
          exact (sub m).2 ⟨hz,ne⟩
        exact Or.inl (zy.symm ▸ mem_interior_iff_mem_nhds.mpr hy)
      exact Or.inr m
    have near : (g '' (interior C ∪ Cᶜ)ᶜ)ᶜ ∈ 𝓝 (f x) := by
      apply (cg.isClosedMap _ (isOpen_interior.union hc.isOpen_compl).isClosed_compl).isOpen_compl.mem_nhds
      rintro ⟨z,hz,he⟩
      exact hz (cover he)
    obtain ⟨V,hV,sm,conn⟩ := connected_near fin (cf.continuousAt.tendsto near)
    have inside : u '' V ⊆ interior C ∪ Cᶜ := by
      rintro _ ⟨z,hz,rfl⟩
      by_contra bad
      exact (sm hz).1 ⟨_,bad,comm z (sm hz).2⟩
    obtain ⟨z,hz,uz⟩ := ((mapClusterPt_iff_frequently.mp cl _ (interior_mem_nhds.mpr hy)).and_eventually
      (show ∀ᶠ t in L, t ∈ V from hV)).exists
    have all := (conn.image u (cu.mono (sm.trans inter_subset_right))).subset_left_of_subset_union
      isOpen_interior hc.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
      inside ⟨_,mem_image_of_mem _ uz,hz⟩
    exact mem_of_superset hV fun z hz => (sub (interior_subset (all (mem_image_of_mem _ hz)))).1
  let u' := Aᶜ.domRestrict u
  let U := dense.extend u'
  have eq : EqOn U u Aᶜ := fun x hx => dense.extend_eq cu.domRestrict ⟨x,hx⟩
  have cU : Continuous U := by
    apply dense.continuous_extend
    intro x
    obtain ⟨y,h⟩ := limits x
    exact ⟨y,h.comp (show Tendsto (↑) (comap ((↑) : ↥(Aᶜ) → S) (𝓝 x)) (𝓝[Aᶜ] x)
      from (map_comap_setCoe_val (𝓝 x) Aᶜ).le)⟩
  have he : g ∘ U = f :=
    (show DenseRange ((↑) : ↥(Aᶜ) → S) from denseRange_subtypeVal.mpr dense).equalizer
      (cg.comp cU) cf (funext fun z => (congrArg g (eq z.property)).trans (comm z z.property))
  exact ⟨U,cU,eq,congrFun he⟩

theorem System.transport_ext {A : System f φ M d} {B : System g φ M d}
    (emb : IsOpenEmbedding φ) (fin : M.Finite)
    (cov : IsCoveringMapOn f Pᶜ) (avoid : ∀ z ∈ slit M 1 ∪ slit M (-1), φ z ∉ P)
    {E : Set S} (miss : E.Finite)
    (covers : ∀ x ∉ E, ∃ z ∈ slit M 1 ∪ slit M (-1), φ z = x)
    (cf : Continuous f) (cg : Continuous g)
    (ff : ∀ x, (f ⁻¹' {x}).Finite) (fg : ∀ x, (g ⁻¹' {x}).Finite)
    (h : A.Agree B) :
    ∃ U : S → S, Continuous U ∧ (∀ x, g (U x) = f x) ∧
      ∀ b i z, z ∈ site M b → φ z ∉ E → U (A.sheet b i z) = B.sheet b i z := by
  obtain ⟨u,hu⟩ := System.glue emb h
  have cu : ContinuousOn u (f ⁻¹' E)ᶜ := by
    intro x hx
    obtain ⟨b,i,z,hz,rfl⟩ := A.represented (covers _ hx)
    exact (System.on_sheet emb fin cov avoid hu b i z hz).continuousWithinAt
  have comm (x) (hx : x ∈ (f ⁻¹' E)ᶜ) : g (u x) = f x := by
    obtain ⟨b,i,z,hz,rfl⟩ := A.represented (covers _ hx)
    rw [hu b i z hz,A.proj b i z hz,B.proj b i z hz]
  obtain ⟨U,cU,eq,hU⟩ := extend_lift (miss.preimage' fun x _ => ff x) cf cg fg u cu comm
  refine ⟨U,cU,hU,fun b i z hz ne => (eq ?_).trans (hu b i z hz)⟩
  change f (A.sheet b i z) ∉ E
  rwa [A.proj b i z hz]

theorem System.complete_match {A : System f φ M d} {B : System g φ M d}
    (emb : IsOpenEmbedding φ) (fin : M.Finite)
    (cov : IsCoveringMapOn f Pᶜ) (cov' : IsCoveringMapOn g Pᶜ)
    (avoid : ∀ z ∈ slit M 1 ∪ slit M (-1), φ z ∉ P)
    {E : Set S} (miss : E.Finite)
    (covers : ∀ x ∉ E, ∃ z ∈ slit M 1 ∪ slit M (-1), φ z = x)
    (cf : Continuous f) (cg : Continuous g)
    (ff : ∀ x, (f ⁻¹' {x}).Finite) (fg : ∀ x, (g ⁻¹' {x}).Finite)
    (h : A.Agree B) :
    ∃ U : S ≃ₜ S, ∀ x, f x = g (U x) := by
  obtain ⟨u,cu,comm,hu⟩ := System.transport_ext emb fin cov avoid miss covers cf cg ff fg h
  have h' : B.Agree A := fun b c z hz hz' i j => (h b c z hz hz' i j).symm
  obtain ⟨v,cv,_,hv⟩ := System.transport_ext emb fin cov' avoid miss covers cg cf fg ff h'
  have inv {f g : S → S} (A : System f φ M d) (B : System g φ M d)
      (ff : ∀ x, (f ⁻¹' {x}).Finite)
      (u v : S → S) (cu : Continuous u) (cv : Continuous v)
      (hu : ∀ b i z, z ∈ site M b → φ z ∉ E → u (A.sheet b i z) = B.sheet b i z)
      (hv : ∀ b i z, z ∈ site M b → φ z ∉ E → v (B.sheet b i z) = A.sheet b i z) :
      LeftInverse v u := by
    have dn : Dense (f ⁻¹' E)ᶜ := dense_off (miss.preimage' fun x _ => ff x)
    have vu : v ∘ u = id := by
      refine (show DenseRange ((↑) : ↥((f ⁻¹' E)ᶜ) → S) from denseRange_subtypeVal.mpr dn).equalizer
        (cv.comp cu) continuous_id ?_
      funext x
      have hx : f x ∉ E := x.property
      obtain ⟨b,i,z,hz,eq⟩ := A.represented (covers _ hx)
      have ne : φ z ∉ E := by rwa [←A.proj b i z hz,eq]
      change v (u x) = x.val
      rw [←eq,hu b i z hz ne,hv b i z hz ne]
    exact congrFun vu
  exact ⟨⟨⟨u,v,inv A B ff u v cu cv hu hv,inv B A fg v u cv cu hv hu⟩,cu,cv⟩,
    fun x => (comm x).symm⟩

/-- The number of distinct points over a branch value is bounded by the
degree over an ordinary value. -/
theorem card_bound (branch : ∀ x, ∃ n, PowerModel f x n) (fin : P.Finite)
    (fib : ∀ x ∉ P, (f ⁻¹' {x}).ncard = d) (y : S) : (f ⁻¹' {y}).ncard ≤ d := by
  classical
  by_cases hy : y ∈ P
  · choose e h using branch
    have : (𝓝[Pᶜ] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense_off fin y)
    have ne : 𝓝[Pᶜ] y ≤ 𝓝[≠] y := nhdsWithin_mono _ (compl_subset_compl.mpr (singleton_subset_iff.mpr hy))
    obtain ⟨z,eq,hz⟩ := (((PowerModel.nearby_card h y).filter_mono ne).and
      (show ∀ᶠ z in 𝓝[Pᶜ] y, z ∉ P from self_mem_nhdsWithin)).exists
    rw [←fib z hz,eq]
    unfold PowerModel.sheetCount
    rw [ncard_eq_toFinset_card _ (PowerModel.finite_fiber h y)]
    calc
      _ = ∑ _x ∈ (PowerModel.finite_fiber h y).toFinset, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun x _ => (h x).1
  · exact (fib _ hy).le

omit [T2Space S] [CompactSpace S] in
/-- Positive lifts of orientation-preserving base changes. At regular
points adapt the two source coordinates to one common target coordinate.
A punctured neighborhood consists of regular points, so the orientation
extends to every branch point. -/
theorem positive_lift {f : S → S} (branch : ∀ x, ∃ n, PowerModel f x n) (a b : S ≃ₜ S)
    (pa : Positive a) (comm : ∀ z, a (f z) = f (b z)) : Positive b := by
  choose e model using branch
  intro u hu v hv x ux vx
  let c := u.trans frame.symm.toHomeomorph.toOpenPartialHomeomorph
  let d := b.toOpenPartialHomeomorph.trans
    (v.trans frame.symm.toHomeomorph.toOpenPartialHomeomorph)
  have cx : x ∈ c.source := ⟨ux,trivial⟩
  have dx : x ∈ d.source := ⟨trivial,vx,trivial⟩
  apply SameOrientation.fill (a := c) (b := d) cx dx
  have tb : Tendsto b (𝓝[≠] x) (𝓝[≠] (b x)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨b.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun eq => hz (b.injective eq)
  filter_upwards [PowerModel.eventually_degree_one model x,
    tb.eventually (PowerModel.eventually_degree_one model (b x)),
    nhdsWithin_le_nhds (c.open_source.mem_nhds cx),
    nhdsWithin_le_nhds (d.open_source.mem_nhds dx)] with y ey eb cy dy
  have reg : PowerModel f y 1 := ey ▸ model y
  have reg' : PowerModel f (b y) 1 := eb ▸ model (b y)
  obtain ⟨_,i,j,hi,hj,iy,jy,_,jzero,h⟩ := reg'
  obtain ⟨k,ky,hk,adapt⟩ := adaptPower reg _ (pa.pull j hj)
    ⟨trivial,show a (f y) ∈ j.source by rwa [comm]⟩
    (by change j (a (f y)) = 0; rwa [comm])
  have eq : k =ᶠ[𝓝 y] i ∘ b := by
    filter_upwards [k.open_source.mem_nhds ky,b.continuous.continuousAt.eventually h]
      with z kz hz
    have t : j (a (f z)) = (k z)^1 := (adapt z kz).2
    rw [comm, hz.2.2, pow_one, pow_one] at t
    exact t.symm
  have left := (orientedChart_iff _).mp hk u hu y cy.1 ky
  have right := (orientedChart_iff _).mp hi v hv (b y) dy.2.1 iy
  exact (left.congr .rfl eq).trans
    (right.symm.chart b.toOpenPartialHomeomorph (q := y) trivial rfl)

/-- Classification of total covers with the same fixed base labels. -/
theorem classify (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : P.Finite) (cont : Continuous f)
    (cov : IsCoveringMapOn f Pᶜ) (fib : ∀ x ∉ P, (f ⁻¹' {x}).ncard = d)
    (finite : ∀ x, (f ⁻¹' {x}).Finite) :
    ∃ code : PureMark P → Fin P.ncard → Equiv.Perm (Fin d),
      ∀ a c, code a = code c → ∃ b : S ≃ₜ S, ∀ z, a.a (f z) = c.a (f (b z)) := by
  classical
  obtain ⟨φ,M,E,emb,mfin,lim,miss,avoid,covers⟩ := cuts sphere fin
  let p (a : PureMark P) := a.a ∘ f
  have inv (a : PureMark P) (x : S) : a.a.symm x ∉ P ↔ x ∉ P := by
    constructor
    · exact fun ne h => ne ((a.a.symm_apply_eq.mpr (a.fixes x h).symm).symm ▸ h)
    · intro ne h
      have e := (a.fixes _ h).symm.trans (a.a.apply_symm_apply x)
      exact ne (e ▸ h)
  have cov' (a : PureMark P) : IsCoveringMapOn (p a) Pᶜ := by
    have eq : a.a.symm ⁻¹' Pᶜ = Pᶜ := Set.ext fun x => inv a x
    exact eq ▸ cov.homeomorph_comp a.a
  have pre (a : PureMark P) (x : S) : p a ⁻¹' {x} = f ⁻¹' {a.a.symm x} :=
    Set.ext fun _ => (a.a.eq_symm_apply).symm
  have finite' (a : PureMark P) (x : S) : (p a ⁻¹' {x}).Finite := by rw [pre];exact finite _
  have fib' (a : PureMark P) (x : S) (hx : x ∉ P) : (p a ⁻¹' {x}).ncard = d := by
    rw [pre];exact fib _ ((inv a x).mpr hx)
  let A (a : PureMark P) := (system_exists (cov' a) (finite' a) (fib' a) emb.continuous mfin avoid).some
  choose code ok using fun a => (A a).codes mfin lim (cov' a) avoid
  refine ⟨code,?_⟩
  intro a c he
  have h : (A a).Agree (A c) := by
    apply System.agree_of_overlap
    intro z hz i j
    rw [ok a z hz i j,ok c z hz i j,he]
  exact System.complete_match emb mfin (cov' a) (cov' c) avoid miss covers
    (a.a.continuous.comp cont) (c.a.continuous.comp cont) (finite' a) (finite' c) h

/-- Number every branch fiber using a subset of the ordinary sheet numbers. -/
theorem label_fiber {X : Type} (s : Set X) (fin : s.Finite) (le : s.ncard ≤ d) :
    Nonempty (s ↪ Fin d) := by
  let := fin.fintype
  let e : s ≃ Fin s.ncard := Fintype.equivFinOfCardEq (fintypeCard_eq_ncard _)
  exact ⟨⟨fun x => ⟨(e x).val,(e x).isLt.trans_le le⟩,
    fun _ _ h => e.injective (Fin.ext (congrArg (fun x : Fin d => x.val) h))⟩⟩

theorem marked (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : P.Finite) (cont : Continuous f)
    (cov : IsCoveringMapOn f Pᶜ) (fib : ∀ x ∉ P, (f ⁻¹' {x}).ncard = d)
    (finite : ∀ x, (f ⁻¹' {x}).Finite) (marks : MapsTo f P P)
    (branch : ∀ x, ∃ n, PowerModel f x n) :
    ∃ code : PureMark P → (Fin P.ncard → Equiv.Perm (Fin d)) × (Fin P.ncard → Fin d),
      ∀ a c, code a = code c → ∃ b : PureMark P, ∀ z, c.a (f z) = a.a (f (b.a z)) := by
  classical
  obtain ⟨tag,h⟩ := classify sphere fin cont cov fib finite
  have chooseRep (t : Set.range tag) : ∃ r, tag r = t.val := t.property
  choose rep hr using chooseRep
  let r (a : PureMark P) := rep ⟨tag a,mem_range_self _⟩
  choose u hu using fun a => h a (r a) (hr ⟨tag a,mem_range_self _⟩).symm
  have value (a : PureMark P) (x : P) : u a x ∈ f ⁻¹' {f x} := by
    apply (r a).a.injective
    rw [←hu a,a.fixes _ (marks x.property),(r a).fixes _ (marks x.property)]
  let := fin.fintype
  let e : Fin P.ncard ≃ P := (Fintype.equivFinOfCardEq (fintypeCard_eq_ncard _)).symm
  let v (x : P) := (label_fiber _ (finite (f x)) (card_bound branch fin fib (f x))).some
  let mark (a : PureMark P) (i : Fin P.ncard) := v (e i) ⟨u a (e i),value a (e i)⟩
  refine ⟨fun a => (tag a,mark a),?_⟩
  intro a c eq
  have he : tag a = tag c := congrArg Prod.fst eq
  have same : r a = r c := congrArg rep (Subtype.ext he)
  let b := (u c).trans (u a).symm
  have comm (z : S) : c.a (f z) = a.a (f (b z)) := by
    rw [hu c z,hu a (b z),same]
    simp [b]
  have pos : Positive b := by
    exact positive_lift branch (c.a.trans a.a.symm) b (c.pos.trans a.pos.symm)
      (fun z => a.a.symm_apply_eq.mpr (comm z))
  refine ⟨⟨b,pos,?_⟩,comm⟩
  intro x hx
  obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
  have hl : mark a i = mark c i := congrFun (congrArg Prod.snd eq) i
  have uv : u a (e i) = u c (e i) := congrArg Subtype.val ((v (e i)).injective hl)
  rw [hi] at uv
  exact (u a).symm_apply_eq.mpr uv.symm

end Surface.MarkedCover

open scoped OnePoint
namespace Surface
variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]

/-- Classification of finite branched covers under pure changes of
marking. At most one permutation is recorded per target label. A second
tuple records the chosen preimage of each prescribed source label. -/
theorem External.marked_monodromy {P : Set S} (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : P.Finite) (f : S → S) (d : ℕ) (_pos : 0 < d) (cont : Continuous f)
    (cov : IsCoveringMapOn f Pᶜ) (fib : ∀ x ∉ P, (f ⁻¹' {x}).ncard = d)
    (finite : ∀ x, (f ⁻¹' {x}).Finite) (marks : MapsTo f P P)
    (branch : ∀ x, ∃ n, PowerModel f x n) :
    ∃ code : PureMark P → (Fin P.ncard → Equiv.Perm (Fin d)) × (Fin P.ncard → Fin d),
      ∀ a c, code a = code c → ∃ b : PureMark P, ∀ z, c.a (f z) = a.a (f (b.a z)) := by
  let : T2Space S := sphere.some.symm.t2Space
  let : CompactSpace S := sphere.some.symm.compactSpace
  exact MarkedCover.marked sphere fin cont cov fib finite marks branch

end Surface


end
