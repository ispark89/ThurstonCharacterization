/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinDisk
@[expose] public section
open HyperbolicSurface.Representatives Surface.Annulus Surface.Disk
open Set Function Topology Surface Thurston Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]

/-- Collapse each of two disjoint compact subsets separately. -/
structure CapPair (X : Type) [TopologicalSpace X] where
  L : Set X
  R : Set X
  lc : IsCompact L
  rc : IsCompact R
  dis : Disjoint L R

namespace CapPair
variable (A : CapPair X)
def rel : Setoid X where
  r x y := x = y ∨ (x ∈ A.L ∧ y ∈ A.L) ∨ (x ∈ A.R ∧ y ∈ A.R)
  iseqv := by
    refine ⟨fun x => Or.inl rfl,?_,?_⟩
    · rintro x y (rfl|h|h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
    · rintro x y z (rfl|h|h) k
      · exact k
      · rcases k with rfl|a|a
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inl ⟨h.1,a.2⟩)
        · exact (disjoint_left.mp A.dis h.2 a.1).elim
      · rcases k with rfl|a|a
        · exact Or.inr (Or.inr h)
        · exact (disjoint_left.mp A.dis a.1 h.2).elim
        · exact Or.inr (Or.inr ⟨h.1,a.2⟩)

abbrev Space := Quotient A.rel
abbrev q : X → A.Space := Quotient.mk A.rel
theorem eq (x y : X) : A.q x = A.q y ↔
    x = y ∨ (x ∈ A.L ∧ y ∈ A.L) ∨ (x ∈ A.R ∧ y ∈ A.R) :=
  ⟨Quotient.exact,Quotient.sound (s:=A.rel)⟩
theorem fiber (x : X) : IsCompact (A.q ⁻¹' {A.q x}) := by
  by_cases l : x ∈ A.L
  · have e : A.q ⁻¹' {A.q x} = A.L := by
      ext y
      rw [mem_preimage,mem_singleton_iff,A.eq]
      exact ⟨by rintro (rfl|h|h); exact l; exact h.1; exact (disjoint_left.mp A.dis l h.2).elim,
        fun h => Or.inr (Or.inl ⟨h,l⟩)⟩
    rw [e]; exact A.lc
  by_cases r : x ∈ A.R
  · have e : A.q ⁻¹' {A.q x} = A.R := by
      ext y; simp only [mem_preimage,mem_singleton_iff,A.eq,l,r]
      aesop
    rw [e]; exact A.rc
  have e : A.q ⁻¹' {A.q x} = {x} := by
    ext y; simp only [mem_preimage,mem_singleton_iff,A.eq,l,r]; simp
  rw [e]; exact isCompact_singleton

theorem closed [T2Space X] : IsClosedMap A.q := by
  classical
  intro K hK
  apply (isClosed_coinduced (f:=A.q) (s:=A.q '' K)).mpr
  have e : A.q ⁻¹' (A.q '' K) = K ∪
      (if (K ∩ A.L).Nonempty then A.L else ∅) ∪
      (if (K ∩ A.R).Nonempty then A.R else ∅) := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      rcases (A.eq _ _).mp he with rfl|a|a
      · exact Or.inl (Or.inl hy)
      · exact Or.inl (Or.inr (by rw [ite_eq_left (show (K ∩ A.L).Nonempty from ⟨_,hy,a.1⟩)]; exact a.2))
      · exact Or.inr (by rw [ite_eq_left (show (K ∩ A.R).Nonempty from ⟨_,hy,a.1⟩)]; exact a.2)
    · rintro ((h|h)|h)
      · exact ⟨x,h,rfl⟩
      · split at h
        · rename_i k; obtain ⟨y,hy,l⟩ := k
          exact ⟨y,hy,(A.eq _ _).mpr (Or.inr (Or.inl ⟨l,h⟩))⟩
        · exact h.elim
      · split at h
        · rename_i k; obtain ⟨y,hy,r⟩ := k
          exact ⟨y,hy,(A.eq _ _).mpr (Or.inr (Or.inr ⟨r,h⟩))⟩
        · exact h.elim
  rw [e]
  exact (hK.union (by split; exact A.lc.isClosed; exact isClosed_empty)).union
    (by split; exact A.rc.isClosed; exact isClosed_empty)

theorem hausdorff [T2Space X] : T2Space A.Space := by
  apply (t2Space_iff _).mpr
  intro x y ne
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  have dis : Disjoint (A.q ⁻¹' {A.q x}) (A.q ⁻¹' {A.q y}) :=
    disjoint_left.mpr (fun _ h k => ne (Eq.trans (Eq.symm h) k))
  obtain ⟨U,V,ou,ov,ux,vy,uv⟩ := SeparatedNhds.of_isCompact_isCompact (A.fiber x) (A.fiber y) dis
  refine ⟨(A.q '' Uᶜ)ᶜ,(A.q '' Vᶜ)ᶜ,(A.closed _ ou.isClosed_compl).isOpen_compl,
    (A.closed _ ov.isClosed_compl).isOpen_compl,?_,?_,?_⟩
  · rintro ⟨z,h,e⟩; exact h (ux e)
  · rintro ⟨z,h,e⟩; exact h (vy e)
  · apply disjoint_left.mpr
    intro z h k
    obtain ⟨z,rfl⟩ := Quotient.exists_rep z
    exact disjoint_left.mp uv (show z ∈ U by by_contra a; exact h ⟨z,a,rfl⟩)
      (by by_contra b; exact k ⟨z,b,rfl⟩)
end CapPair

def mid : I := ⟨1/2,by norm_num,by norm_num⟩

/-- A closed subcollar with the second curve entirely outside it. -/
structure Cut (S : Type) [TopologicalSpace S] where
  b : C(Circle × I,S)
  inj : Injective b

namespace Cut
variable (D : Cut S)
def level (t : I) := range (fun z : Circle => D.b (z,t))
def extSet := (range D.b)ᶜ ∪ D.level 0 ∪ D.level 1

theorem at_end (z : Circle) (t : I) : D.b (z,t) ∈ D.extSet ↔ t = 0 ∨ t = 1 := by
  constructor
  · rintro ((n|⟨w,h⟩)|⟨w,h⟩)
    · exact (n (mem_range_self _)).elim
    · exact Or.inl (congrArg Prod.snd (D.inj h).symm)
    · exact Or.inr (congrArg Prod.snd (D.inj h).symm)
  · rintro (rfl|rfl)
    · exact Or.inl (Or.inr ⟨_,rfl⟩)
    · exact Or.inr ⟨_,rfl⟩

theorem closed_level [T2Space S] (t : I) : IsClosed (D.level t) :=
  (isCompact_range (D.b.continuous.comp (continuous_id.prodMk continuous_const))).isClosed

theorem closed_ext [T2Space S] [ChartedSpace Plane S] : IsClosed D.extSet := by
  have eq : D.extSet = (interior (range D.b))ᶜ ∪ D.level 0 ∪ D.level 1 := by
    apply Subset.antisymm
    · exact union_subset_union (union_subset_union (compl_subset_compl.mpr interior_subset)
        Subset.rfl) Subset.rfl
    rintro x ((h|h)|h)
    · by_cases hx : x ∈ range D.b
      · obtain ⟨⟨z,t⟩,rfl⟩ := hx
        apply (D.at_end z t).mpr
        by_contra! bad
        have u : 0 < t.val := lt_of_le_of_ne t.property.1 (fun e => bad.1 (Subtype.ext e.symm))
        have v : t.val < 1 := lt_of_le_of_ne t.property.2 (fun e => bad.2 (Subtype.ext e))
        exact h (surface_annulus_inner (D.b.continuous.isClosedEmbedding D.inj).isEmbedding.toHomeomorph
          z t u v)
      · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rw [eq]
  exact (isOpen_interior.isClosed_compl.union (D.closed_level 0)).union (D.closed_level 1)

def edge (i : Bool) (z : Circle) : D.extSet :=
  ⟨D.b (z,if i then 1 else 0), (D.at_end _ _).mpr (by cases i <;> simp)⟩

theorem edge_cont (i : Bool) : Continuous (D.edge i) :=
  (D.b.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _

def caps : CapPair D.extSet where
  L := range (D.edge false)
  R := range (D.edge true)
  lc := isCompact_range (D.edge_cont _)
  rc := isCompact_range (D.edge_cont _)
  dis := by
    apply disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,e⟩
    have h : D.b (b,1) = D.b (a,0) := congrArg Subtype.val e
    exact one_ne_zero (show (1:I) = 0 from congrArg Prod.snd (D.inj h))

abbrev cap (i : Bool) := D.caps.q (D.edge i 1)
theorem cap_eq (i : Bool) (z : Circle) : D.caps.q (D.edge i z) = D.cap i := by
  apply (D.caps.eq _ _).mpr
  cases i
  · exact Or.inr (Or.inl ⟨mem_range_self _,mem_range_self _⟩)
  · exact Or.inr (Or.inr ⟨mem_range_self _,mem_range_self _⟩)

theorem distinct : D.cap false ≠ D.cap true := by
  intro h
  have a : D.edge false 1 ∈ D.caps.L := mem_range_self _
  have b : D.edge true 1 ∈ D.caps.R := mem_range_self _
  rcases (D.caps.eq _ _).mp h with e|l|r
  · exact disjoint_left.mp D.caps.dis (e ▸ a) b
  · exact disjoint_left.mp D.caps.dis l.2 b
  · exact disjoint_left.mp D.caps.dis a r.1

theorem exists_avoiding [T2Space S] {A B : Set S} (bc : Bicollar A)
    (cl : IsClosed B) (dis : Disjoint A B) :
    ∃ D : Cut S, D.level mid = A ∧ Disjoint (range D.b) B := by
  obtain ⟨g,gi,g0⟩ := bc
  obtain ⟨U,V,_,op,un,v,sub⟩ := generalized_tube_lemma
    (isCompact_univ (X:=Circle)) (isCompact_singleton (x:=(0:ℝ)))
    (cl.isOpen_compl.preimage g.continuous)
    (by rintro ⟨z,t⟩ ⟨_,ht⟩; change t = 0 at ht; subst t
        exact disjoint_left.mp dis (show g (z,0) ∈ A by rw [← g0]; exact mem_range_self _))
  obtain ⟨δ,pos,small⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (v (mem_singleton _)))
  let r := fun t : I => (t.val-1/2)*δ
  have cr : Continuous r := by unfold r; fun_prop
  let b : C(Circle × I,S) :=
    ⟨fun x => g (x.1,r x.2),g.continuous.comp (continuous_fst.prodMk (cr.comp continuous_snd))⟩
  have ib : Injective b := by
    intro x y h
    have eq : (x.1,r x.2) = (y.1,r y.2) := gi h
    exact Prod.ext (by have a := congrArg Prod.fst eq; exact a) (Subtype.ext (sub_left_inj.mp
      (mul_right_cancel₀ pos.ne' (show r x.2 = r y.2 from congrArg Prod.snd eq))))
  refine ⟨⟨b,ib⟩,?_,?_⟩
  · change range (fun z => g (z,r mid)) = A
    rw [show r mid = 0 by simp [r,mid]]; exact g0
  · apply disjoint_left.mpr
    rintro _ ⟨⟨z,t⟩,rfl⟩
    have h : r t ∈ V := by
      apply small
      rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
      unfold r
      constructor <;> nlinarith [t.property.1,t.property.2]
    exact sub (show (z,r t) ∈ U ×ˢ V from ⟨un (mem_univ _),h⟩)

/-- Glue along the two boundary circles. The closed sum is a quotient
map, so the proof also applies to noncompact surfaces. -/
theorem glue [T2Space S] [ChartedSpace Plane S]
    (q : C(D.extSet,X)) (w : C(I,X))
    (l : ∀ z, q (D.edge false z) = w 0) (r : ∀ z, q (D.edge true z) = w 1) :
    ∃ F : C(S,X), (∀ x : D.extSet, F x = q x) ∧ ∀ z t, F (D.b (z,t)) = w t := by
  let π : C(D.extSet ⊕ (Circle × I),S) :=
    ⟨Sum.elim Subtype.val D.b,continuous_subtypeVal.sumElim D.b.continuous⟩
  have onto : Surjective π := by
    intro x
    by_cases h : x ∈ range D.b
    · obtain ⟨y,rfl⟩ := h; exact ⟨Sum.inr y,rfl⟩
    · exact ⟨Sum.inl ⟨x,Or.inl (Or.inl h)⟩,rfl⟩
  have qm : IsQuotientMap π :=
    (D.closed_ext.isClosedMap_subtypeVal.sumElim D.b.continuous.isClosedMap).isQuotientMap
      π.continuous onto
  let g : C(D.extSet ⊕ (Circle × I),X) :=
    ⟨Sum.elim q (w ∘ Prod.snd),q.continuous.sumElim (w.continuous.comp continuous_snd)⟩
  have agree (x : D.extSet) (z : Circle) (t : I) (e : x.val = D.b (z,t)) : q x = w t := by
    rcases (D.at_end z t).mp (e ▸ x.property) with h|h
    · subst t; rw [show x = D.edge false z from Subtype.ext e]; exact l z
    · subst t; rw [show x = D.edge true z from Subtype.ext e]; exact r z
  have fac : FactorsThrough g π := by
    rintro (x|⟨z,t⟩) (y|⟨a,b⟩) e
    · exact congrArg q (Subtype.ext e)
    · exact agree x a b e
    · exact (agree y z t e.symm).symm
    · exact congrArg w (congrArg Prod.snd (D.inj e))
  have eq := qm.lift_comp g fac
  exact ⟨qm.lift g fac,fun x => congrArg (fun k => k (Sum.inl x)) eq,
    fun z t => congrArg (fun k => k (Sum.inr (z,t))) eq⟩

/-- On the selected part of the exterior, keep the quotient map.
Collapse the remaining clopen part to the first pole. -/
theorem collapse [T2Space S] [ChartedSpace Plane S]
    (U : Set D.extSet) (cl : IsClopen U)
    (left : ∀ z, D.edge false z ∈ U)
    (right : (∀ z, D.edge true z ∉ U) ∨
      ((∀ z, D.edge true z ∈ U) ∧ Joined (D.cap false) (D.cap true))) :
    ∃ F : C(S,D.caps.Space), (∀ x ∈ U, F x.val = D.caps.q x) ∧
      ∃ c, ∀ y ∈ D.level mid, F y = c := by
  classical
  let q : C(D.extSet,D.caps.Space) :=
    ⟨fun x => if x ∈ U then D.caps.q x else D.cap false,
      Continuous.if (by rw [show {x | x ∈ U} = U from rfl,cl.frontier_eq]; simp)
        continuous_quotient_mk' continuous_const⟩
  have keep (x : D.extSet) (h : x ∈ U) : q x = D.caps.q x := ite_eq_left h
  have paths : ∃ w : C(I,D.caps.Space), (∀ z, q (D.edge false z) = w 0) ∧
      (∀ z, q (D.edge true z) = w 1) := by
    rcases right with h|⟨h,⟨w⟩⟩
    · exact ⟨⟨fun _ => D.cap false,continuous_const⟩,
        fun z => (keep _ (left z)).trans (D.cap_eq _ _),fun z => ite_eq_right (h z)⟩
    · exact ⟨⟨w,w.continuous⟩,fun z => ((keep _ (left z)).trans (D.cap_eq _ _)).trans w.source.symm,
        fun z => ((keep _ (h z)).trans (D.cap_eq _ _)).trans w.target.symm⟩
  obtain ⟨w,l,r⟩ := paths
  obtain ⟨F,h,k⟩ := D.glue q w l r
  exact ⟨F,fun x hx => (h x).trans (keep x hx),w mid,by rintro _ ⟨z,rfl⟩; exact k z mid⟩

theorem keep_inj {B : Set S} (out : Disjoint (range D.b) B)
    (F : C(S,D.caps.Space)) (keep : ∀ x : D.extSet, x.val ∈ B → F x.val = D.caps.q x) :
    InjOn F B := by
  intro x hx y hy e
  let lift (z : S) (h : z ∈ B) : D.extSet :=
    ⟨z,Or.inl (Or.inl (fun k => disjoint_left.mp out k h))⟩
  have q := (keep (lift x hx) hx).symm.trans (e.trans (keep (lift y hy) hy))
  have avoid (i : Bool) (z : Circle) (a : D.edge i z = lift x hx) : False := by
    exact disjoint_left.mp out ⟨(z,if i then 1 else 0),congrArg Subtype.val a⟩ hx
  rcases (D.caps.eq _ _).mp q with h|h|h
  · exact congrArg Subtype.val h
  · obtain ⟨z,hz⟩ := h.1; exact (avoid false z hz).elim
  · obtain ⟨z,hz⟩ := h.1; exact (avoid true z hz).elim

/-- The exterior lift of a curve disjoint from the chosen collar. -/
def liftOff {g : ℝ → S} (out : Disjoint (range D.b) (range g)) (t : ℝ) : D.extSet :=
  ⟨g t,Or.inl (Or.inl (fun h => disjoint_left.mp out h (mem_range_self _)))⟩
abbrev beta {g : ℝ → S} (out : Disjoint (range D.b) (range g)) :=
  D.caps.q ∘ D.liftOff out

theorem unique_off {x y : D.extSet} (h : D.caps.q y = D.caps.q x)
    (out : x.val ∉ range D.b) : y = x := by
  have n (i : Bool) (z : Circle) (e : D.edge i z = x) : False :=
    out ⟨_,congrArg Subtype.val e⟩
  rcases (D.caps.eq _ _).mp h with e|a|a
  · exact e
  · obtain ⟨z,e⟩ := a.2; exact (n false z e).elim
  · obtain ⟨z,e⟩ := a.2; exact (n true z e).elim

theorem off_simple {g : ℝ → S} (hg : Simple g) (out : Disjoint (range D.b) (range g)) :
    Simple (D.beta out) := by
  have c : Continuous (D.liftOff out) := hg.cont.subtype_mk _
  refine ⟨continuous_quotient_mk'.comp c,fun t => congrArg D.caps.q (Subtype.ext (hg.period t)),?_⟩
  intro s t h
  have e : D.liftOff out s = D.liftOff out t :=
    D.unique_off h (fun k => disjoint_left.mp out k (mem_range_self t))
  exact hg.inj s t (congrArg Subtype.val e)

/-- Both the separating and nonseparating cases use the component of
the second curve. Outside this component retract to its base point. -/
theorem component_map [T2Space S] [ChartedSpace Plane S]
    {g : ℝ → S} (hg : Simple g) (out : Disjoint (range D.b) (range g))
    (op : IsClopen (pathComponent (D.beta out 0))) :
    let Y := pathComponent (D.beta out 0)
    ∃ F : C(S,Y), (∀ t, (F (g t)).val = D.beta out t) ∧
      ∃ c, ∀ y ∈ D.level mid, F y = c := by
  classical
  intro Y
  have pc : PathConnectedSpace Y := isPathConnected_iff_pathConnectedSpace.mp
    isPathConnected_pathComponent
  let y₀ : Y := ⟨_,mem_pathComponent_self _⟩
  let r (y : D.caps.Space) : Y := if h : y ∈ Y then ⟨y,h⟩ else y₀
  have cr : Continuous r := by
    apply continuous_def.mpr
    intro U u
    obtain ⟨V,v,e⟩ := isOpen_induced_iff.mp u
    by_cases h : y₀ ∈ U
    · have eq : r ⁻¹' U = V ∪ Yᶜ := by
        ext x
        by_cases k : x ∈ Y
        · simp [r,k,← e]
        · simp [r,k,h]
      rw [eq]; exact v.union op.1.isOpen_compl
    · have eq : r ⁻¹' U = V ∩ Y := by
        ext x
        by_cases k : x ∈ Y
        · simp [r,k,← e]
        · simp [r,k,h]
      rw [eq]; exact v.inter op.2
  let w := PathConnectedSpace.somePath (r (D.cap false)) (r (D.cap true))
  obtain ⟨F,keep,gl⟩ := D.glue
    (⟨r ∘ D.caps.q,cr.comp continuous_quotient_mk'⟩ : C(D.extSet,Y)) ⟨w,w.continuous⟩
    (fun z => (congrArg r (D.cap_eq false z)).trans w.source.symm)
    (fun z => (congrArg r (D.cap_eq true z)).trans w.target.symm)
  refine ⟨F,?_,w mid,by rintro _ ⟨z,rfl⟩; exact gl z mid⟩
  intro t
  have h : D.beta out t ∈ Y := (show Joined (0:ℝ) t from ⟨PathConnectedSpace.somePath _ _⟩).map
    (D.off_simple hg out).cont
  change (F (D.liftOff out t).val).val = _
  rw [keep]; change (r (D.beta out t)).val = _
  unfold r; rw [dite_eq_left h]

theorem component_disk [T2Space S] [ChartedSpace Plane S]
    {f g : ℝ → S} (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (level : D.level mid = range f) (out : Disjoint (range D.b) (range g))
    (op : IsClopen (pathComponent (D.beta out 0)))
    {p : ℂ → pathComponent (D.beta out 0)} (cov : IsCoveringMap p) (onto : Surjective p) :
    BoundsDisk (range (D.beta out)) := by
  have : T2Space D.caps.Space := D.caps.hausdorff
  obtain ⟨F,keep,c,kill⟩ := D.component_map hg out op
  have k (t : ℝ) : F (f t) = c := kill _ (by rw [level]; exact mem_range_self _)
  have inj : InjOn F (range g) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
    have q := (keep s).symm.trans ((congrArg Subtype.val e).trans (keep t))
    have a : D.liftOff out s = D.liftOff out t :=
      D.unique_off q (fun h => disjoint_left.mp out h (mem_range_self t))
    exact congrArg Subtype.val a
  obtain ⟨b,bi,bd⟩ := capped_disk hf hg free F k inj cov onto
  refine ⟨⟨Subtype.val ∘ b,continuous_subtypeVal.comp b.continuous⟩,Subtype.val_injective.comp bi,?_⟩
  change (Subtype.val ∘ b) '' _ = _
  rw [image_comp,bd,← range_comp,← range_comp]
  exact congrArg range (funext keep)

/-- Continuous uncollapse of any family avoiding both cap points. -/
theorem uncap [T2Space S] {X : Type} [TopologicalSpace X] (k : C(X,D.caps.Space))
    (avoid : ∀ i, D.cap i ∉ range k) :
    ∃ a : C(X,D.extSet), (∀ z, D.caps.q (a z) = k z) ∧
      ∀ z x, D.caps.q x = k z → x = a z := by
  have ex (z : X) : ∃ x, D.caps.q x = k z := Quotient.exists_rep _
  choose a ha using ex
  have uniq (z : X) (x : D.extSet) (e : D.caps.q x = k z) : x = a z := by
    have no (i : Bool) (t : Circle) (h : D.edge i t = x) : False :=
      avoid i ⟨z,e.symm.trans ((congrArg D.caps.q h.symm).trans (D.cap_eq i t))⟩
    rcases (D.caps.eq _ _).mp (e.trans (ha z).symm) with h|h|h
    · exact h
    · obtain ⟨t,ht⟩ := h.1; exact (no false t ht).elim
    · obtain ⟨t,ht⟩ := h.1; exact (no true t ht).elim
  refine ⟨⟨a,?_⟩,ha,uniq⟩
  apply continuous_iff_isClosed.mpr
  intro K hK
  have eq : a ⁻¹' K = k ⁻¹' (D.caps.q '' K) := by
    ext z
    constructor
    · exact fun h => ⟨a z,h,ha z⟩
    · rintro ⟨x,hx,e⟩; rw [mem_preimage,← uniq z x e]; exact hx
  rw [eq]; exact (D.caps.closed _ hK).preimage k.continuous

/-- If the capped disk misses both poles, the quotient has a unique
continuous inverse on that disk. This contradicts essentiality. -/
theorem disk_hits_cap [T2Space S] {g : ℝ → S} (out : Disjoint (range D.b) (range g))
    (essential : ¬ BoundsDisk (range g))
    {k : C(UnitDisk,D.caps.Space)} (inj : Injective k)
    (bd : k '' {z | ‖z.val‖ = 1} = range (D.beta out)) :
    ∃ i, D.cap i ∈ range k := by
  by_contra! avoid
  obtain ⟨a,ha,uniq⟩ := D.uncap k avoid
  apply essential
  refine ⟨⟨Subtype.val ∘ a,continuous_subtypeVal.comp a.continuous⟩,?_,?_⟩
  · intro s t h
    have eq : a s = a t := Subtype.ext h
    exact inj ((ha s).symm.trans ((congrArg D.caps.q eq).trans (ha t)))
  · ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨t,ht⟩ := (show k z ∈ range (D.beta out) by rw [← bd]; exact mem_image_of_mem _ hz)
      exact ⟨t,congrArg Subtype.val (uniq z (D.liftOff out t) ht)⟩
    · rintro ⟨t,rfl⟩
      obtain ⟨z,hz,e⟩ := (show D.beta out t ∈ k '' {z | ‖z.val‖ = 1} by
        rw [bd]; exact mem_range_self _)
      exact ⟨z,hz,congrArg Subtype.val (uniq z (D.liftOff out t) e.symm).symm⟩

theorem caps_off_boundary {g : ℝ → S} (out : Disjoint (range D.b) (range g))
    (i : Bool) : D.cap i ∉ range (D.beta out) := by
  rintro ⟨t,h⟩
  have eq : D.edge i 1 = D.liftOff out t :=
    D.unique_off h.symm (fun a => disjoint_left.mp out a (mem_range_self t))
  exact disjoint_left.mp out ⟨_,congrArg Subtype.val eq⟩ (mem_range_self t)
end Cut
end Surface.Epstein
end
open Surface.Epstein
#print axioms Cut.exists_avoiding
#print axioms CapPair.hausdorff
#print axioms Cut.component_disk
#print axioms Cut.disk_hits_cap
#print axioms Cut.caps_off_boundary
