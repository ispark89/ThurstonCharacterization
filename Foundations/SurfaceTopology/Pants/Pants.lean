/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Pants.Sides
public import Foundations.TeichmullerSpaces.Powers
public import Foundations.HyperbolicSurfaces.GeodesicModels

@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon
/-! # The sharp multicurve bound on the sphere and DH Lemma 1.2 -/
open Set
namespace Surface.Pants

/-- The internal clusters of a rooted hierarchy on p elements
number at most p - 1, including the full cluster. Remove an element
of a minimal cluster and contract that cluster in the induction step. -/
theorem laminar {α : Type} {P : Set α} (hp : P.Finite) {ι : Type} [Fintype ι]
    (A : ι → Set α) (sub : ∀ i, A i ⊆ P)
    (size : ∀ i, (A i).Nontrivial) (inj : Function.Injective A)
    (nest : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i ∨ Disjoint (A i) (A j)) :
    Fintype.card ι ≤ P.ncard - 1 := by
  classical
  generalize eq : Fintype.card ι = n
  induction n generalizing ι P with
  | zero => omega
  | succ n ih =>
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i, _, mini⟩ := (Set.finite_univ (α := ι)).exists_minimalFor A _ univ_nonempty
    obtain ⟨x,hx,y,hy,ne⟩ := size i
    have card := (one_lt_ncard_iff hp).mpr ⟨x,y,sub i hx,sub i hy,ne⟩
    let J := {j : ι // j ≠ i}
    have closed (j : J) : A i ⊂ A j ∨ Disjoint (A i) (A j) := by
      have no : ¬ A j ⊆ A i := fun h =>
        j.property (inj (Set.Subset.antisymm h (mini (mem_univ _) h)))
      rcases nest i j with h|h|h
      · exact Or.inl ⟨h,no⟩
      · exact (no h).elim
      · exact Or.inr h
    let B := fun j : J => A j \ {x}
    have mem (j : J) : x ∈ A j ↔ y ∈ B j := by
      rcases closed j with h|h
      · exact iff_of_true (h.1 hx) ⟨h.1 hy,ne.symm⟩
      · exact iff_of_false (Set.disjoint_left.mp h hx) (fun h' => Set.disjoint_left.mp h hy h'.1)
    have large (j : J) : (B j).Nontrivial := by
      rcases closed j with h|h
      · obtain ⟨z,hz,hzi⟩ := Set.exists_of_ssubset h
        exact ⟨y,⟨h.1 hy,ne.symm⟩,z,⟨hz,fun e => hzi ((show z = x from e).symm ▸ hx)⟩,
          fun he => hzi (he ▸ hy)⟩
      · obtain ⟨a,ha,b,hb,hn⟩ := size j
        exact ⟨a,⟨ha,fun he => Set.disjoint_left.mp h hx ((show a = x from he) ▸ ha)⟩,
          b,⟨hb,fun he => Set.disjoint_left.mp h hx ((show b = x from he) ▸ hb)⟩,hn⟩
    have one : Function.Injective B := by
      intro j k h
      apply Subtype.ext
      apply inj
      ext z
      by_cases e : z = x
      · rw [e, mem j,mem k,h]
      · simpa [B,e] using Set.ext_iff.mp h z
    have lam (j k : J) : B j ⊆ B k ∨ B k ⊆ B j ∨ Disjoint (B j) (B k) := by
      rcases nest j k with h|h|h
      · exact Or.inl (Set.sdiff_subset_sdiff_left h)
      · exact Or.inr (Or.inl (Set.sdiff_subset_sdiff_left h))
      · exact Or.inr (Or.inr (h.mono Set.sdiff_subset Set.sdiff_subset))
    have num : Fintype.card J = n := by
      simp [J,eq]
    have res := ih (hp.subset (Set.sdiff_subset (t := {x}))) B
      (fun j => Set.sdiff_subset_sdiff_left (sub j)) large one lam num
    rw [Set.ncard_sdiff_singleton_of_mem (sub i hx)] at res
    omega

end Surface.Pants

open Surface Thurston Thurston.Sphere Set Filter Topology
open scoped Thurston.Sphere OnePoint Manifold ContDiff unitInterval
namespace Surface.Pants
noncomputable section
open Collar
attribute [local instance] GeodesicModel.topology GeodesicModel.hausdorff
  GeodesicModel.charted GeodesicModel.analytic
variable {P C D : Set Y} {p x : Y}

def walks (P : Set Y) (u : ContinuousMap I Y) : Prop := u 0 = u 1 ∧ ∀ s, u s ∉ P

def run (f : ℝ → Y) (cf : Continuous f) (k : ℤ) : ContinuousMap I Y :=
  ⟨fun s => f ((k:ℝ)*(s:ℝ)),cf.comp (continuous_const.mul continuous_subtypeVal)⟩

theorem rebase {a : Y ≃ₜ Y}
    (h : SurfaceIsotopicRel (Homeomorph.refl Y).toContinuousMap a.toContinuousMap P)
    (f : ℝ → Y) (cf : Continuous f) (pf : Function.Periodic f 1) (av : ∀ s, f s ∉ P) (k : ℤ) :
    ContinuousMap.HomotopicWith (run f cf k)
      (run (a ∘ f) (a.continuous.comp cf) k) (walks P) := by
  obtain ⟨H,hH⟩ := h
  let u := run f cf k
  have eq : u 0 = u 1 := by
    change f ((k:ℝ)*0) = f ((k:ℝ)*1)
    simpa using ((pf.zsmul k) 0).symm
  refine ⟨⟨⟨⟨fun z => H (z.1,u z.2), H.continuous.comp
     (continuous_fst.prodMk (u.continuous.comp continuous_snd))⟩, ?_, ?_⟩, ?_⟩⟩
  · exact fun s => H.apply_zero (u s)
  · exact fun s => H.apply_one (u s)
  · intro t
    refine ⟨congrArg (fun y => H (t,y)) eq,?_⟩
    intro s hs
    have fix : H (t,H (t,u s)) = H (t,u s) := H.eq_fst t hs
    have e : H (t,u s) = u s := (hH t).injective fix
    exact av _ (e ▸ hs)

theorem transfer {a b : Y ≃ₜ Y}
    (ha : SurfaceIsotopicRel (Homeomorph.refl Y).toContinuousMap a.toContinuousMap P)
    (hb : SurfaceIsotopicRel (Homeomorph.refl Y).toContinuousMap b.toContinuousMap P)
    (f g : ℝ → Y) (cf : Continuous f) (cg : Continuous g)
    (pf : Function.Periodic f 1) (pg : Function.Periodic g 1)
    (nf : ∀ t, f t ∉ P) (ng : ∀ t, g t ∉ P)
    (h : Compare P (a ∘ f) (b ∘ g)) : Compare P f g := by
  obtain ⟨k,l,H,ne,avoid,loop,first,last⟩ := h
  have mid : ContinuousMap.HomotopicWith (run (a ∘ f) (a.continuous.comp cf) k)
      (run (b ∘ g) (b.continuous.comp cg) l) (walks P) :=
    ⟨⟨⟨H,first,last⟩,fun t => ⟨loop t,fun s => avoid (t,s)⟩⟩⟩
  obtain ⟨L⟩ := ((rebase ha f cf pf nf k).trans mid).trans (rebase hb g cg pg ng l).symm
  exact ⟨k,l,L.toContinuousMap,ne,fun z => (L.prop z.1).2 z.2,fun t => (L.prop t).1,
    L.apply_zero,L.apply_one⟩

/-- Only the covering and the straightening property are used for
counting. No formula for lengths or compatibility with a second surface
is required. This structure can also be obtained by transporting a model
already given on another copy of the marked sphere. -/
structure Straightening (P : Set Y) where
  X : Type
  [topology : TopologicalSpace X]
  [hausdorff : T2Space X]
  [charted : ChartedSpace ℂ X]
  [analytic : IsManifold 𝓘(ℂ) ω X]
  cover : Cover X
  mark : X ≃ₜ ↥(Pᶜ)
  straightens : ∀ C, EssentialCurve P C → ∃ g : ClosedGeodesic cover,
    g.Simple ∧ CurveIsotopic P C ((fun z => (mark z).val) '' g.trace)

attribute [local instance] Straightening.topology Straightening.hausdorff
  Straightening.charted Straightening.analytic

def Straightening.coord (A : Straightening P) (z : A.X) : Y := (A.mark z).val

def Straightening.curve (A : Straightening P) (g : ClosedGeodesic A.cover) : Set Y :=
  A.coord '' g.trace

def of_model {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
    {Q : Set S} {x : TeichmullerSpace S Q} (e : S ≃ₜ Y) (B : GeodesicModel x) :
    Straightening (e '' Q) where
  X := B.X
  cover := B.cover
  mark := B.mark.trans (e.subtype fun z => not_congr (e.injective.mem_set_image).symm)
  straightens := by
    intro C hC
    have marks : e.symm '' (e '' Q) = Q := e.toEquiv.symm_image_image Q
    obtain ⟨g, hg, ig⟩ := B.straightens _ (hC.image e.symm marks)
    have h := ig.image e rfl
    rw [show e '' (e.symm '' C) = C from e.toEquiv.image_symm_image C, Set.image_image] at h
    exact ⟨g,hg,h⟩

theorem have_straightening (fin : P.Finite) (card : 3 ≤ P.ncard) :
    Nonempty (Straightening P) := by
  obtain ⟨A⟩ := geodesic_model ⟨Homeomorph.refl _⟩ fin card (basepoint P)
  exact ⟨{ X := A.X, cover := A.cover, mark := A.mark, straightens := A.straightens }⟩


section
variable (A : Straightening P)
def route (g : ClosedGeodesic A.cover) (t : ℝ) : Y := A.coord (g.path (g.length * t))

theorem route_cont (g : ClosedGeodesic A.cover) : Continuous (route A g) := by
  have hc : Continuous g.path := A.cover.covering.continuous.comp
    (g.liftLine.continuous.subtype_mk g.liftLine.upper)
  exact continuous_subtypeVal.comp (A.mark.continuous.comp
    (hc.comp (continuous_const.mul continuous_id)))

theorem route_per (g : ClosedGeodesic A.cover) : Function.Periodic (route A g) 1 := by
  intro t
  unfold route
  rw [mul_add,mul_one]
  exact congrArg A.coord (g.periodic _)

theorem route_mem (g : ClosedGeodesic A.cover) (t : ℝ) : route A g t ∈ A.curve g :=
  ⟨_,⟨g.length*t,rfl⟩,rfl⟩

theorem route_avoid (g : ClosedGeodesic A.cover) (t : ℝ) : route A g t ∉ P :=
  (A.mark _).2

theorem equal_curves (g h : ClosedGeodesic A.cover)
    (cmp : Compare P (route A g) (route A h)) : A.curve g = A.curve h := by
  obtain ⟨k,l,H,ne,avoid,loop,first,last⟩ := cmp
  let L : ContinuousMap (I × I) A.X :=
    ⟨fun z => A.mark.symm ⟨H z, avoid z⟩,A.mark.symm.continuous.comp (H.continuous.subtype_mk _)⟩
  have inj : Function.Injective A.coord := Subtype.val_injective.comp A.mark.injective
  have e (z) : A.coord (L z) = H z :=
    congrArg Subtype.val (A.mark.apply_symm_apply _)
  have tr := geodesic_powers g h k l ne L
    (fun t => inj ((e _).trans ((loop t).trans (e _).symm)))
    (fun s => inj ((e _).trans (first s))) (fun s => inj ((e _).trans (last s)))
  exact congrArg (Set.image A.coord) tr
end

/-- For two disjoint essential curves on the sphere, an equal
partition of the marks implies isotopy. Move all marks on either outer
side close to one chosen point of that side. Comparison of powers in
the resulting cylinder, followed by geodesic rigidity upstairs,
identifies the traces of the straightened representatives. -/
theorem isotopic (A : Straightening P) (fin : P.Finite) (hC : EssentialCurve P C) (hD : EssentialCurve P D)
    (dis : Disjoint C D) (hp : p ∈ P) (out : Disjoint (side C p) D)
    (eq : cluster P C p = cluster P D p) : CurveIsotopic P C D := by
  obtain ⟨x,_,hx,sub,sep,miss⟩ := separate fin hC hD dis hp out eq
  obtain ⟨g,_,ig⟩ := A.straightens C hC
  obtain ⟨h,_,ih⟩ := A.straightens D hD
  obtain ⟨a,ha,ca⟩ := ig.symm
  obtain ⟨b,hb,db⟩ := ih.symm
  have cmp : Compare P (route A g) (route A h) := by
    apply transfer ha hb _ _ (route_cont _ _) (route_cont _ _) (route_per _ _) (route_per _ _)
      (route_avoid _ _) (route_avoid _ _)
    refine compare (open_side hC _) isPreconnected_connectedComponentIn
      (open_side hD _) isPreconnected_connectedComponentIn sep fin sub
      (mem_connectedComponentIn (away hC hp)) hx _ _ (a.continuous.comp (route_cont _ _))
      (b.continuous.comp (route_cont _ _)) (fun t => congrArg a (route_per _ _ t))
      (fun t => congrArg b (route_per _ _ t)) ?_ ?_
    · intro t
      have inside : (a ∘ route A g) t ∈ C := ca ▸ mem_image_of_mem a (route_mem _ _ _)
      exact fun ht => ht.elim (fun hu => side_sub _ _ hu inside)
        (fun hv => Set.disjoint_left.mp miss hv inside)
    · intro t
      have inside : (b ∘ route A h) t ∈ D := db ▸ mem_image_of_mem b (route_mem _ _ _)
      exact fun ht => ht.elim (fun hu => Set.disjoint_left.mp out hu inside)
        (fun hv => side_sub _ _ hv inside)
  have e := equal_curves A g h cmp
  change CurveIsotopic P C (A.curve g) at ig
  rw [e] at ig
  exact ig.trans ih.symm


theorem maximal (hC : EssentialCurve P C) (hp : p ∈ P) :
    cluster P C p ⊂ P \ {p} := by
  obtain ⟨a,ha,b,hb,ne,ca,cb⟩ := hC.2.2 p (away hC hp)
  constructor
  · rintro z ⟨hz,h⟩
    refine ⟨hz,?_⟩
    rintro rfl
    exact h (mem_connectedComponentIn (away hC hp))
  intro h
  by_cases e : a = p
  · exact (h (show b ∈ P \ {p} from ⟨hb,e ▸ (Ne.symm ne)⟩)).2 cb
  · exact (h (show a ∈ P \ {p} from ⟨ha,e⟩)).2 ca

/-- Root the hierarchy at a marked point, then count the clusters of
marks on the far side of each curve. Essentiality excludes singleton
clusters and the entire set of remaining marks. -/
theorem count (M : Straightening P) (fin : P.Finite) {n : ℕ} (Γ : Multicurve P n) : n ≤ P.ncard - 3 := by
  classical
  let i₀ : Fin n := ⟨0,Γ.nonempty⟩
  have card := (Γ.essential i₀).four_le (Homeomorph.refl _) fin
  obtain ⟨p,hp⟩ := (Set.ncard_pos fin).mp (by omega)
  let A : Option (Fin n) → Set Y
    | none => P \ {p}
    | some i => cluster P (Γ.curve i) p
  have full : (A none).ncard = P.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hp
  have lim (i : Fin n) : A (some i) ⊂ A none := maximal (Γ.essential i) hp
  have sub (i) : A i ⊆ A none := by
    cases i with
    | none => exact Set.Subset.refl _
    | some i => exact (lim i).1
  have size (i) : (A i).Nontrivial := by
    cases i with
    | none => exact (cluster_size (Γ.essential i₀) hp).mono (lim i₀).1
    | some j => exact cluster_size (Γ.essential j) hp
  have inj : Function.Injective A := by
    rintro (_|i) (_|j) eq
    · rfl
    · exact ((lim j).ne eq.symm).elim
    · exact ((lim i).ne eq).elim
    by_cases ne : i = j
    · exact congrArg some ne
    obtain ⟨z,hz,_⟩ := size (some i)
    have meet : (A (some i) ∩ A (some j)).Nonempty := ⟨z,hz,eq ▸ hz⟩
    rcases both (Γ.essential i) (Γ.essential j) (Γ.disjoint i j ne) hp meet with out|out
    · exact (Γ.distinct i j ne
        (isotopic M fin (Γ.essential i) (Γ.essential j) (Γ.disjoint i j ne) hp out eq)).elim
    · exact (Γ.distinct j i (Ne.symm ne)
        (isotopic M fin (Γ.essential j) (Γ.essential i) (Γ.disjoint j i (Ne.symm ne)) hp out eq.symm)).elim
  have lam (i j) : A i ⊆ A j ∨ A j ⊆ A i ∨ Disjoint (A i) (A j) := by
    rcases i with _|i
    · exact Or.inr (Or.inl (sub j))
    rcases j with _|j
    · exact Or.inl (sub (some i))
    by_cases ne : i = j
    · rw [ne]
      exact Or.inl (Set.Subset.refl _)
    by_cases d : Disjoint (A (some i)) (A (some j))
    · exact Or.inr (Or.inr d)
    have meet := Set.not_disjoint_iff_nonempty_inter.mp d
    rcases both (Γ.essential i) (Γ.essential j) (Γ.disjoint i j ne) hp meet with out|out
    · exact Or.inr (Or.inl (nested (Γ.essential i) (Γ.essential j) (Γ.disjoint i j ne) hp out))
    · exact Or.inl (nested (Γ.essential j) (Γ.essential i) (Γ.disjoint j i (Ne.symm ne)) hp out)
  have bound := laminar (show (A none).Finite from fin.subset Set.sdiff_subset)
    A sub size inj lam
  rw [full,Fintype.card_option,Fintype.card_fin] at bound
  omega

/-- Count directly in a supplied model. There is no need to uniformize
the surface a second time or to compare its length functions. -/
theorem count_of_model {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
    {Q : Set S} {x : TeichmullerSpace S Q} (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : Q.Finite) (B : GeodesicModel x) {n : ℕ} (Γ : Multicurve Q n) : n ≤ Q.ncard - 3 := by
  obtain ⟨e⟩ := sphere
  have key := count (of_model e B) (fin.image e) (Γ.transport e rfl)
  rwa [Set.ncard_image_of_injective Q e.injective] at key

theorem general {S : Type} [TopologicalSpace S] {Q : Set S} (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : Q.Finite) {n : ℕ} (Γ : Multicurve Q n) : n ≤ Q.ncard - 3 := by
  obtain ⟨e⟩ := sphere
  let Δ := Γ.transport e rfl
  have card := (Δ.essential ⟨0,Δ.nonempty⟩).four_le (Homeomorph.refl _) (fin.image e)
  obtain ⟨M⟩ := have_straightening (fin.image e) (by omega)
  have key := count M (fin.image e) Δ
  rwa [Set.ncard_image_of_injective Q e.injective] at key


end
end Surface.Pants

open Surface Thurston
namespace Surface
variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]

omit [ChartedSpace Plane S] in
/-- Classical pants-decomposition bound on a punctured sphere (p. 265).
The natural subtraction handles the vacuous low-complexity cases. -/
theorem External.pants_bound {P : Set S} (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : P.Finite) {n : ℕ} (Γ : Multicurve P n) : n ≤ P.ncard - 3 :=
  Pants.general sphere fin Γ

/-- Specialization to the postcritical set, retaining the original API. -/
theorem External.multicurve_bound (F : ThurstonMap S) {n : ℕ} (Γ : Multicurve F.P n) :
    n ≤ F.P.ncard - 3 :=
  External.pants_bound F.sphere F.pcf Γ

/-- Matrices for all possible sizes can be kept in a single dependent sum.
No padding by zero rows or arbitrary reindexing is necessary. -/
abbrev MatrixWithSize := Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ

noncomputable def possibleMatrices (d p : ℕ) : Set MatrixWithSize :=
  ⋃ n ∈ Set.Iic (p - 3), (fun M => (⟨n, M⟩ : MatrixWithSize)) ''
    {M : Matrix (Fin n) (Fin n) ℝ | ∀ i j, M i j ∈ entrySet d}

/-- Lemma 1.2, p. 265. A *common* finite set for all maps of degree d with
p marked points. The construction uses v3's finite entry set and sheet count. -/
theorem lemma_1_2 (d p : ℕ) :
    (possibleMatrices d p).Finite ∧
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace Plane X] (G : ThurstonMap X),
      G.degree = d → G.P.ncard = p → ∀ (n : ℕ) (Γ : StableMulticurve G n),
      (⟨n, Γ.matrix⟩ : MatrixWithSize) ∈ possibleMatrices d p := by
  constructor
  · apply (Set.finite_Iic (p - 3)).biUnion
    intro n _
    apply Set.Finite.image
    have hf : {f : Fin n → Fin n → ℝ | ∀ i j, f i j ∈ entrySet d}.Finite :=
      Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => finite_entrySet _
    apply (hf.image Matrix.of).subset
    intro M h
    exact ⟨fun i j => M i j, h, rfl⟩
  · intro X _ _ G hd hp n Γ
    subst d p
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr
      ⟨External.multicurve_bound G Γ.toMulticurve, Γ.matrix, Γ.matrix_mem, rfl⟩⟩

end Surface
