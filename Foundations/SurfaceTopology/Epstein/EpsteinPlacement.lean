/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinOuter
public import Foundations.SurfaceTopology.Epstein.EpsteinCrush
public import Foundations.SurfaceTopology.Epstein.EpsteinReturn
/-!
# A spherical embedding after capping
The portion on each side is computed before taking the quotient. The
cap point replaces its entire rim. No extra punctures are introduced.
-/
@[expose] public section
open Surface.Disk
open Set Function Topology Surface Thurston Thurston.Sphere
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Epstein.Cut
open Surface.Curves
open Pants
variable {S : Type} [TopologicalSpace S] (D : Cut S) {j : S → Y}

def rim (j : S → Y) (i : Bool) := j '' D.level (if i then 1 else 0)
def outer (j : S → Y) (i : Bool) := (side (D.rim j i) (j (D.b (1,mid))))ᶜ

theorem rim_iff (ij : Injective j) (i : Bool) (x : D.extSet) :
    j x.val ∈ D.rim j i ↔ D.caps.q x = D.cap i := by
  rw [D.cap_fiber,rim,ij.mem_set_image]
  exact ⟨by rintro ⟨z,e⟩; exact ⟨z,Subtype.ext e⟩,
    by rintro ⟨z,e⟩; exact ⟨z,congrArg Subtype.val e⟩⟩

theorem rim_circle (cj : Continuous j) (ij : Injective j) (i : Bool) :
    Nonempty (↥(D.rim j i) ≃ₜ Circle) := by
  let t : I := if i then 1 else 0
  let b (z : Circle) := j (D.b (z,t))
  have c : Continuous b := cj.comp (D.b.continuous.comp (continuous_id.prodMk continuous_const))
  have a : Injective b := fun _ _ h => congrArg Prod.fst (D.inj (ij h))
  rw [show D.rim j i = range b from (range_comp j (fun z => D.b (z,t))).symm]
  exact ⟨(c.isClosedEmbedding a).isEmbedding.toHomeomorph.symm⟩

theorem rim_core (ij : Injective j) (i : Bool) :
    j (D.b (1,mid)) ∈ (D.rim j i)ᶜ := by
  rintro ⟨_,⟨z,rfl⟩,h⟩
  have he := congrArg (fun x : Circle × I => x.2.val) (D.inj (ij h))
  cases i <;> norm_num [mid] at he

theorem rim_out (i : Bool) : D.rim j i ⊆ D.outer j i :=
  fun _ hz h => side_sub _ _ h hz

theorem rim_opposite (cj : Continuous j) (ij : Injective j) (i : Bool) :
    D.rim j (!i) ⊆ side (D.rim j i) (j (D.b (1,mid))) := by
  rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
  apply D.band_side cj ij _ (mem_range_self _)
  rintro ⟨w,h⟩
  have e := congrArg Prod.snd (D.inj h)
  cases i <;> simp at e

theorem outer_disjoint (cj : Continuous j) (ij : Injective j) (i : Bool) :
    Disjoint (D.outer j i) (D.outer j (!i)) := by
  have h := D.rim_opposite cj ij i
  have g := D.rim_opposite cj ij (!i)
  rw [Bool.not_not] at g
  apply disjoint_left.mpr
  intro x hx hy
  by_cases s : x ∈ D.rim j i
  · exact hy (g s)
  have dis : Disjoint (D.rim j i) (D.rim j (!i)) :=
    disjoint_right.mpr (fun _ m => side_sub _ _ (h m))
  have off : Disjoint (side (D.rim j i) x) (D.rim j (!i)) := by
    refine disjoint_right.mpr (fun _ hm a => hx ?_)
    rw [show side (D.rim j i) (j (D.b (1,mid))) = side (D.rim j i) x from same (h hm) a]
    exact mem_connectedComponentIn s
  have sub := (outside_of_circle (D.rim_circle cj ij i) dis s off).2
  let w := (D.rim_circle cj ij i).some.symm 1
  apply hy
  rw [same (g w.property) (sub w.property)]
  exact mem_connectedComponentIn (fun t => hx (h t))

theorem outer_region (cj : Continuous j) (ij : Injective j) (i : Bool) :
    ∃ r ∈ (D.rim j i)ᶜ, D.outer j i = side (D.rim j i) r ∪ D.rim j i := by
  have hc := D.rim_circle cj ij i
  have m := D.rim_core ij i
  obtain ⟨a,ha,b,hb,sep⟩ := separation_of_sphere (Homeomorph.refl _) ∅ _ hc (disjoint_empty _)
  change b ∉ side (D.rim j i) a at sep
  obtain ⟨r,hr,no⟩ : ∃ r ∈ (D.rim j i)ᶜ, r ∈ D.outer j i := by
    by_cases h : a ∈ D.outer j i
    · exact ⟨a,ha,h⟩
    refine ⟨b,hb,fun n => sep ?_⟩
    rw [← show side (D.rim j i) (j (D.b (1,mid))) = side (D.rim j i) a from
      connectedComponentIn_eq (not_not.mp h)]
    exact n
  refine ⟨r,hr,Subset.antisymm (fun x hx => ?_) (union_subset ?_ (D.rim_out _))⟩
  · by_cases h : x ∈ D.rim j i
    · exact Or.inr h
    exact Or.inl (two_of_circle hc m hr h no hx)
  · intro x hx h
    apply no
    rw [same h hx]
    exact mem_connectedComponentIn hr

variable [T2Space S] [ChartedSpace Plane S]

theorem component_side (cj : Continuous j) (ij : Injective j) (x : D.caps.Space) :
    ∃ i, ∀ y : D.extSet, D.caps.q y ∈ pathComponent x → j y.val ∈ D.outer j i := by
  let B := D.caps.q ⁻¹' pathComponent x
  have con : IsConnected B := IsCoinducing.isConnected_preimage_of_isClosed D.connected_fiber
    (isQuotientMap_quotient_mk' (s:=D.caps.rel)).isCoinducing (D.clopen_component _).1
    isPathConnected_pathComponent.isConnected
  let A := (j ∘ Subtype.val) '' B
  have c : IsConnected A := con.image _ (cj.comp continuous_subtypeVal).continuousOn
  have cl (i) : IsClosed (D.outer j i) :=
    (open_side_of_circle (D.rim_circle cj ij i) _).isClosed_compl
  have cover : A ⊆ D.outer j false ∪ D.outer j true := by
    rintro _ ⟨y,_,rfl⟩
    rcases y.property with (n|a)|a
    · obtain ⟨i,h⟩ := D.outside_side cj ij n
      cases i
      · exact Or.inl h
      · exact Or.inr h
    · exact Or.inl (D.rim_out false (mem_image_of_mem _ a))
    · exact Or.inr (D.rim_out true (mem_image_of_mem _ a))
  by_cases m : (A ∩ D.outer j false).Nonempty
  · refine ⟨false,fun y hy => (cover (mem_image_of_mem _ hy)).resolve_right (fun n => ?_)⟩
    obtain ⟨z,_,a,b⟩ := isPreconnected_closed_iff.mp c.isPreconnected _ _ (cl false) (cl true)
      cover m ⟨_,mem_image_of_mem _ hy,n⟩
    exact disjoint_left.mp (D.outer_disjoint cj ij false) a b
  exact ⟨true,fun y hy => (cover (mem_image_of_mem _ hy)).resolve_left
    (fun h => m ⟨_,mem_image_of_mem _ hy,h⟩)⟩

omit [T2Space S] [ChartedSpace Plane S] in
theorem pole_of_side (cj : Continuous j) (ij : Injective j) {x : D.caps.Space}
    {i : Bool} (sub : ∀ y : D.extSet, D.caps.q y ∈ pathComponent x → j y.val ∈ D.outer j i)
    {l : Bool} (h : D.cap l ∈ pathComponent x) : l = i := by
  by_contra ne
  have eq : l = !i := by cases l <;> cases i <;> simp_all
  have a := sub (D.edge l 1) (by rwa [D.cap_eq])
  apply a
  exact D.rim_opposite cj ij i ((D.rim_iff ij _ _).mpr (by rw [D.cap_eq,eq]))

theorem component_side_iff [ConnectedSpace S] (cj : Continuous j) (ij : Injective j)
    (x : D.caps.Space) :
    ∃ i, ∀ y : D.extSet, D.caps.q y ∈ pathComponent x ↔ j y.val ∈ D.outer j i := by
  obtain ⟨i,sub⟩ := D.component_side cj ij x
  have hit {z : D.caps.Space} {l}
      (s : ∀ y : D.extSet, D.caps.q y ∈ pathComponent z → j y.val ∈ D.outer j l) :
      Joined z (D.cap l) := by
    obtain ⟨k,h⟩ := D.has_pole z
    rw [← D.pole_of_side cj ij s h]; exact h
  refine ⟨i,fun y => ⟨sub y,fun h => ?_⟩⟩
  obtain ⟨l,s⟩ := D.component_side cj ij (D.caps.q y)
  have hi := s y (mem_pathComponent_self _)
  have eq : l = i := by
    by_contra ne
    have e : l = !i := by cases l <;> cases i <;> simp_all
    rw [e] at hi
    exact disjoint_left.mp (D.outer_disjoint cj ij i) h hi
  have m := hit s
  rw [eq] at m
  exact (hit sub).trans m.symm

/-- The omitted points in the new spherical embedding all come from
omitted points of the original surface on this side of the cut. -/
theorem place_component_exact [ConnectedSpace S] (cj : Continuous j) (ij : Injective j)
    (x : D.caps.Space) :
    ∃ (i : Bool) (k : pathComponent x → Y) (h : Y → Y), IsOpenEmbedding k ∧
      (∀ y : D.extSet, D.caps.q y ∈ pathComponent x ↔ j y.val ∈ D.outer j i) ∧
      BijOn h (D.outer j i ∩ (range j)ᶜ) (range k)ᶜ := by
  have := D.caps.hausdorff
  let := D.componentChartedSpace x
  obtain ⟨i,sub⟩ := D.component_side_iff cj ij x
  obtain ⟨r,hr,he⟩ := D.outer_region cj ij i
  obtain ⟨H,onto,edge,eq⟩ := crush_side (D.rim_circle cj ij i) hr
  let T := pathComponent x
  let B := D.caps.q ⁻¹' T
  let π : C(B,T) := ⟨T.restrictPreimage D.caps.q,
    (continuous_quotient_mk'.comp continuous_subtypeVal).subtype_mk _⟩
  have sur : Surjective π := by
    rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := Quotient.exists_rep z
    exact ⟨⟨y,hz⟩,rfl⟩
  have qm : IsQuotientMap π :=
    (D.caps.closed.restrictPreimage T).isQuotientMap π.continuous sur
  let U := side (D.rim j i) r ∪ D.rim j i
  let v (y : B) : U := ⟨j y.val.val,he.subset ((sub _).mp y.property)⟩
  have cv : Continuous v :=
    (cj.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  let w : C(B,Y) := ⟨H ∘ v,H.continuous.comp cv⟩
  have inf (y : B) : w y = ∞ ↔ D.caps.q y.val = D.cap i :=
    (edge (v y)).trans (D.rim_iff ij i y.val)
  have fac : FactorsThrough w π := by
    intro a b e
    have t : D.caps.q a.val = D.caps.q b.val := congrArg Subtype.val e
    have same {l} (a' : D.caps.q a.val = D.cap l) : w a = w b := by
      have m : D.cap l ∈ pathComponent x := a' ▸ (show D.caps.q a.val ∈ T from a.property)
      have e' := D.pole_of_side cj ij (fun y => (sub y).mp) m
      subst l
      exact ((inf a).mpr a').trans ((inf b).mpr (t.symm.trans a')).symm
    rcases (D.caps.eq _ _).mp t with u|⟨u,_⟩|⟨u,_⟩
    · exact congrArg w (Subtype.ext u)
    · exact same ((D.cap_fiber false).mpr u)
    · exact same ((D.cap_fiber true).mpr u)
  let k := qm.lift w fac
  have val (a : B) : k (π a) = w a := congrArg (fun f => f a) (qm.lift_comp w fac)
  have ik : Injective k := by
    intro a b
    obtain ⟨a,rfl⟩ := sur a
    obtain ⟨b,rfl⟩ := sur b
    rw [val,val]
    intro e
    rcases eq (v a) (v b) e with u|⟨l,m⟩
    · exact congrArg π (Subtype.ext (Subtype.ext (ij (congrArg Subtype.val u))))
    · exact Subtype.ext (((D.rim_iff ij _ _).mp l).trans ((D.rim_iff ij _ _).mp m).symm)
  classical
  let h (z : Y) : Y := if hz : z ∈ U then H ⟨z,hz⟩ else ∞
  refine ⟨i,k,h,IsOpenEmbedding.of_continuous_injective_isOpenMap k.continuous ik
    (fun _ o => surface_invariance_of_domain o k.continuous.continuousOn ik.injOn),sub,?_,?_,?_⟩
  · intro z hz
    have zu : z ∈ U := he.subset hz.1
    rintro ⟨a,ha⟩
    obtain ⟨b,rfl⟩ := sur a
    rw [val] at ha
    unfold h at ha
    rw [dite_eq_left zu] at ha
    rcases eq (v b) ⟨z,zu⟩ ha with e|e
    · exact hz.2 ⟨b.val.val,congrArg Subtype.val e⟩
    · exact hz.2 (image_subset_range _ _ e.2)
  · intro z hz y hy a
    have zu : z ∈ U := he.subset hz.1
    have yu : y ∈ U := he.subset hy.1
    unfold h at a
    rw [dite_eq_left zu,dite_eq_left yu] at a
    rcases eq ⟨z,zu⟩ ⟨y,yu⟩ a with e|e
    · exact congrArg Subtype.val e
    · exact (hz.2 (image_subset_range _ _ e.1)).elim
  intro z hz
  obtain ⟨u,rfl⟩ := onto z
  have m : u.val ∈ D.outer j i := he.symm ▸ u.property
  refine ⟨u.val,⟨m,?_⟩,by unfold h; rw [dite_eq_left u.property]⟩
  rintro ⟨y,hy⟩
  rw [← hy] at m
  have a : y ∈ D.extSet := by
    by_cases t : y ∈ range D.b
    · have b : y ∈ D.level (if i then 1 else 0) :=
        by_contra fun n => m (D.band_side cj ij i t n)
      cases i
      · exact Or.inl (Or.inr b)
      · exact Or.inr b
    exact Or.inl (Or.inl t)
  let b : B := ⟨⟨y,a⟩,(sub _).mpr m⟩
  exact hz ⟨π b,(val b).trans (congrArg H (show v b = u from Subtype.ext hy))⟩

theorem place_component [ConnectedSpace S] (cj : Continuous j) (ij : Injective j)
    (x : D.caps.Space) :
    ∃ (i : Bool) (k : pathComponent x → Y) (h : Y → Y), IsOpenEmbedding k ∧
      (range k)ᶜ ⊆ h '' (D.outer j i ∩ (range j)ᶜ) := by
  obtain ⟨i,k,h,hk,_,b⟩ := D.place_component_exact cj ij x
  exact ⟨i,k,h,hk,b.surjOn⟩

/-- The side containing the chosen point determines exactly the missing
points of the capped surface, regardless of the other side. -/
theorem place_side [ConnectedSpace S] (cj : Continuous j) (ij : Injective j)
    (a : D.extSet) {i : Bool} (side : j a.val ∈ D.outer j i) :
    ∃ (k : pathComponent (D.caps.q a) → Y) (h : Y → Y), IsOpenEmbedding k ∧
      BijOn h (D.outer j i ∩ (range j)ᶜ) (range k)ᶜ := by
  obtain ⟨l,k,h,hk,sub,b⟩ := D.place_component_exact cj ij (D.caps.q a)
  have same : l = i := by
    by_contra n
    have e : l = !i := by cases l <;> cases i <;> simp_all
    have m := (sub a).mp (mem_pathComponent_self _)
    rw [e] at m
    exact disjoint_left.mp (D.outer_disjoint cj ij i) side m
  subst l
  exact ⟨k,h,hk,b⟩
end Surface.Epstein.Cut
end
