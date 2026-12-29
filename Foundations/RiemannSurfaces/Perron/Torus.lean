/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Displacement
public import Foundations.RiemannSurfaces.Perron.Reglue
@[expose] public section
open Surface Surface.Epstein Surface.Epstein.Reglue Set Function Topology
open scoped unitInterval Manifold ContDiff
noncomputable section
namespace Surface.Epstein.Cut
variable {X : Type} [TopologicalSpace X] (D : Cut X)

def shrinkTime (t : I) : I := ⟨(1+2*t.val)/4,by
  constructor <;> linarith [t.property.1,t.property.2]⟩
def narrow : Cut X where
  b := ⟨fun p => D.b (p.1,shrinkTime p.2),by unfold shrinkTime; fun_prop⟩
  inj := by
    intro p q h
    obtain ⟨u,v⟩ := Prod.mk.inj (D.inj h)
    exact Prod.ext u (Subtype.ext (by
      have e := congrArg Subtype.val v
      change (1+2*p.2.val)/4 = (1+2*q.2.val)/4 at e
      linarith))

def revCut : Cut X where
  b := ⟨fun p => D.b (p.1,unitInterval.symm p.2),by fun_prop⟩
  inj := by
    intro p q h
    obtain ⟨u,v⟩ := Prod.mk.inj (D.inj h)
    exact Prod.ext u (unitInterval.symm_involutive.injective v)

lemma narrow_mid : D.narrow.level mid = D.level mid := by
  have m : shrinkTime mid = mid := Subtype.ext (by norm_num [shrinkTime,mid])
  change range (fun z => D.b (z,shrinkTime mid)) = _
  rw [m]; rfl
lemma rev_mid : D.revCut.level mid = D.level mid := by
  have m : unitInterval.symm mid = mid := Subtype.ext (by norm_num [mid])
  change range (fun z => D.b (z,unitInterval.symm mid)) = _
  rw [m]; rfl
lemma narrow_out (z : Circle) (t : I) :
    D.b (z,t) ∈ (range D.narrow.b)ᶜ ↔ t.val < 1/4 ∨ 3/4 < t.val := by
  constructor
  · intro h
    by_contra! n
    let u : I := ⟨(4*t.val-1)/2,by constructor <;> linarith [n.1,n.2]⟩
    have e : shrinkTime u = t := Subtype.ext (by simp [shrinkTime,u]; ring)
    exact h ⟨(z,u),congrArg (fun v => D.b (z,v)) e⟩
  · rintro h ⟨⟨a,u⟩,e⟩
    have k : shrinkTime u = t := congrArg Prod.snd (D.inj e)
    subst t
    unfold shrinkTime at h
    dsimp at h
    rcases h with h|h <;> linarith [u.property.1,u.property.2]

lemma overlap : ∀ z ∈ (range D.narrow.b)ᶜ ∩ range D.b,
    JoinedIn ((range D.narrow.b)ᶜ ∩ range D.b) (D.b (1,0)) z ∨
    JoinedIn ((range D.narrow.b)ᶜ ∩ range D.b) (D.b (1,1)) z := by
  rintro _ ⟨out,⟨⟨z,t⟩,rfl⟩⟩
  have join (i : I) (h : ∀ s, (Icc.convexComb i t s).val < 1/4 ∨
      3/4 < (Icc.convexComb i t s).val) :
      JoinedIn ((range D.narrow.b)ᶜ ∩ range D.b) (D.b (1,i)) (D.b (z,t)) := by
    let a := PathConnectedSpace.somePath (1:Circle) z
    let b : Path (D.b (1,i)) (D.b (z,t)) :=
      ⟨⟨fun s => D.b (a s,Icc.convexComb i t s),
        D.b.continuous.comp (a.continuous.prodMk (Icc.continuous_convexComb i t))⟩,
        by simp,by simp⟩
    exact ⟨b,fun s => ⟨(D.narrow_out _ _).mpr (h s),mem_range_self _⟩⟩
  rcases (D.narrow_out z t).mp out with h|h
  · exact .inl (join 0 (fun s => .inl (lt_of_le_of_lt
      (show (Icc.convexComb 0 t s).val ≤ t.val from Icc.convexComb_le t.property.1 s) h)))
  exact .inr (join 1 (fun s => .inr (lt_of_lt_of_le h
    (show t.val ≤ (Icc.convexComb 1 t s).val by
      rw [← Icc.convexComb_symm]; exact Icc.le_convexComb (show t ≤ (1:I) from t.property.2) _))))

variable [T2Space X] [ChartedSpace Plane X]
lemma cover_narrow (x : X) : (range D.narrow.b)ᶜ ∈ 𝓝 x ∨ range D.b ∈ 𝓝 x := by
  by_cases h : x ∈ range D.narrow.b
  · obtain ⟨⟨z,t⟩,rfl⟩ := h
    exact .inr (mem_interior_iff_mem_nhds.mp (Surface.Disk.surface_annulus_inner
      (D.b.continuous.isClosedEmbedding D.inj).isEmbedding.toHomeomorph z (shrinkTime t)
        (by simp [shrinkTime]; linarith [t.property.1]) (by simp [shrinkTime]; linarith [t.property.2])))
  exact .inl ((isCompact_range D.narrow.b.continuous).isClosed.isOpen_compl.mem_nhds h)

variable [SecondCountableTopology X] [OrientedSurface X] [ConnectedSpace X] [CompactSpace X]

/-- Use the closed band and the open exterior of its middle half. Their overlap
has two collars, and both boundary loops have primitive integer characters. -/
theorem genus_one_comm (gen : HasTopologicalGenus X 1) (c : IsConnected (D.level mid)ᶜ)
    (x : X) (g h : FundamentalGroup X x) : g*h = h*g := by
  let U := (range D.narrow.b)ᶜ
  let V := range D.b
  obtain ⟨⟨e⟩,cy⟩ := D.narrow.genus_one_exterior gen (by rw [narrow_mid]; exact c)
  let f := (D.b.continuous.isClosedEmbedding D.inj).isEmbedding.toHomeomorph
  let : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,unitInterval.zero_mem⟩
  have u : IsPathConnected U := isPathConnected_iff_pathConnectedSpace.mpr e.symm.pathConnectedSpace
  have v : IsPathConnected V := isPathConnected_iff_pathConnectedSpace.mpr f.pathConnectedSpace
  have cu (z : U) : IsCyclic (FundamentalGroup _ z) :=
    isCyclic_of_injective (cy z).some.toMonoidHom (cy z).some.injective
  have cv (z : V) : IsCyclic (FundamentalGroup _ z) := by
    obtain ⟨i⟩ := cylinder_group_of_contractible f.symm z
    exact isCyclic_of_injective i.toMonoidHom i.injective
  have left (z : Circle) : D.b (z,0) ∈ U := (D.narrow_out _ _).mpr (.inl (by norm_num))
  have right (z : Circle) : D.b (z,1) ∈ U := (D.narrow_out _ _).mpr (.inr (by norm_num))
  obtain ⟨a,au⟩ := u.joinedIn _ (left 1) _ (right 1)
  obtain ⟨b,bv⟩ := v.joinedIn (D.b (1,0)) (mem_range_self _) (D.b (1,1)) (mem_range_self _)
  let := D.exterior_paths c
  let := D.revCut.exterior_paths (by rw [rev_mid]; exact c)
  obtain ⟨r,s,d,hd⟩ := D.rim_primitive (PathConnectedSpace.somePath _ _)
  have R := D.revCut.rim_primitive (PathConnectedSpace.somePath _ _)
  have re (z : Circle) : (D.revCut.edge false z).val = D.b (z,1) := by simp [revCut,edge]
  let prim (x : X) := ∃ l : Path x x, (∀ i, ∃ z : Circle, l i = D.b (z,1)) ∧
    ∃ d : H x →ₗ[ℤ] ℤ, idx d (cl l) = 1
  have P : prim (D.revCut.edge false 1).val := by
    obtain ⟨l,t,d',he⟩ := R
    exact ⟨l,fun i => by obtain ⟨z,hz⟩ := t i; exact ⟨z,hz.trans (re z)⟩,d',he⟩
  rw [re] at P
  obtain ⟨l,t,d',he⟩ := P
  have ru : InSet U r := by
    intro i; obtain ⟨z,hz⟩ := s i; rw [hz]; exact left z
  have rv : InSet V r := by
    intro i; obtain ⟨z,hz⟩ := s i; rw [hz]; exact ⟨(z,0),rfl⟩
  have lu : InSet U l := by
    intro i; obtain ⟨z,hz⟩ := t i; rw [hz]; exact right z
  have lv : InSet V l := by
    intro i; obtain ⟨z,hz⟩ := t i; rw [hz]; exact ⟨(z,1),rfl⟩
  have comm := all_comm (x := D.b (1,0)) (y := D.b (1,1)) D.cover_narrow u v cu cv
    ru rv lu lv (a := a) (b := b) au bv (d := d) hd (e := d') he D.overlap
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane _
  let : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let j := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x (D.b (1,0))
  exact j.injective (by rw [map_mul,map_mul,comm])
end Surface.Epstein.Cut

namespace Uniformization.Perron
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace Plane X] [OrientedSurface X] [CompactSpace X] {P : Set X}
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.analytic MarkedRiemannSurface.hausdorff

theorem torus_comm (M : MarkedRiemannSurface X P) (gen : HasTopologicalGenus X 1)
    (x : M.X) (g h : FundamentalGroup M.X x) : g*h = h*g := by
  rcases Cut.plane_or_spherical_cut M gen with ⟨p,c,u,d⟩|⟨D,r,_⟩
  · obtain ⟨q,_⟩ := translation_cover c u
      (fun _ _ e => Quasiconformal.Rings.plane_cover_translation c d e)
    obtain ⟨z,hz⟩ := u x
    let i := q.fundamentalGroupEquiv (x := x) ⟨z,hz⟩
    exact i.injective (by rw [map_mul,map_mul,mul_comm])
  let H := M.f.symm
  have left (γ : FundamentalGroup M.X x) :
      FundamentalGroup.mapOfEq H.symm.toContinuousMap (H.symm_apply_apply x)
        (FundamentalGroup.map H.toContinuousMap x γ) = γ := by
    erw [FundamentalGroup.mapOfEq_apply]
    obtain ⟨⟨p⟩⟩ := γ
    have eq : ((p.map H.continuous).map H.symm.continuous).cast
        (H.symm_apply_apply x).symm (H.symm_apply_apply x).symm = p := by
      ext t
      exact H.symm_apply_apply _
    exact congrArg (fun w => (.of (Path.Homotopic.Quotient.mk w) : FundamentalGroup M.X x)) eq
  apply Function.LeftInverse.injective left
  rw [map_mul,map_mul,D.genus_one_comm gen r]

theorem torus_plane (M : MarkedRiemannSurface X P) (gen : HasTopologicalGenus X 1) :
    PlaneCovered M.X := by
  let : CompactSpace M.X := M.f.symm.isClosedEmbedding.compactSpace
  exact (positive_genus_models M one_pos gen).resolve_right fun ⟨C⟩ =>
    Collar.Displacement.nonabelian C (torus_comm M gen)
end Uniformization.Perron
