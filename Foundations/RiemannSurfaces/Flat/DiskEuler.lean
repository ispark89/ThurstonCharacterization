/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ZMultiples
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.TietzeExtension
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The Euler bound for a polygonal dissection of a disk

An integral edge cochain with primitives on individual polygon boundaries gives a
circle-valued map. Glue the linear edge maps using Tietze extension on each face.
Lifting the glued map gives a global real primitive. An integral linear map then
counts the degrees of freedom, without choosing a spanning tree or a shelling.
-/

@[expose] public section
open Set Function Topology
noncomputable section
namespace RiemannSurface.Flat.Mesh

/-- A finite polygonal dissection. The corners and sides of a face are indexed by
the same finite type. Each side uses the orientation of the corresponding global
edge, so either endpoint may be the first one in the boundary traversal. -/
structure DiskCells (Y V E F : Type) [TopologicalSpace Y] where
  vertex : V → Y
  src : E → V
  dst : E → V
  edge : E → unitInterval → Y
  edge_ct : ∀ e, Continuous (edge e)
  edge_inj : ∀ e, Injective (edge e)
  left : ∀ e, edge e 0 = vertex (src e)
  right : ∀ e, edge e 1 = vertex (dst e)
  apart : ∀ e e' t t', edge e t = edge e' t' →
    (e = e' ∧ t = t') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1))
  face : F → Set Y
  closed : ∀ f, IsClosed (face f)
  cover : ⋃ f, face f = univ
  corner : F → Type
  finite : ∀ f, Fintype (corner f)
  base : ∀ f, corner f
  point : ∀ f, corner f → Y
  point_inj : ∀ f, Injective (point f)
  side : ∀ f, corner f → E
  side_inj : ∀ f, Injective (side f)
  init : ∀ f, corner f → corner f
  term : ∀ f, corner f → corner f
  first : ∀ f i, edge (side f i) 0 = point f (init f i)
  last : ∀ f i, edge (side f i) 1 = point f (term f i)
  vertices : ∀ f v, ∃ i, init f i = v ∨ term f i = v
  allEdges : ∀ e, ∃ f i, side f i = e
  side_in_face : ∀ f i, range (edge (side f i)) ⊆ face f
  onBoundary : ∀ f g, f ≠ g → face f ∩ face g ⊆ ⋃ i, range (edge (side f i))
  connected : ∀ f, IsPreconnected (⋃ i, range (edge (side f i)))

namespace DiskCells

variable {Y V E F : Type} [TopologicalSpace Y] (M : DiskCells Y V E F)

private theorem paste_finite {B ι : Type} [TopologicalSpace B] [Nonempty B] [Finite ι]
    (S : ι → Set Y) (hcl : ∀ i, IsClosed (S i)) (h : ι → Y → B)
    (cont : ∀ i, Continuous (h i))
    (agree : ∀ i j, EqOn (h i) (h j) (S i ∩ S j)) :
    ∃ H, ContinuousOn H (⋃ i, S i) ∧ ∀ i, EqOn H (h i) (S i) := by
  classical
  let H := fun y => if e : ∃ i, y ∈ S i then h e.choose y else Classical.arbitrary B
  have eq (i : ι) : EqOn H (h i) (S i) := by
    intro y hy
    have he : ∃ i, y ∈ S i := ⟨i,hy⟩
    simp only [H,dite_eq_left he]
    exact agree _ _ ⟨he.choose_spec,hy⟩
  exact ⟨H,(locallyFinite_of_finite S).continuousOn_iUnion hcl
    (fun i => (cont i).continuousOn.congr (eq i)),eq⟩

/-- Local primitives have the prescribed integer differences on oriented sides. -/
def Primitive (w : E → ℤ) (p : (Σ f, M.corner f) → ℤ) : Prop :=
  ∀ f i, p ⟨f,M.term f i⟩ - p ⟨f,M.init f i⟩ = w (M.side f i)

section Primitives
variable [CompactSpace Y] [T2Space Y]
  {w : E → ℤ} {p : (Σ f, M.corner f) → ℤ}

private theorem extend_sides (grad : M.Primitive w p) (f : F) :
    ∃ H : C(Y,ℝ), ∀ i t, H (M.edge (M.side f i) t) =
      (p ⟨f,M.init f i⟩ : ℝ) + (w (M.side f i) : ℝ) * t.val := by
  let _ := M.finite f
  have ex (e : E) : ∃ k : C(Y,ℝ), ∀ t, k (M.edge e t) = t.val := by
    obtain ⟨k,hk⟩ := ContinuousMap.exists_extension'
      ((M.edge_ct e).isClosedEmbedding (M.edge_inj e))
      (⟨Subtype.val,continuous_subtypeVal⟩ : C(unitInterval,ℝ))
    exact ⟨k,fun t => congrFun hk t⟩
  choose k hk using ex
  let S (i : M.corner f) := range (M.edge (M.side f i))
  let h (i : M.corner f) (y : Y) :=
    (p ⟨f,M.init f i⟩ : ℝ) + (w (M.side f i) : ℝ) * k (M.side f i) y
  have ends (i : M.corner f) (t : unitInterval) (ht : t = 0 ∨ t = 1) :
      ∃ v, M.edge (M.side f i) t = M.point f v ∧
        h i (M.edge (M.side f i) t) = (p ⟨f,v⟩ : ℝ) := by
    rcases ht with rfl | rfl
    · exact ⟨_,M.first f i,by simp [h,hk]⟩
    · refine ⟨_,M.last f i,?_⟩
      simp [h,hk]
      exact_mod_cast (by have := grad f i; omega :
        p ⟨f,M.init f i⟩ + w (M.side f i) = p ⟨f,M.term f i⟩)
  have agree (i j : M.corner f) : EqOn (h i) (h j) (S i ∩ S j) := by
    rintro y ⟨⟨t,rfl⟩,⟨t',hy⟩⟩
    rcases M.apart _ _ _ _ hy with he|⟨hj,hi⟩
    · rw [M.side_inj f he.1]
    obtain ⟨v,hv,vi⟩ := ends i t hi
    obtain ⟨u,hu,uj⟩ := ends j t' hj
    have eq := M.point_inj f (hv.symm.trans (hy.symm.trans hu))
    rw [vi,eq,← uj,hy]
  have cl (i : M.corner f) : IsClosed (S i) :=
    (isCompact_range (M.edge_ct _)).isClosed
  obtain ⟨H,ct,hH⟩ := paste_finite S cl h (fun i =>
    continuous_const.add (continuous_const.mul (k _).continuous)) agree
  obtain ⟨G,hG⟩ := ContinuousMap.exists_extension'
    (isClosed_iUnion_of_finite cl).isClosedEmbedding_subtypeVal (⟨_,ct.domRestrict⟩ : C(↥(⋃ i, S i),ℝ))
  refine ⟨G,fun i t => ?_⟩
  have mem : M.edge (M.side f i) t ∈ S i := mem_range_self t
  have eq : G (M.edge (M.side f i) t) = H (M.edge (M.side f i) t) :=
    congrFun hG ⟨_,mem_iUnion.mpr ⟨i,mem⟩⟩
  rw [eq,hH i mem]
  simp [h,hk]

private theorem integral_mod_one (n : ℤ) : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n,by simp [zsmul_eq_mul]⟩

private theorem circle_map [Fintype F] (grad : M.Primitive w p) :
    ∃ H : C(Y,AddCircle (1 : ℝ)), ∀ e t, H (M.edge e t) =
      (((w e : ℝ) * t.val : ℝ) : AddCircle (1 : ℝ)) := by
  choose k hk using M.extend_sides grad
  let T := AddCircle (1 : ℝ)
  let q : ℝ → T := fun x => (x : AddCircle (1 : ℝ))
  have side (f : F) (i : M.corner f) (t : unitInterval) :
      q (k f (M.edge (M.side f i) t)) = q (w (M.side f i) * t.val) := by
    rw [hk]
    simp only [q,AddCircle.coe_add,integral_mod_one,zero_add]
  have ends (e : E) (t : unitInterval) (ht : t = 0 ∨ t = 1) :
      q (w e * t.val) = 0 := by
    rcases ht with rfl|rfl <;> simp [q,integral_mod_one]
  have agree (f g : F) : EqOn (q ∘ k f) (q ∘ k g) (M.face f ∩ M.face g) := by
    by_cases hfg : f = g
    · subst g; intro y _; rfl
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp (M.onBoundary f g hfg hy)
    obtain ⟨j,hj⟩ := mem_iUnion.mp (M.onBoundary g f (Ne.symm hfg) ⟨hy.2,hy.1⟩)
    obtain ⟨t,rfl⟩ := hi
    obtain ⟨s,hs⟩ := hj
    simp only [comp_apply]
    rw [side,← hs,side]
    rcases M.apart _ _ _ _ hs with ⟨he,ht⟩ | ⟨hs',ht'⟩
    · rw [he,ht]
    · rw [ends _ _ ht',ends _ _ hs']
  have cq : Continuous q := AddCircle.continuous_mk' _
  obtain ⟨H,ct,hH⟩ := paste_finite M.face M.closed (fun f => q ∘ k f)
    (fun f => cq.comp (k f).continuous) agree
  rw [M.cover] at ct
  refine ⟨⟨H,continuousOn_univ.mp ct⟩,fun e t => ?_⟩
  obtain ⟨f,i,rfl⟩ := M.allEdges e
  exact (hH f (M.side_in_face f i (mem_range_self t))).trans (side f i t)

/-- The local integral primitives on the individual faces produce a global real
primitive on vertices by the covering-space lifting property. -/
theorem exact_of_primitive [Fintype F] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (grad : M.Primitive w p) :
    ∃ g : V → ℝ, ∀ e, g (M.dst e) - g (M.src e) = (w e : ℝ) := by
  obtain ⟨H,hH⟩ := M.circle_map grad
  let q : ℝ → AddCircle (1 : ℝ) := fun x => (x : AddCircle (1 : ℝ))
  have cov : IsCoveringMap q := AddCircle.isCoveringMap_coe (1 : ℝ)
  let y₀ := Classical.arbitrary Y
  obtain ⟨a,ha⟩ : ∃ a, q a = H y₀ := QuotientAddGroup.mk_surjective (H y₀)
  obtain ⟨G,⟨_,pr⟩,_⟩ := cov.existsUnique_continuousMap_lifts H y₀ a ha
  have pr' (y : Y) : q (G y) = H y := congrFun pr y
  refine ⟨G ∘ M.vertex,fun e => ?_⟩
  have ini : q (G (M.edge e 0)) = 0 := by rw [pr',hH]; simp
  have eq : (G ∘ M.edge e) = (fun t : unitInterval => G (M.edge e 0) + w e * t.val) := by
    refine cov.eq_of_comp_eq (G.continuous.comp (M.edge_ct e))
      (continuous_const.add (continuous_const.mul continuous_subtypeVal)) ?_ 0 (by simp)
    funext t
    simp only [comp_apply]
    rw [pr',hH]
    change _ = ((G (M.edge e 0) + (w e : ℝ) * t.val : ℝ) : AddCircle (1 : ℝ))
    unfold q at ini
    rw [AddCircle.coe_add,ini,zero_add]
  have endpt : G (M.vertex (M.dst e)) = G (M.vertex (M.src e)) + (w e : ℝ) := by
    simpa [M.left,M.right] using congrFun eq 1
  simp [endpt]

private theorem anchored_zero (grad : M.Primitive 0 p)
    (anchor : ∀ f, p ⟨f,M.base f⟩ = 0) : p = 0 := by
  funext ⟨f,i⟩
  let _ := M.finite f
  obtain ⟨H,hH⟩ := M.extend_sides grad f
  let S := ⋃ j, range (M.edge (M.side f j))
  let T := range (fun j => (p ⟨f,M.init f j⟩ : ℝ))
  have he (j : M.corner f) (t : unitInterval) :
      H (M.edge (M.side f j) t) = (p ⟨f,M.init f j⟩ : ℝ) := by simp [hH]
  have hm : MapsTo H S T := by
    intro y hy
    obtain ⟨j,⟨t,rfl⟩⟩ := mem_iUnion.mp hy
    exact ⟨j,(he j t).symm⟩
  have ht : IsDiscrete T := (Set.finite_range _).isDiscrete
  obtain ⟨u,_,hu⟩ := (M.connected f).eqOn_const_of_mapsTo ht H.continuous.continuousOn hm
    ⟨_,mem_range_self (M.base f)⟩
  have all (v : M.corner f) : (p ⟨f,v⟩ : ℝ) = u := by
    obtain ⟨j,hj⟩ := M.vertices f v
    have hj' : (p ⟨f,M.init f j⟩ : ℝ) = u :=
      (he j 0).symm.trans (hu (mem_iUnion.mpr ⟨j,mem_range_self (0 : unitInterval)⟩))
    rcases hj with rfl|rfl
    · exact hj'
    · have eq := sub_eq_zero.mp (show p ⟨f,M.term f j⟩ - p ⟨f,M.init f j⟩ = 0 from grad f j)
      rw [eq,hj']
  have eq : p ⟨f,i⟩ = p ⟨f,M.base f⟩ := by
    exact_mod_cast (all i).trans (all (M.base f)).symm
  exact eq.trans (anchor f)

end Primitives

section LinearAlgebra
variable [DecidableEq V] [Fintype E]

private def divergence (w : E → ℤ) (v : V) : ℤ :=
  ∑ e, ((if M.dst e = v then w e else 0) - (if M.src e = v then w e else 0))

private theorem divergence_add (w z : E → ℤ) (v : V) :
    M.divergence (w + z) v = M.divergence w v + M.divergence z v := by
  unfold divergence
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [Pi.add_apply]
  split_ifs <;> ring

private theorem divergence_smul (a : ℤ) (w : E → ℤ) (v : V) :
    M.divergence (a • w) v = a * M.divergence w v := by
  unfold divergence
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [Pi.smul_apply,smul_eq_mul]
  split_ifs <;> ring

private theorem sum_divergence [Fintype V] (w : E → ℤ) (g : V → ℝ) :
    ∑ v, (M.divergence w v : ℝ) * g v =
    ∑ e, (w e : ℝ) * (g (M.dst e) - g (M.src e)) := by
  simp only [divergence,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp [Int.cast_ite,sub_mul,Finset.sum_sub_distrib,ite_mul,mul_sub]

/-- For each side record the residual of its primitive equation, for each face
record the potential at one corner, and for each vertex record the divergence
plus a common scalar. Summing divergences recovers the scalar. In the kernel,
the cochain is both exact and divergence-free and hence has zero energy. -/
private def equations :
    ((E → ℤ) × ((Σ f, M.corner f) → ℤ) × ℤ) →ₗ[ℤ]
      (((Σ f, M.corner f) → ℤ) × (F → ℤ) × (V → ℤ)) where
  toFun x := (fun i =>
      x.2.1 ⟨i.1,M.term i.1 i.2⟩ - x.2.1 ⟨i.1,M.init i.1 i.2⟩ - x.1 (M.side i.1 i.2),
    fun f => x.2.1 ⟨f,M.base f⟩, fun v => M.divergence x.1 v + x.2.2)
  map_add' x y := by
    ext <;> simp [divergence_add] <;> ring
  map_smul' a x := by
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply,divergence_smul] <;> simp <;> ring

variable [Fintype V] [Fintype F] [Nonempty V] [CompactSpace Y] [T2Space Y]
  [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]

private theorem equations_injective : Injective M.equations := by
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  rintro ⟨w,p,m⟩ h
  rw [Submodule.mem_bot]
  have eq := LinearMap.mem_ker.mp h
  have grad : M.Primitive w p := by
    intro f i
    exact sub_eq_zero.mp (congrFun (congrArg Prod.fst eq) ⟨f,i⟩)
  have anchor (f : F) : p ⟨f,M.base f⟩ = 0 :=
    congrFun (congrArg (fun z => z.2.1) eq) f
  have div (v : V) : M.divergence w v = -m :=
    eq_neg_of_add_eq_zero_left (congrFun (congrArg (fun z => z.2.2) eq) v)
  have zero : m = 0 := by
    have hsum := M.sum_divergence w (fun _ => 1)
    have hcard : (Fintype.card V : ℝ) ≠ 0 := by positivity
    simpa [div,hcard] using hsum
  subst m
  obtain ⟨g,hg⟩ := M.exact_of_primitive grad
  have hsum : ∑ e, (w e : ℝ) ^ 2 = 0 := by
    simpa [div,hg,pow_two] using (M.sum_divergence w g).symm
  have hw : w = 0 := by
    funext e
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i : ℝ))).mp
      hsum e (Finset.mem_univ e)
    simpa using he
  subst w
  have hp := M.anchored_zero grad anchor
  subst p
  rfl

end LinearAlgebra

/-- Euler bound for a finite regular polygonal dissection of a disk. The proof
also applies to any compact Hausdorff simply connected locally path connected
space carrying such a dissection. -/
theorem euler [Fintype V] [Fintype E] [Fintype F] [Nonempty V] [CompactSpace Y] [T2Space Y]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] (M : DiskCells Y V E F) :
    Fintype.card E + 1 ≤ Fintype.card V + Fintype.card F := by
  classical
  let _ := M.finite
  have h := LinearMap.finrank_le_finrank_of_injective M.equations_injective
  simp only [Module.finrank_prod,Module.finrank_self,Module.finrank_pi] at h
  omega

end DiskCells
end RiemannSurface.Flat.Mesh
