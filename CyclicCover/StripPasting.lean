/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import CyclicCover.CyclicCylinderTopology
@[expose] public section
open Set Function Topology
noncomputable section
namespace Surface.Curves
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
abbrev Band := (Icc (0:ℝ) 1) × ℝ

def seam (i j : ℤ) (u v : Band) : Prop :=
  (i = j ∧ u = v) ∨
  (j = i+1 ∧ u.1.val = 1 ∧ v.1.val = 0 ∧ u.2 = v.2) ∨
  (i = j+1 ∧ u.1.val = 0 ∧ v.1.val = 1 ∧ u.2 = v.2)

structure Tiling (X : Type) [TopologicalSpace X] where
  p : ℤ → Band → X
  emb : ∀ i, IsClosedEmbedding (p i)
  lf : LocallyFinite fun i => range (p i)
  cover : ∀ x, ∃ i u, p i u = x
  glue : ∀ i j u v, p i u = p j v ↔ seam i j u v

namespace Tiling
variable (A : Tiling X) (B : Tiling Y)
def f (x : X) : Y :=
  B.p (A.cover x).choose (A.cover x).choose_spec.choose

theorem eval (i : ℤ) (u : Band) : A.f B (A.p i u) = B.p i u := by
  unfold f
  exact (B.glue _ _ _ _).mpr ((A.glue _ _ _ _).mp
    (A.cover (A.p i u)).choose_spec.choose_spec)

theorem cont : Continuous (A.f B) := by
  apply continuous_iff_isClosed.mpr
  intro s hs
  have eq : A.f B ⁻¹' s = ⋃ i, A.p i '' (B.p i ⁻¹' s) := by
    ext x
    constructor
    · obtain ⟨i,u,rfl⟩ := A.cover x
      simp only [mem_preimage,eval]
      exact fun h => mem_iUnion.mpr ⟨i,u,h,rfl⟩
    · intro h
      obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp h
      rw [mem_preimage,eval]
      exact hu
  rw [eq]
  exact (A.lf.subset (fun i => image_subset_range _ _)).isClosed_iUnion
    (fun i => (A.emb i).isClosedMap _ (hs.preimage (B.emb i).continuous))

theorem left : LeftInverse (B.f A) (A.f B) := by
  intro x
  obtain ⟨i,u,rfl⟩ := A.cover x
  rw [eval,eval]

def chart : X ≃ₜ Y :=
  ⟨⟨A.f B,B.f A,A.left B,B.left A⟩,A.cont B,B.cont A⟩

def tile (i : ℤ) (u : Band) : ℝ × ℝ := (i + u.1.val,u.2)

theorem tile_emb (i : ℤ) : IsClosedEmbedding (tile i) := by
  have h : IsClosedEmbedding (fun u : Band => (u.1.val,u.2)) :=
    isClosed_Icc.isClosedEmbedding_subtypeVal.prodMap (Homeomorph.refl ℝ).isClosedEmbedding
  exact ((Homeomorph.prodCongr (Homeomorph.addLeft (i:ℝ))
    (Homeomorph.refl ℝ)).isClosedEmbedding.comp h)

theorem tile_lf : LocallyFinite fun i => range (tile i) := by
  intro x
  refine ⟨Prod.fst ⁻¹' Ioo (x.1-1) (x.1+1),
    continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)),?_⟩
  apply (finite_Icc (⌊x.1⌋-2) (⌊x.1⌋+2)).subset
  intro i hi
  obtain ⟨_,⟨u,rfl⟩,h⟩ := hi
  change x.1-1 < (i:ℝ)+u.1.val ∧ (i:ℝ)+u.1.val < x.1+1 at h
  have a := Int.floor_le x.1
  have b := Int.lt_floor_add_one x.1
  have c := u.1.property.1
  have d := u.1.property.2
  constructor <;> norm_cast <;> apply Int.cast_le (R := ℝ) |>.mp <;> push_cast <;> linarith

def plane : Tiling (ℝ × ℝ) where
  p := tile
  emb := tile_emb
  lf := tile_lf
  cover x := by
    refine ⟨⌊x.1⌋,(⟨x.1-⌊x.1⌋,sub_nonneg.mpr (Int.floor_le _),
      by linarith [Int.lt_floor_add_one x.1]⟩,x.2),?_⟩
    simp [tile]
  glue i j u v := by
    simp only [tile,Prod.mk.injEq]
    constructor
    · rintro ⟨h,k⟩
      have a := u.1.property.1
      have b := u.1.property.2
      have c := v.1.property.1
      have d := v.1.property.2
      have m : i ≤ j+1 := by exact_mod_cast (show (i:ℝ) ≤ j+1 by linarith)
      have n : j ≤ i+1 := by exact_mod_cast (show (j:ℝ) ≤ i+1 by linarith)
      rcases lt_trichotomy i j with l|rfl|l
      · have q : j = i+1 := by omega
        subst j
        push_cast at h
        exact Or.inr (Or.inl ⟨rfl,by linarith,by linarith,k⟩)
      · exact Or.inl ⟨rfl,Prod.ext (Subtype.ext (by linarith)) k⟩
      · have q : i = j+1 := by omega
        subst i
        push_cast at h
        exact Or.inr (Or.inr ⟨rfl,by linarith,by linarith,k⟩)
    · rintro (⟨rfl,rfl⟩|⟨rfl,a,b,k⟩|⟨rfl,a,b,k⟩)
      · exact ⟨rfl,rfl⟩
      · simp [a,b,k]
      · simp [a,b,k]

theorem cylinder (d : X ≃ₜ X) (shift : ∀ i u, d (A.p i u) = A.p (i+1) u) :
    Nonempty (Quotient (deckOrbitRel d) ≃ₜ Circle × ℝ) := by
  let e := A.chart plane
  have ev (i : ℤ) (u : Band) : e (A.p i u) = tile i u := A.eval plane i u
  have step (x : X) : e (d x) = ((e x).1 + 1,(e x).2) := by
    obtain ⟨i,u,rfl⟩ := A.cover x
    rw [shift,ev,ev]
    simp [tile,add_right_comm]
  obtain ⟨H,_⟩ := deckOrbit_cylinder_of_line_translations d e
    (by intro x h; have t := step x; rw [h] at t
        have q := congrArg Prod.fst t
        simp at q)
    (by intro x; rw [step])
    (by intro x y _; rw [step,step]; simp)
  exact ⟨H⟩
end Tiling

/-- Only the original band is parametrized. The remaining charts and
all pairwise transition laws are derived from powers of the generator. -/
structure FundamentalBand (d : X ≃ₜ X) where
  b : Band → X
  emb : IsClosedEmbedding b
  join : ∀ t : ℝ, b (⟨1,by simp⟩,t) = d (b (⟨0,by simp⟩,t))
  adjacent : ∀ u v, b u = d (b v) → u.1.val = 1
  far : ∀ n : ℤ, 2 ≤ n → ∀ u v, b u ≠ (d^n) (b v)
  lf : LocallyFinite fun i : ℤ => range (fun u => (d^i) (b u))
  hits : ∀ x, ∃ i : ℤ, ∃ u, (d^i) (b u) = x

namespace FundamentalBand
variable {d : X ≃ₜ X} (D : FundamentalBand d)
theorem next (u v : Band) : D.b u = d (D.b v) ↔
    u.1.val = 1 ∧ v.1.val = 0 ∧ u.2 = v.2 := by
  constructor
  · intro h
    have a := D.adjacent u v h
    have hu : u = (⟨1,by simp⟩,u.2) := Prod.ext (Subtype.ext a) rfl
    have hv := D.emb.injective (d.injective ((D.join u.2).symm.trans
      ((congrArg D.b hu.symm).trans h)))
    exact ⟨a,congrArg (fun w : Band => w.1.val) hv.symm,by have t := congrArg Prod.snd hv; exact t⟩
  · rintro ⟨a,b,c⟩
    have hu : u = (⟨1,by simp⟩,u.2) := Prod.ext (Subtype.ext a) rfl
    have hv : v = (⟨0,by simp⟩,u.2) := Prod.ext (Subtype.ext b) c.symm
    exact (congrArg D.b hu).trans ((D.join u.2).trans (congrArg (d ∘ D.b) hv.symm))

theorem ordered {i j : ℤ} (h : i < j) (u v : Band) :
    (d^i) (D.b u) = (d^j) (D.b v) ↔
    j = i+1 ∧ u.1.val = 1 ∧ v.1.val = 0 ∧ u.2 = v.2 := by
  have eq : d^j = d^i * d^(j-i) := by rw [← zpow_add]; congr 1; omega
  rw [eq,Homeomorph.mul_apply,(d^i).injective.eq_iff]
  by_cases q : j = i+1
  · rw [show j-i = 1 by omega,zpow_one,D.next]
    simp [q]
  · exact iff_of_false (D.far _ (by omega) u v) (fun t => q t.1)

def tiling : Tiling X where
  p i u := (d^i) (D.b u)
  emb i := (d^i).isClosedEmbedding.comp D.emb
  lf := D.lf
  cover := D.hits
  glue i j u v := by
    rcases lt_trichotomy i j with h|rfl|h
    · rw [D.ordered h]
      simp [seam,ne_of_lt h,show i ≠ j+1 by omega]
    · simp [seam,D.emb.injective.eq_iff]
    · rw [eq_comm,D.ordered h]
      simp [seam,ne_of_gt h,show j ≠ i+1 by omega,eq_comm,and_assoc,and_comm,and_left_comm]

theorem shift (i : ℤ) (u : Band) :
    d (D.tiling.p i u) = D.tiling.p (i+1) u := by
  change d ((d^i) (D.b u)) = (d^(i+1)) (D.b u)
  rw [add_comm,zpow_add,zpow_one,Homeomorph.mul_apply]

def coordinates : X ≃ₜ ℝ × ℝ := D.tiling.chart Tiling.plane

theorem coordinates_apply (i : ℤ) (u : Band) :
    D.coordinates ((d^i) (D.b u)) = ((i:ℝ)+u.1.val,u.2) :=
  D.tiling.eval Tiling.plane i u

theorem translation (x : X) :
    D.coordinates (d x) = ((D.coordinates x).1+1,(D.coordinates x).2) := by
  obtain ⟨i,u,rfl⟩ := D.hits x
  have h : d ((d^i) (D.b u)) = (d^(i+1)) (D.b u) := D.shift i u
  rw [h,D.coordinates_apply,D.coordinates_apply]
  simp [add_right_comm]

include D in
theorem cylinder : Nonempty (Quotient (deckOrbitRel d) ≃ₜ Circle × ℝ) :=
  D.tiling.cylinder d D.shift

/-- No tiling hypotheses are needed for a parametrized slab of an
equivariant real function. The parametrization may distort its interior. -/
def ofSlab (h : X → ℝ) (ch : Continuous h) (step : ∀ x, h (d x) = h x + 1)
    (b : Band → X) (emb : IsClosedEmbedding b)
    (slab : range b = h ⁻¹' Icc (0:ℝ) 1)
    (edge : ∀ u, h (b u) = 1 → u.1.val = 1)
    (join : ∀ t : ℝ, b (⟨1,by simp⟩,t) = d (b (⟨0,by simp⟩,t))) :
    FundamentalBand d := by
  have iter (i : ℤ) (x : X) : h ((d^i) x) = h x + i := by
    induction i using Int.induction_on generalizing x with
    | zero => simp
    | succ n ih =>
      rw [zpow_add_one,Homeomorph.mul_apply,ih,step]
      push_cast
      ring
    | pred n ih =>
      have a := step (d⁻¹ x)
      rw [Homeomorph.inv_apply,d.apply_symm_apply] at a
      rw [zpow_sub_one,Homeomorph.mul_apply,ih,Homeomorph.inv_apply]
      push_cast
      linarith
  have bounds (u : Band) : 0 ≤ h (b u) ∧ h (b u) ≤ 1 := by
    have a : b u ∈ range b := mem_range_self u
    rw [slab] at a
    exact a
  refine ⟨b,emb,join,?_,?_,?_,?_⟩
  · intro u v e
    apply edge
    have a := bounds u
    have c := bounds v
    have t := congrArg h e
    rw [step] at t
    linarith
  · intro n hn u v e
    have a := bounds u
    have c := bounds v
    have t := congrArg h e
    rw [iter] at t
    have m : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · intro x
    refine ⟨h ⁻¹' Ioo (h x-1) (h x+1),
      ch.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)),?_⟩
    apply (finite_Icc (⌊h x⌋-2) (⌊h x⌋+2)).subset
    intro i hi
    obtain ⟨_,⟨u,rfl⟩,a⟩ := hi
    change h x-1 < h ((d^i) (b u)) ∧ h ((d^i) (b u)) < h x+1 at a
    rw [iter] at a
    have l := Int.floor_le (h x)
    have r := Int.lt_floor_add_one (h x)
    have c := bounds u
    constructor <;> apply Int.cast_le (R := ℝ) |>.mp <;> push_cast <;> linarith
  · intro x
    let i := ⌊h x⌋
    have a : (d^(-i)) x ∈ range b := by
      rw [slab,mem_preimage,mem_Icc,iter,Int.cast_neg]
      dsimp [i]
      constructor <;> linarith [Int.floor_le (h x),Int.lt_floor_add_one (h x)]
    obtain ⟨u,hu⟩ := a
    exact ⟨i,u,by rw [hu,← Homeomorph.mul_apply,← zpow_add]; simp⟩
end FundamentalBand
end Surface.Curves
end
#print axioms Surface.Curves.FundamentalBand.ofSlab
#print axioms Surface.Curves.FundamentalBand.translation
#print axioms Surface.Curves.FundamentalBand.cylinder
