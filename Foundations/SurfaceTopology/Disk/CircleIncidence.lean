/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.IncidentSkeleton
public import Foundations.SurfaceTopology.Disk.TwoCellBicollar
public import Foundations.SurfaceTopology.Disk.StripCorridor

@[expose] public section
open Set Function Topology Metric Surface Thurston Thurston.Sphere
open scoped unitInterval OnePoint
noncomputable section
namespace Surface.Disk

/-- A uniformly subdivided circle, usable with arbitrarily many
prescribed marked vertices. -/
def circleGrid (n : ℕ) (x : ℝ) : Circle := Circle.exp (2 * Real.pi * x / n)

theorem circleGrid_eq {n : ℕ} (hn : 0 < n) {x y : ℝ}
    (h : circleGrid n x = circleGrid n y) :
    ∃ m : ℤ, x = y + (m:ℝ) * n := by
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp h
  refine ⟨m,?_⟩
  have ne : (n:ℝ) ≠ 0 := by positivity
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [ne] at hm
  simpa [mul_comm] using hm

def circleGridArc (n : ℕ) (i : Fin n) :
    Path (circleGrid n i.val) (circleGrid n (i.val+1:ℝ)) where
  toFun t := circleGrid n ((i.val:ℝ)+t.val)
  continuous_toFun := Circle.exp.continuous.comp (by fun_prop)
  source' := by simp [circleGrid]
  target' := rfl

theorem circleGridArc_injective {n : ℕ} (hn : 1 < n) (i : Fin n) :
    Injective (circleGridArc n i) := by
  intro s t he
  obtain ⟨m,hm⟩ := circleGrid_eq (by omega : 0 < n) he
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have nz : m = 0 := by
    by_contra h
    have mabs : (m:ℝ) ≤ -1 ∨ 1 ≤ (m:ℝ) := by
      have h' : m ≤ -1 ∨ 1 ≤ m := by omega
      exact h'.imp (by exact_mod_cast ·) (by exact_mod_cast ·)
    rcases mabs with l|r
    · nlinarith [s.property.1,t.property.2,s.property.2,t.property.1]
    · nlinarith [s.property.1,t.property.2,s.property.2,t.property.1]
  rw [nz,Int.cast_zero,zero_mul,add_zero] at hm
  exact Subtype.ext (by linarith)

theorem circleGridArc_interior_collision {n : ℕ} (hn : 1 < n) {i j : Fin n} {s t : I}
    (hs : 0 < s) (hs' : s < 1)
    (he : circleGridArc n i s = circleGridArc n j t) :
    i = j ∧ s = t := by
  obtain ⟨m,hm⟩ := circleGrid_eq (by omega : 0 < n) he
  let k : ℤ := (j.val:ℤ) + m*(n:ℤ) - (i.val:ℤ)
  have hk : (k:ℝ) = s.val-t.val := by
    dsimp [k]
    push_cast
    linarith
  have hs0 : 0 < s.val := hs
  have hs1 : s.val < 1 := hs'
  have hkl : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℝ) < k by linarith [t.property.2])
  have hkr : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith [t.property.1])
  have k0 : k = 0 := by omega
  have st : s = t := Subtype.ext (by rw [k0,Int.cast_zero] at hk; linarith)
  have mi : (i.val:ℤ) = (j.val:ℤ) + m*(n:ℤ) := by
    dsimp [k] at k0
    omega
  have imod := congrArg (fun x : ℤ => x % n) mi
  have il : (i.val:ℤ) < n := by exact_mod_cast i.isLt
  have jl : (j.val:ℤ) < n := by exact_mod_cast j.isLt
  rw [Int.add_emod,Int.mul_emod,Int.emod_self,mul_zero,Int.zero_emod,add_zero,
    Int.emod_emod,Int.emod_eq_of_lt (by positivity) il,Int.emod_eq_of_lt (by positivity) jl] at imod
  exact ⟨Fin.ext (by exact_mod_cast imod),st⟩

theorem circleGridArc_cover {n : ℕ} (hn : 1 < n) (z : Circle) :
    ∃ i : Fin n, z ∈ range (circleGridArc n i) := by
  let θ := (z:ℂ).arg
  let r := if θ < 0 then θ + 2*Real.pi else θ
  have lo : 0 ≤ r := by
    dsimp [r]
    split
    · linarith [Complex.neg_pi_lt_arg (z:ℂ),Real.pi_pos]
    · linarith
  have hi : r < 2*Real.pi := by
    dsimp [r]
    split
    · linarith
    · linarith [Complex.arg_le_pi (z:ℂ),Real.pi_pos]
  have expR : Circle.exp r = z := by
    dsimp [r]
    split
    · exact (Circle.exp_eq_exp.mpr ⟨1,by norm_num [θ]⟩).trans (Circle.exp_arg z)
    · exact Circle.exp_arg z
  let u := n * r / (2*Real.pi)
  have hp : 0 < 2*Real.pi := by positivity
  have hn' : (0:ℝ) < n := by positivity
  have u0 : 0 ≤ u := div_nonneg (mul_nonneg hn'.le lo) hp.le
  have un : u < n := (div_lt_iff₀ hp).mpr (mul_lt_mul_of_pos_left hi hn')
  let k := ⌊u⌋
  have k0 : 0 ≤ k := Int.floor_nonneg.mpr u0
  have kn : k < (n:ℤ) := Int.floor_lt.mpr (by exact_mod_cast un)
  let i : Fin n := ⟨k.toNat,by omega⟩
  have ki : (i.val:ℝ) = k := by
    exact_mod_cast Int.toNat_of_nonneg k0
  let t : I := ⟨u-k,sub_nonneg.mpr (Int.floor_le u),by linarith [Int.lt_floor_add_one u]⟩
  refine ⟨i,t,?_⟩
  change Circle.exp (2*Real.pi*((i.val:ℝ)+t.val)/n) = z
  rw [ki,show (k:ℝ)+t.val = u by dsimp [t]; ring]
  have e : 2*Real.pi*u/n = r := by dsimp [u]; field_simp
  rw [e,expR]

/-- The grid transported into any Hausdorff space by an embedded
circle gives a finite vertex-edge skeleton. -/
theorem circleGrid_incident_skeleton {S : Type} [TopologicalSpace S] [T2Space S]
    {n : ℕ} (hn : 1 < n) {f : Circle → S} (cf : Continuous f) (fi : Injective f) :
    ∃ G : IncidentSkeleton (range f), ∀ i : Fin n, f (circleGrid n i.val) ∈ G.V := by
  classical
  let x (i : Fin n) := f (circleGrid n i.val)
  let y (i : Fin n) := f (circleGrid n (i.val+1:ℝ))
  let a (i : Fin n) := (circleGridArc n i).map cf
  let V := range x ∪ range y
  have ia (i : Fin n) : Injective (a i) := fi.comp (circleGridArc_injective hn i)
  have hit (i j : Fin n) (s t : I) (hs : 0 < s) (hs' : s < 1) (eq : a i s = a j t) :
      i = j ∧ s = t := circleGridArc_interior_collision hn hs hs' (fi eq)
  have vmem (i : Fin n) {z : S} (hz : z ∈ V) (hz' : z ∈ range (a i)) :
      z ∈ ({x i,y i} : Set S) := by
    obtain ⟨s,rfl⟩ := hz'
    by_cases s0 : s = 0
    · exact Or.inl ((congrArg (a i) s0).trans (a i).source)
    by_cases s1 : s = 1
    · exact Or.inr ((congrArg (a i) s1).trans (a i).target)
    have sl : 0 < s := lt_of_le_of_ne bot_le (Ne.symm s0)
    have sr : s < 1 := lt_of_le_of_ne le_top s1
    rcases hz with ⟨j,hj⟩|⟨j,hj⟩
    · exact (s0 (hit i j s 0 sl sr (hj.symm.trans (a j).source.symm)).2).elim
    · exact (s1 (hit i j s 1 sl sr (hj.symm.trans (a j).target.symm)).2).elim
  have pair (i j : Fin n) (ne : i ≠ j) : range (a i) ∩ range (a j) ⊆ {x i,y i} ∩ {x j,y j} := by
    have side (i j : Fin n) (ne : i ≠ j) {z : S} (hi : z ∈ range (a i)) (hj : z ∈ range (a j)) :
        z ∈ ({x i,y i} : Set S) := by
      obtain ⟨s,rfl⟩ := hi
      obtain ⟨t,et⟩ := hj
      by_cases s0 : s = 0
      · exact Or.inl ((congrArg (a i) s0).trans (a i).source)
      by_cases s1 : s = 1
      · exact Or.inr ((congrArg (a i) s1).trans (a i).target)
      exact (ne (hit i j s t (lt_of_le_of_ne bot_le (Ne.symm s0))
        (lt_of_le_of_ne le_top s1) et.symm).1).elim
    exact fun z h => ⟨side i j ne h.1 h.2,side j i (Ne.symm ne) h.2 h.1⟩
  have distinct : Injective (fun i => range (a i)) := by
    intro i j eq
    let m : I := ⟨1/2,by norm_num,by norm_num⟩
    change range (a i) = range (a j) at eq
    obtain ⟨t,ht⟩ := (show a i m ∈ range (a j) from eq ▸ mem_range_self m)
    exact (hit i j m t (by change (0:ℝ) < 1/2; norm_num)
      (by change (1/2:ℝ) < 1; norm_num) ht.symm).1
  refine ⟨⟨V,(finite_range x).union (finite_range y),Fin n,inferInstance,x,y,a,ia,
    fun j => ⟨Or.inl (mem_range_self j),Or.inr (mem_range_self j)⟩,
    fun j _ h => vmem j h.1 h.2,pair,distinct,?_⟩,fun i => Or.inl (mem_range_self i)⟩
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨i,t,ht⟩ := circleGridArc_cover hn w
    exact Or.inr (mem_iUnion.mpr ⟨i,t,congrArg f ht⟩)
  · rintro ((⟨i,rfl⟩|⟨i,rfl⟩)|h)
    · exact mem_range_self _
    · exact mem_range_self _
    · obtain ⟨i,t,rfl⟩ := mem_iUnion.mp h
      exact mem_range_self _

/-- In a two-cell decomposition the frontiers coincide. -/
theorem two_cells_frontier_eq {S : Type} [TopologicalSpace S] [T2Space S]
    (D : Bool → IsotopyCell S) (cv : ∀ z : S, ∃ i, z ∈ (D i).A)
    (ov : ∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A) :
    frontier (D false).A = frontier (D true).A := by
  have sub (i j : Bool) (ne : i ≠ j) : frontier (D i).A ⊆ frontier (D j).A := by
    intro z hz
    have zi : z ∈ (D i).A := (D i).closed.closure_subset hz.1
    have zj : z ∈ (D j).A := by
      by_contra h
      apply hz.2
      refine mem_interior.mpr ⟨(D j).Aᶜ,?_,(D j).closed.isOpen_compl,h⟩
      intro w hw
      obtain ⟨k,hk⟩ := cv w
      have e : k = i := by cases k <;> cases i <;> cases j <;> simp_all
      exact e ▸ hk
    exact (ov i j ne ⟨zi,zj⟩).2
  exact Subset.antisymm (sub false true (by decide)) (sub true false (by decide))

/-- The genus-zero marked decomposition has a genuine finite graph
on its common boundary, with every mark itself a vertex. -/
theorem marked_sphere_cell_decomposition_with_incidence {S : Type} [TopologicalSpace S]
    [T2Space S] {P : Set S} (fin : P.Finite) (sphere : Nonempty (S ≃ₜ Y)) :
    ∃ D : Bool → IsotopyCell S,
      (∀ x : S, ∃ i, x ∈ (D i).A) ∧
      (∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A) ∧
      ∀ i, P ⊆ frontier (D i).A ∧
        ∃ G : IncidentSkeleton (⋃ i, frontier (D i).A), P ⊆ G.V ∧ G.HasEdgeStrips := by
  classical
  let := fin.fintype
  obtain ⟨D,cv,ov,bd⟩ := sphere_two_cells
  let a := (D false).boundary_jordan.some.symm
  let f : Circle → Y := Subtype.val ∘ a
  have cf : Continuous f := continuous_subtypeVal.comp a.continuous
  have fi : Injective f := Subtype.val_injective.comp a.injective
  have fr : range f = frontier (D false).A := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact (a w).property
    · intro hz
      obtain ⟨w,hw⟩ := a.surjective ⟨z,hz⟩
      exact ⟨w,congrArg Subtype.val hw⟩
  have fb := two_cells_frontier_eq D cv ov
  let n := Fintype.card P + 2
  have hn : 1 < n := by dsimp [n]; omega
  let e := Fintype.equivFin P
  let j (i : P) : Fin n := ⟨(e i).val,by dsimp [n]; have h := (e i).isLt; omega⟩
  have ji : Injective j := fun i k h => e.injective (Fin.ext (congrArg (fun x : Fin n => x.val) h))
  have grid : Injective (fun i : Fin n => circleGrid n i.val) := by
    intro i j eq
    apply Fin.ext
    have hpos : (0:ℝ) < n := by positivity
    have mem (i : Fin n) : 2*Real.pi*(i.val:ℝ)/n ∈ Ico 0 (2*Real.pi) := by
      refine ⟨by positivity,(div_lt_iff₀ hpos).mpr ?_⟩
      have h : (i.val:ℝ) < n := by exact_mod_cast i.isLt
      nlinarith [Real.pi_pos]
    have h := Circle.exp_injOn_Ico (by linarith) (mem i) (mem j) eq
    have h' : (i.val:ℝ) = j.val := by
      apply mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity)
      exact (div_left_inj₀ hpos.ne').mp h
    exact_mod_cast h'
  let v (i : P) := f (circleGrid n (j i).val)
  have vi : Injective v := fi.comp (grid.comp ji)
  let h := sphere.some
  obtain ⟨k,_,place⟩ := positive_matching (fun i : P => h i.val) v
    (h.injective.comp Subtype.val_injective) vi
  let H := h.trans k
  let C (i : Bool) := (D i).pull H
  have me (x : S) (i : Bool) : x ∈ (C i).A ↔ H x ∈ (D i).A := by
    change x ∈ H.symm '' (D i).A ↔ _
    rw [Homeomorph.image_symm]
    rfl
  have fm (x : S) (i : Bool) : x ∈ frontier (C i).A ↔ H x ∈ frontier (D i).A := by
    change x ∈ frontier (H.symm '' (D i).A) ↔ _
    rw [← H.symm.image_frontier,Homeomorph.image_symm]
    rfl
  let g := H.symm ∘ f
  have rg : range g = ⋃ i, frontier (C i).A := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact mem_iUnion.mpr ⟨false,(fm _ _).mpr (by change H (H.symm (f w)) ∈ _; rw [H.apply_symm_apply,← fr]; exact mem_range_self _)⟩
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      have hf := (fm z i).mp hi
      cases i
      · rw [← fr] at hf
        obtain ⟨w,hw⟩ := hf
        exact ⟨w,by change H.symm (f w) = z; rw [hw,H.symm_apply_apply]⟩
      · rw [← fb,← fr] at hf
        obtain ⟨w,hw⟩ := hf
        exact ⟨w,by change H.symm (f w) = z; rw [hw,H.symm_apply_apply]⟩
  obtain ⟨G,vertices⟩ := circleGrid_incident_skeleton hn (H.symm.continuous.comp cf) (H.symm.injective.comp fi)
  have mv (z : S) (hz : z ∈ P) : z = g (circleGrid n (j ⟨z,hz⟩).val) := by
    apply H.injective
    rw [show H (g (circleGrid n (j ⟨z,hz⟩).val)) = v ⟨z,hz⟩ from H.apply_symm_apply _]
    exact place ⟨z,hz⟩
  refine ⟨C,?_,?_,?_⟩
  · intro z
    obtain ⟨i,hi⟩ := cv (H z)
    exact ⟨i,(me z i).mpr hi⟩
  · intro i j ne z hz
    have h := ov i j ne ⟨(me z i).mp hz.1,(me z j).mp hz.2⟩
    exact ⟨(fm z i).mpr h.1,(fm z j).mpr h.2⟩
  · intro i
    refine ⟨?_,?_⟩
    · intro z hz
      apply (fm z i).mpr
      have h : H z ∈ range f := ⟨circleGrid n (j ⟨z,hz⟩).val,(place ⟨z,hz⟩).symm⟩
      rw [fr] at h
      cases i
      · exact h
      · exact fb ▸ h
    · let G' : IncidentSkeleton (⋃ i, frontier (C i).A) :=
        { G with cover := rg.symm.trans G.cover }
      refine ⟨G',fun z hz => (mv z hz).symm ▸ vertices (j ⟨z,hz⟩),?_⟩
      have seamC : frontier (C false).A = frontier (C true).A := by
        ext z
        rw [fm,fb,← fm]
      have coverlap : (C false).A ∩ (C true).A ⊆
          frontier (C false).A ∩ frontier (C true).A := by
        intro z hz
        have h := ov false true (by decide) ⟨(me z false).mp hz.1,(me z true).mp hz.2⟩
        exact ⟨(fm z false).mpr h.1,(fm z true).mpr h.2⟩
      have bic := two_cell_bicollar (C false) (C true) seamC coverlap
      intro k
      apply edge_strip_of_bicollar (G'.a k) (G'.inj k) _ bic
      intro z hz
      have h : z ∈ ⋃ i, frontier (C i).A := G'.cover.symm ▸ Or.inr (mem_iUnion.mpr ⟨k,hz⟩)
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      cases i
      · exact hi
      · exact seamC.symm ▸ hi

end Surface.Disk
end

@[expose] public section
open Set Function Topology Surface Thurston
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Gardiner
open Surface.Disk Surface.FiniteType Quasiconformal.Rings
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
  UniformizedSurface.topology UniformizedSurface.hausdorff
  UniformizedSurface.charted UniformizedSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S] {P : Set S}

/-- Every marked surface of finite type has a finite closed disk
decomposition whose skeleton is a finite embedded graph without
duplicate edges, and with all marks on the skeleton among its
vertices. All remaining marks are the specified cell centers. -/
theorem marked_cell_decomposition_with_incidence_of_genus
    (M : MarkedRiemannSurface S P) (fin : P.Finite) {g : ℕ}
    (genus : HasTopologicalGenus S g) :
    ∃ (ι : Type) (_ : Finite ι) (D : ι → IsotopyCell S),
      (∀ x : S, ∃ i, x ∈ (D i).A) ∧
      (∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A) ∧
      (∀ i (y : (D i).A), y.val ∈ P →
        y.val ∈ frontier (D i).A ∨ (D i).e.symm y = diskCenter) ∧
      ∃ G : IncidentSkeleton (⋃ i, frontier (D i).A),
        P ∩ (⋃ i, frontier (D i).A) ⊆ G.V ∧ G.HasEdgeStrips := by
  by_cases zero : g = 0
  · subst g
    obtain ⟨e,_,_⟩ := (Surface.External.spherical_uniformization finite_empty (M.remark ∅))
      ⟨rfl,Or.inr genus⟩
    obtain ⟨D,cv,ov,mark⟩ := marked_sphere_cell_decomposition_with_incidence fin ⟨M.f.trans e⟩
    obtain ⟨G,hG,gs⟩ := (mark false).2
    exact ⟨Bool,inferInstance,D,cv,ov,fun i y hy => Or.inl ((mark i).1 hy),G,inter_subset_left.trans hG,gs⟩
  · obtain ⟨ι,fi,D,cv,ov,mark,G,gs⟩ :=
      marked_cell_decomposition_with_incidence_positive_genus M fin genus (by omega)
    refine ⟨ι,fi,D,cv,ov,fun i y hy => Or.inr (mark i y hy),G,?_,gs⟩
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx.2
    let y : (D i).A := ⟨x,(D i).closed.closure_subset hi.1⟩
    have cy := mark i y hx.1
    have eq : (D i).e diskCenter = y := by rw [← cy,(D i).e.apply_symm_apply]
    have b : ((D i).e diskCenter).val ∈ frontier (D i).A := by rw [eq]; exact hi
    have bad := ((D i).boundary diskCenter).mp b
    norm_num [diskCenter] at bad

end Teichmuller.Gardiner
end
