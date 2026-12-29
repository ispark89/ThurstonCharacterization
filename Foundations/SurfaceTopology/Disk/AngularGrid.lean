/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.CircleIncidence
public import Foundations.SurfaceTopology.Disk.PairedMesh

@[expose] public section
open Set Function Metric Topology Surface
open scoped unitInterval
noncomputable section
namespace Surface.Disk

/-- The parameter neighborhoods of equally spaced vertices are pairwise
disjoint even at the cyclic wrap-around. -/
theorem circleGrid_windows_disjoint {n : ℕ} (hn : 1 < n) :
    Pairwise (fun i j : Fin n => Disjoint
      (circleGrid n '' Ioo ((i.val:ℝ)-1/4) ((i.val:ℝ)+1/4))
      (circleGrid n '' Ioo ((j.val:ℝ)-1/4) ((j.val:ℝ)+1/4))) := by
  intro i j ne
  refine disjoint_left.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  obtain ⟨m,hm⟩ := circleGrid_eq (by omega : 0 < n) eq
  let k : ℤ := (i.val:ℤ) + m*(n:ℤ) - (j.val:ℤ)
  have hk : (k:ℝ) = (y-(j.val:ℝ))-(x-(i.val:ℝ)) := by
    dsimp [k]
    push_cast
    linarith
  have lo : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℝ) < k by linarith [hx.1,hx.2,hy.1,hy.2])
  have hi : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith [hx.1,hx.2,hy.1,hy.2])
  have k0 : k = 0 := by omega
  have m' : (j.val:ℤ) = (i.val:ℤ) + m*(n:ℤ) := by dsimp [k] at k0; omega
  have mod := congrArg (fun x : ℤ => x % n) m'
  have il : (i.val:ℤ) < n := by exact_mod_cast i.isLt
  have jl : (j.val:ℤ) < n := by exact_mod_cast j.isLt
  rw [Int.add_emod,Int.mul_emod,Int.emod_self,mul_zero,Int.zero_emod,add_zero,
    Int.emod_emod,Int.emod_eq_of_lt (by positivity) il,Int.emod_eq_of_lt (by positivity) jl] at mod
  exact ne (Fin.ext (by exact_mod_cast mod.symm))

theorem circleGrid_isOpenMap {n : ℕ} (hn : 0 < n) : IsOpenMap (circleGrid n) := by
  have c : (2*Real.pi/(n:ℝ)) ≠ 0 := by positivity
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (2*Real.pi/(n:ℝ)) c
  have eq : circleGrid n = Circle.exp ∘ e := by
    funext x
    change Circle.exp (2*Real.pi*x/n) = Circle.exp ((2*Real.pi/n)*x)
    congr 1; ring
  rw [eq]
  exact Circle.isCoveringMap_exp.isOpenMap.comp e.isOpenMap

/-- In the fixed angular coordinate the arcs and slightly enlarged sectors
can all be chosen arbitrarily small. The bound is uniform over the grid,
including sectors straddling the cyclic parameter cut. -/
theorem arbitrarily_small_angular_grid (r : ℝ) (rp : 0 < r) :
    ∃ n : ℕ, 2 < n ∧
      ∀ i : Fin n, ∀ z ∈ circleGrid n '' Ioo ((i.val:ℝ)-1/2) ((i.val:ℝ)+3/2),
        ∀ w ∈ circleGrid n '' Ioo ((i.val:ℝ)-1/2) ((i.val:ℝ)+3/2), dist z w ≤ r := by
  let f (x : ℝ) := Circle.exp (2*Real.pi*x)
  have cf : Continuous f := Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  have uf := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-1:ℝ) 2) cf.continuousOn
  obtain ⟨δ,dp,du⟩ := Metric.uniformContinuousOn_iff.mp uf r rp
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2/δ) 2)
  have n2 : (2:ℝ) < n := (le_max_right _ _).trans_lt hn
  have n2' : 2 < n := by exact_mod_cast n2
  have nd : 2/δ < n := (le_max_left _ _).trans_lt hn
  have nv : 0 < (n:ℝ) := by linarith
  refine ⟨n,n2',?_⟩
  intro i z hz w hw
  obtain ⟨x,hx,rfl⟩ := hz
  obtain ⟨y,hy,rfl⟩ := hw
  have il : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  have i0 : 0 ≤ (i.val:ℝ) := by positivity
  have a (t : ℝ) (ht : t ∈ Ioo ((i.val:ℝ)-1/2) ((i.val:ℝ)+3/2)) :
      t/(n:ℝ) ∈ Icc (-1:ℝ) 2 := ⟨(le_div_iff₀ nv).mpr (by linarith [ht.1]),
        (div_le_iff₀ nv).mpr (by linarith [ht.2])⟩
  have dst : dist (x/(n:ℝ)) (y/(n:ℝ)) < δ := by
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos nv]
    apply (div_lt_iff₀ nv).mpr
    have h := (div_lt_iff₀ dp).mp nd
    exact (abs_lt.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩ : |x-y| < 2).trans (by simpa [mul_comm] using h)
  have eq (t : ℝ) : circleGrid n t = f (t/n) := by
    unfold circleGrid f
    congr 1; ring
  rw [eq,eq]
  exact (du _ (a x hx) _ (a y hy) dst).le

/-- Disjoint open vertex windows and compactly contained, small sector
windows are available simultaneously. -/
theorem small_grid_windows (r : ℝ) (rp : 0 < r) :
    ∃ n : ℕ, 2 < n ∧ ∃ W K : Fin n → Set Circle,
      (∀ i, IsOpen (W i) ∧ IsPathConnected (W i) ∧ circleGrid n i.val ∈ W i) ∧
      Pairwise (fun i j => Disjoint (W i) (W j)) ∧
      (∀ i, IsOpen (K i) ∧ IsPathConnected (K i) ∧
        ∀ z ∈ K i, ∀ w ∈ K i, dist z w ≤ r) ∧
      ∀ i, circleGrid n '' Icc ((i.val:ℝ)-1/4) ((i.val:ℝ)+5/4) ⊆ K i := by
  obtain ⟨n,hn,diam⟩ := arbitrarily_small_angular_grid r rp
  let W (i : Fin n) := circleGrid n '' Ioo ((i.val:ℝ)-1/4) ((i.val:ℝ)+1/4)
  let K (i : Fin n) := circleGrid n '' Ioo ((i.val:ℝ)-1/2) ((i.val:ℝ)+3/2)
  have c : Continuous (circleGrid n) := Circle.exp.continuous.comp (by fun_prop)
  have o := circleGrid_isOpenMap (by omega : 0 < n)
  refine ⟨n,hn,W,K,fun i => ⟨o _ isOpen_Ioo,?_ ,⟨_,⟨by linarith,by linarith⟩,rfl⟩⟩,
    circleGrid_windows_disjoint (by omega),fun i => ⟨o _ isOpen_Ioo,?_,diam i⟩,?_⟩
  · exact (convex_Ioo _ _).isPathConnected (nonempty_Ioo.mpr (by linarith)) |>.image c
  · exact (convex_Ioo _ _).isPathConnected (nonempty_Ioo.mpr (by linarith)) |>.image c
  · exact fun i => image_mono (fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩)

end Surface.Disk
end
