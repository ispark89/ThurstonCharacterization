/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.AngularGrid

@[expose] public section
open Set Function Metric Topology Surface
open scoped unitInterval
noncomputable section
namespace Surface.Disk

theorem circleGrid_continuous (n : ℕ) : Continuous (circleGrid n) :=
  Circle.exp.continuous.comp (by fun_prop)

theorem circleGrid_shift {n : ℕ} (hn : 0 < n) (x : ℝ) (m : ℤ) :
    circleGrid n (x+(m:ℝ)*n) = circleGrid n x := by
  unfold circleGrid
  apply Circle.exp_eq_exp.mpr
  refine ⟨m,?_⟩
  have nn : (n:ℝ) ≠ 0 := by positivity
  field_simp

theorem circleGrid_add_period {n : ℕ} (hn : 0 < n) (x : ℝ) :
    circleGrid n (x+n) = circleGrid n x := by
  simpa using circleGrid_shift hn x 1

theorem circleGrid_period_cover {n : ℕ} (hn : 1 < n) (a : ℝ) :
    circleGrid n '' Icc a (a+n) = univ := by
  refine eq_univ_of_univ_subset ?_
  intro z _
  obtain ⟨i,t,ht⟩ := circleGridArc_cover hn z
  let x : ℝ := i.val+t.val
  have hx : circleGrid n x = z := ht
  have hp : (0:ℝ) < n := by positivity
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico hp x a
  have hm' : x-(m:ℝ)*n ∈ Ico a (a+n) := by simpa [zsmul_eq_mul] using hm
  refine ⟨x-(m:ℝ)*n,⟨hm'.1,hm'.2.le⟩,?_⟩
  have eq := circleGrid_shift (by omega : 0 < n) (x-(m:ℝ)*n) m
  rw [show x-(m:ℝ)*n+(m:ℝ)*n = x by ring, hx] at eq
  exact eq.symm

/-- A real parameter segment gives an embedded circle arc provided
its length is positive and less than a full turn. -/
def circleGridSegment (n : ℕ) (a b : ℝ) :
    Path (circleGrid n a) (circleGrid n b) where
  toFun t := circleGrid n (a+(b-a)*t.val)
  continuous_toFun := (circleGrid_continuous n).comp (by fun_prop)
  source' := by simp
  target' := by simp

theorem circleGridSegment_injective {n : ℕ} (hn : 0 < n) {a b : ℝ}
    (ab : a < b) (short : b < a+n) : Injective (circleGridSegment n a b) := by
  intro t s e
  obtain ⟨m,hm⟩ := circleGrid_eq hn e
  change a+(b-a)*t.val = a+(b-a)*s.val+(m:ℝ)*n at hm
  have hn' : (0:ℝ) < n := by positivity
  have bt : a ≤ a+(b-a)*t.val := by nlinarith [mul_nonneg (sub_nonneg.mpr ab.le) t.property.1]
  have et : a+(b-a)*t.val ≤ b := by nlinarith [mul_nonneg (sub_nonneg.mpr ab.le) (sub_nonneg.mpr t.property.2)]
  have bs : a ≤ a+(b-a)*s.val := by nlinarith [mul_nonneg (sub_nonneg.mpr ab.le) s.property.1]
  have es : a+(b-a)*s.val ≤ b := by nlinarith [mul_nonneg (sub_nonneg.mpr ab.le) (sub_nonneg.mpr s.property.2)]
  have m0 : m = 0 := by
    by_contra h
    have hm' : (m:ℝ) ≤ -1 ∨ 1 ≤ (m:ℝ) := by
      have h' : m ≤ -1 ∨ 1 ≤ m := by omega
      exact h'.imp (by exact_mod_cast ·) (by exact_mod_cast ·)
    rcases hm' with h'|h' <;> nlinarith
  rw [m0,Int.cast_zero,zero_mul,add_zero] at hm
  exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.mpr ab.ne') (add_left_cancel hm))

theorem circleGridSegment_range (n : ℕ) {a b : ℝ} (ab : a < b) :
    range (circleGridSegment n a b) = circleGrid n '' Icc a b := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨a+(b-a)*t.val,⟨?_,?_⟩,rfl⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr ab.le) t.property.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ab.le) (sub_nonneg.mpr t.property.2)]
  · rintro ⟨x,hx,rfl⟩
    let t : I := ⟨(x-a)/(b-a),div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr ab.le),
      (div_le_one (sub_pos.mpr ab)).mpr (by linarith [hx.2])⟩
    refine ⟨t,?_⟩
    change circleGrid n (a+(b-a)*((x-a)/(b-a))) = circleGrid n x
    congr 1
    field_simp [sub_ne_zero.mpr ab.ne']
    ring

theorem circleGrid_complementary_union {n : ℕ} (hn : 1 < n) {a b : ℝ}
    (ab : a < b) (ba : b < a+n) :
    circleGrid n '' Icc a b ∪ circleGrid n '' Icc b (a+n) = univ := by
  rw [← image_union,show Icc a b ∪ Icc b (a+n) = Icc a (a+n) by
    ext x
    simp only [mem_union,mem_Icc]
    constructor
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans ba.le⟩
      · exact ⟨ab.le.trans h.1,h.2⟩
    · intro hx
      by_cases h : x ≤ b
      · exact Or.inl ⟨hx.1,h⟩
      · exact Or.inr ⟨le_of_not_ge h,hx.2⟩]
  exact circleGrid_period_cover hn a

theorem circleGrid_complementary_inter {n : ℕ} (hn : 0 < n) {a b : ℝ}
    (ab : a < b) (ba : b < a+n) :
    circleGrid n '' Icc a b ∩ circleGrid n '' Icc b (a+n) =
      {circleGrid n a,circleGrid n b} := by
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨⟨x,hx,rfl⟩,y,hy,e⟩
    obtain ⟨m,hm⟩ := circleGrid_eq hn e.symm
    have hn' : (0:ℝ) < n := by positivity
    have ml : (-1:ℤ) ≤ m := by
      by_contra h
      have h' : (m:ℝ) ≤ -2 := by exact_mod_cast (show m ≤ -2 by omega)
      nlinarith [hx.1,hx.2,hy.1,hy.2]
    have mu : m ≤ 0 := by
      by_contra h
      have h' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      nlinarith [hx.1,hx.2,hy.1,hy.2]
    have h : m = 0 ∨ m = -1 := by omega
    rcases h with rfl|rfl
    · right
      simp only [Int.cast_zero,zero_mul,add_zero] at hm
      rw [show x = b by linarith [hx.2,hy.1]]
      exact mem_singleton _
    · left
      simp only [Int.cast_neg,Int.cast_one,neg_mul,one_mul] at hm
      rw [show x = a by linarith [hx.1,hy.2]]
  · rintro z (rfl|rfl)
    · exact ⟨⟨a,⟨le_rfl,ab.le⟩,rfl⟩,⟨a+n,⟨ba.le,le_rfl⟩,circleGrid_add_period hn a⟩⟩
    · exact ⟨⟨b,⟨ab.le,le_rfl⟩,rfl⟩,⟨b,⟨le_rfl,ba.le⟩,rfl⟩⟩

/-- Successor in the cyclic finite grid. -/
def gridNext {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val+1 < n then ⟨i.val+1,h⟩ else ⟨0,i.pos⟩

theorem gridNext_val {n : ℕ} (i : Fin n) :
    (gridNext i).val = (i.val+1) % n := by
  unfold gridNext
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · have e : i.val+1 = n := by omega
    simp [e]

theorem gridNext_ne {n : ℕ} (hn : 1 < n) (i : Fin n) : gridNext i ≠ i := by
  intro e
  have he := congrArg Fin.val e
  unfold gridNext at he
  split_ifs at he <;> dsimp at he <;> omega

theorem gridNext_third {n : ℕ} (hn : 2 < n) (i : Fin n) :
    ∃ j : Fin n, j ≠ i ∧ j ≠ gridNext i := by
  refine ⟨gridNext (gridNext i),?_,gridNext_ne (by omega) _⟩
  intro e
  have he := congrArg Fin.val e
  rw [gridNext_val,gridNext_val] at he
  have hi := i.isLt
  by_cases h : i.val+1 < n
  · rw [Nat.mod_eq_of_lt h] at he
    by_cases h' : i.val+1+1 < n
    · rw [Nat.mod_eq_of_lt h'] at he; omega
    · have a : i.val+1+1 = n := by omega
      rw [a,Nat.mod_self] at he
      omega
  · have a : i.val+1 = n := by omega
    rw [a,Nat.mod_self] at he
    rw [zero_add,Nat.mod_eq_of_lt (by omega : 1 < n)] at he
    omega

/-- Lift of the successor; at the final vertex it is the first lift
translated by one full turn. -/
def gridLiftEnd {n : ℕ} (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.val+1 < n then w (gridNext i) else w (gridNext i)+n

theorem gridLiftEnd_bounds {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ i, w i ∈ Ioo ((i.val:ℝ)-1/4) ((i.val:ℝ)+1/4)) (i : Fin n) :
    gridLiftEnd w i ∈ Ioo ((i.val:ℝ)+3/4) ((i.val:ℝ)+5/4) := by
  have h := hw (gridNext i)
  unfold gridLiftEnd
  split_ifs with hi
  · have e : (gridNext i).val = i.val+1 := by rw [gridNext_val,Nat.mod_eq_of_lt hi]
    rw [e] at h
    push_cast at h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  · have e : i.val+1 = n := by omega
    have v : (gridNext i).val = 0 := by rw [gridNext_val,e,Nat.mod_self]
    rw [v] at h
    have en : (i.val:ℝ)+1 = n := by exact_mod_cast e
    exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem gridLiftEnd_eq {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (i : Fin n) :
    circleGrid n (gridLiftEnd w i) = circleGrid n (w (gridNext i)) := by
  unfold gridLiftEnd
  split_ifs <;> simp [circleGrid_add_period hn]

theorem gridLiftEnd_order {n : ℕ} (hn : 2 < n) (w : Fin n → ℝ)
    (hw : ∀ i, w i ∈ Ioo ((i.val:ℝ)-1/4) ((i.val:ℝ)+1/4)) (i : Fin n) :
    w i < gridLiftEnd w i ∧ gridLiftEnd w i < w i+n := by
  have e := gridLiftEnd_bounds w hw i
  have hn' : (2:ℝ) < n := by exact_mod_cast hn
  exact ⟨by linarith [(hw i).2,e.1],by linarith [(hw i).1,e.2]⟩

/-- No other vertex can occur in a consecutive arc. The integer
difference modulo n must be either zero or the cyclic successor. -/
theorem gridLift_vertex_incidence {n : ℕ} (hn : 2 < n) (w : Fin n → ℝ)
    (hw : ∀ i, w i ∈ Ioo ((i.val:ℝ)-1/4) ((i.val:ℝ)+1/4)) (i j : Fin n)
    (hit : circleGrid n (w j) ∈ circleGrid n '' Icc (w i) (gridLiftEnd w i)) :
    j = i ∨ j = gridNext i := by
  obtain ⟨t,ht,eq⟩ := hit
  obtain ⟨m,hm⟩ := circleGrid_eq (by omega : 0 < n) eq
  have e := gridLiftEnd_bounds w hw i
  let k : ℤ := (j.val:ℤ) + m*(n:ℤ) - (i.val:ℤ)
  have hk : (k:ℝ) = t-(i.val:ℝ) - (w j-(j.val:ℝ)) := by
    dsimp [k]
    push_cast
    linarith
  have kl : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℝ) < k by
    linarith [(hw i).1,(hw j).2,ht.1])
  have kr : k < 2 := by exact_mod_cast (show (k:ℝ) < 2 by
    linarith [e.2,(hw j).1,ht.2])
  have ki : k = 0 ∨ k = 1 := by omega
  have jmod : (((j.val:ℤ)+m*(n:ℤ)) % n) = j.val := by
    have jl : (j.val:ℤ) < n := by exact_mod_cast j.isLt
    rw [Int.add_emod,Int.mul_emod,Int.emod_self,mul_zero,Int.zero_emod,add_zero,
      Int.emod_emod,Int.emod_eq_of_lt (by positivity) jl]
  rcases ki with h|h
  · left
    have e' : (j.val:ℤ) + m*n = i.val := by dsimp [k] at h; omega
    rw [e',Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)] at jmod
    exact Fin.ext (by exact_mod_cast jmod.symm)
  · right
    have e' : (j.val:ℤ) + m*n = i.val+1 := by dsimp [k] at h; omega
    rw [e'] at jmod
    apply Fin.ext
    rw [gridNext_val]
    exact_mod_cast jmod.symm

/-- The consecutive and complementary arcs of the perturbed periodic
grid, fully parametrized with a common direction of endpoints. -/
def gridArc {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (i : Fin n) :
    Path (circleGrid n (w i)) (circleGrid n (w (gridNext i))) :=
  (circleGridSegment n (w i) (gridLiftEnd w i)).cast rfl (gridLiftEnd_eq hn w i).symm

def gridOtherArc {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (i : Fin n) :
    Path (circleGrid n (w i)) (circleGrid n (w (gridNext i))) :=
  (circleGridSegment n (gridLiftEnd w i) (w i+n)).symm.cast
    (circleGrid_add_period hn (w i)).symm (gridLiftEnd_eq hn w i).symm

theorem gridArc_range {n : ℕ} (hn : 2 < n) (w : Fin n → ℝ)
    (hw : ∀ i, w i ∈ Ioo ((i.val:ℝ)-1/4) ((i.val:ℝ)+1/4)) (i : Fin n) :
    range (gridArc (by omega : 0 < n) w i) = circleGrid n '' Icc (w i) (gridLiftEnd w i) :=
  circleGridSegment_range n (gridLiftEnd_order hn w hw i).1

theorem gridOtherArc_range {n : ℕ} (hn : 2 < n) (w : Fin n → ℝ)
    (hw : ∀ i, w i ∈ Ioo ((i.val:ℝ)-1/4) ((i.val:ℝ)+1/4)) (i : Fin n) :
    range (gridOtherArc (by omega : 0 < n) w i) = circleGrid n '' Icc (gridLiftEnd w i) (w i+n) := by
  change range (circleGridSegment n (gridLiftEnd w i) (w i+n)).symm = _
  rw [Path.symm_range,circleGridSegment_range n (gridLiftEnd_order hn w hw i).2]

/-- The consecutive/complementary circle arcs form the required cyclic
incidence data, independently of the perturbations of the vertices. -/
theorem cyclic_grid_arcs {n : ℕ} (hn : 2 < n) (w : Fin n → ℝ)
    (hw : ∀ i, w i ∈ Ioo ((i.val:ℝ)-1/4) ((i.val:ℝ)+1/4)) :
    (∀ i, Injective (gridArc (by omega : 0 < n) w i) ∧
      Injective (gridOtherArc (by omega : 0 < n) w i)) ∧
    (∀ i, range (gridArc (by omega : 0 < n) w i) ∪
      range (gridOtherArc (by omega : 0 < n) w i) = univ) ∧
    (∀ i, range (gridArc (by omega : 0 < n) w i) ∩
      range (gridOtherArc (by omega : 0 < n) w i) =
      {circleGrid n (w i),circleGrid n (w (gridNext i))}) ∧
    ∀ i j, j ≠ i → j ≠ gridNext i →
      circleGrid n (w j) ∈ range (gridOtherArc (by omega : 0 < n) w i) \
        range (gridArc (by omega : 0 < n) w i) := by
  have inj (i : Fin n) :
      Injective (gridArc (by omega : 0 < n) w i) ∧
      Injective (gridOtherArc (by omega : 0 < n) w i) := by
    have ord := gridLiftEnd_order hn w hw i
    refine ⟨circleGridSegment_injective (by omega) ord.1 ord.2,?_⟩
    have li := circleGridSegment_injective (by omega : 0 < n) ord.2
      (show w i+n < gridLiftEnd w i+n by linarith [ord.1])
    exact li.comp unitInterval.symmHomeomorph.injective
  have un (i : Fin n) : range (gridArc (by omega : 0 < n) w i) ∪
      range (gridOtherArc (by omega : 0 < n) w i) = univ := by
    rw [gridArc_range hn w hw,gridOtherArc_range hn w hw]
    exact circleGrid_complementary_union (by omega) (gridLiftEnd_order hn w hw i).1
      (gridLiftEnd_order hn w hw i).2
  refine ⟨inj,un,fun i => ?_,fun i j ji jn => ?_⟩
  · rw [gridArc_range hn w hw,gridOtherArc_range hn w hw,
      circleGrid_complementary_inter (by omega : 0 < n) (gridLiftEnd_order hn w hw i).1
        (gridLiftEnd_order hn w hw i).2,gridLiftEnd_eq]
    omega
  · have no : circleGrid n (w j) ∉ range (gridArc (by omega : 0 < n) w i) :=
      fun h => (gridLift_vertex_incidence hn w hw i j ((gridArc_range hn w hw i).subset h)).elim ji jn
    exact ⟨((un i).symm.subset (mem_univ _)).resolve_left no,no⟩

/-- Regular outer-rim grid as a special case of the movable lifts. -/
abbrev gridRegular (n : ℕ) (i : Fin n) : ℝ := i.val

theorem gridRegular_mem (n : ℕ) (i : Fin n) :
    gridRegular n i ∈ Ioo ((i.val:ℝ)-1/4) ((i.val:ℝ)+1/4) := by
  unfold gridRegular
  exact ⟨by linarith,by linarith⟩

theorem gridRegular_end {n : ℕ} (i : Fin n) :
    gridLiftEnd (gridRegular n) i = (i.val:ℝ)+1 := by
  unfold gridLiftEnd gridRegular
  split_ifs with hi
  · rw [gridNext_val,Nat.mod_eq_of_lt hi]
    push_cast
    rfl
  · have e : i.val+1 = n := by omega
    rw [gridNext_val,e,Nat.mod_self]
    have en : (i.val:ℝ)+1 = n := by exact_mod_cast e
    simp [en]

theorem regular_grid_range {n : ℕ} (hn : 2 < n) (i : Fin n) :
    range (gridArc (by omega : 0 < n) (gridRegular n) i) = range (circleGridArc n i) := by
  rw [gridArc_range hn _ (gridRegular_mem n),gridRegular_end]
  unfold gridRegular
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    let t : I := ⟨x-i.val,sub_nonneg.mpr hx.1,by linarith [hx.2]⟩
    refine ⟨t,?_⟩
    change circleGrid n ((i.val:ℝ)+(x-i.val)) = circleGrid n x
    congr 1
    ring
  · rintro ⟨t,rfl⟩
    exact ⟨(i.val:ℝ)+t.val,⟨by linarith [t.property.1],by linarith [t.property.2]⟩,rfl⟩

theorem regular_grid_distinct {n : ℕ} (hn : 2 < n) (i j : Fin n) (ne : i ≠ j) :
    ∃ z ∈ range (gridArc (by omega : 0 < n) (gridRegular n) i),
      z ∉ range (gridArc (by omega : 0 < n) (gridRegular n) j) := by
  rw [regular_grid_range hn i,regular_grid_range hn j]
  let t : I := ⟨1/2,by norm_num,by norm_num⟩
  refine ⟨circleGridArc n i t,mem_range_self _,?_⟩
  rintro ⟨s,eq⟩
  exact ne (circleGridArc_interior_collision (by omega : 1 < n)
    (by change (0:ℝ)<1/2; norm_num) (by change (1:ℝ)/2<1; norm_num) eq.symm).1

/-- Both perturbed boundary segments and the endpoint windows of the
incident seams lie in the same compact angular sector. -/
theorem gridArc_in_sector {n : ℕ} (hn : 2 < n) (w : Fin n → ℝ)
    (hw : ∀ i, w i ∈ Ioo ((i.val:ℝ)-1/4) ((i.val:ℝ)+1/4)) (i : Fin n) :
    range (gridArc (by omega : 0 < n) w i) ⊆
      circleGrid n '' Icc ((i.val:ℝ)-1/4) ((i.val:ℝ)+5/4) := by
  rw [gridArc_range hn w hw]
  exact image_mono (fun t ht => ⟨(hw i).1.le.trans ht.1,ht.2.trans (gridLiftEnd_bounds w hw i).2.le⟩)

theorem gridWindow_in_sector {n : ℕ} (hn : 2 < n) (i : Fin n) :
    (circleGrid n '' Ioo ((i.val:ℝ)-1/4) ((i.val:ℝ)+1/4)) ∪
      (circleGrid n '' Ioo (((gridNext i).val:ℝ)-1/4) (((gridNext i).val:ℝ)+1/4)) ⊆
      circleGrid n '' Icc ((i.val:ℝ)-1/4) ((i.val:ℝ)+5/4) := by
  rintro z (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
  · exact ⟨x,⟨hx.1.le,by linarith [hx.2]⟩,rfl⟩
  · by_cases hi : i.val+1 < n
    · have e : (gridNext i).val = i.val+1 := by rw [gridNext_val,Nat.mod_eq_of_lt hi]
      rw [e] at hx
      push_cast at hx
      exact ⟨x,⟨by linarith [hx.1],by linarith [hx.2]⟩,rfl⟩
    · have e : i.val+1 = n := by omega
      have v : (gridNext i).val = 0 := by rw [gridNext_val,e,Nat.mod_self]
      rw [v] at hx
      have en : (i.val:ℝ)+1 = n := by exact_mod_cast e
      exact ⟨x+n,⟨by linarith [hx.1],by linarith [hx.2]⟩,circleGrid_add_period (by omega) x⟩

end Surface.Disk
end
