/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.CriticalBalls

@[expose] public section
/-! # Disjoint measurable cells from critical disks.
The cells retain their high-average cores and lie inside fourfold disks.
Negative-radius dummy disks allow finite and empty disk families in the
same natural-number enumeration. -/
open MeasureTheory Set Filter Topology Metric Complex
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers

structure CriticalCells (h : ℂ → ℝ) (ℓ : ℝ) where
  c : ℕ → ℂ
  r : ℕ → ℝ
  cell : ℕ → Set ℂ
  critical : ∀ i, CriticalDisk h ℓ (c i,r i) ∨ r i = -1
  measurable : ∀ i, MeasurableSet (cell i)
  disjoint : Pairwise (fun i j => Disjoint (cell i) (cell j))
  core_subset : ∀ i, closedBall (c i) (r i) ⊆ cell i
  cell_subset : ∀ i, cell i ⊆ closedBall (c i) (4*r i)
  high_cover : ∀ᵐ z : ℂ, ℓ < h z → z ∈ ⋃ i, cell i

theorem exists_nat_critical_core_cover {h : ℂ → ℝ} (hn : ∀ z, 0 ≤ h z) (hi : Integrable h)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ p : ℕ → ℂ × ℝ, (∀ i, CriticalDisk h ℓ (p i) ∨ (p i).2 = -1) ∧
      Pairwise (fun i j => Disjoint (closedBall (p i).1 (p i).2) (closedBall (p j).1 (p j).2)) ∧
      (∀ᵐ x : ℂ, ℓ < h x → ∃ i, x ∈ closedBall (p i).1 (4*(p i).2)) := by
  classical
  obtain ⟨u,ct,each,disj,cov⟩ := exists_critical_disk_cover hn hi hℓ
  obtain ⟨f,hf⟩ := Set.countable_iff_exists_injOn.mp ct
  let p (n : ℕ) : ℂ × ℝ := if H : ∃ a ∈ u, f a = n then H.choose else (0,-1)
  have valid (n : ℕ) (H : ∃ a ∈ u, f a = n) : p n ∈ u ∧ f (p n) = n := by
    simpa only [p,dite_eq_left H] using H.choose_spec
  have invalid (n : ℕ) (H : ¬ ∃ a ∈ u, f a = n) : p n = (0,-1) := by
    exact dite_eq_right H
  refine ⟨p,?_,?_,?_⟩
  · intro i
    by_cases H : ∃ a ∈ u, f a = i
    · exact Or.inl (each _ (valid i H).1)
    · exact Or.inr (congrArg Prod.snd (invalid i H))
  · intro i j hij
    by_cases Hi : ∃ a ∈ u, f a = i
    · by_cases Hj : ∃ a ∈ u, f a = j
      · have vi := valid i Hi
        have vj := valid j Hj
        apply disj vi.1 vj.1
        intro eq
        exact hij (vi.2.symm.trans ((congrArg f eq).trans vj.2))
      · rw [invalid j Hj,closedBall_eq_empty.mpr (by norm_num : (-1:ℝ)<0)]
        exact disjoint_empty _
    · rw [invalid i Hi,closedBall_eq_empty.mpr (by norm_num : (-1:ℝ)<0)]
      exact empty_disjoint _
  · filter_upwards [cov] with x hx lt
    obtain ⟨a,ha,hm⟩ := hx lt
    have H : ∃ b ∈ u, f b = f a := ⟨a,ha,rfl⟩
    have v := valid (f a) H
    have e := hf v.1 ha v.2
    exact ⟨f a,by rwa [e]⟩

theorem exists_criticalCells {h : ℂ → ℝ} (hn : ∀ z, 0 ≤ h z) (hi : Integrable h)
    {ℓ : ℝ} (hℓ : 0 < ℓ) : Nonempty (CriticalCells h ℓ) := by
  obtain ⟨p,hp,disj,cov⟩ := exists_nat_critical_core_cover hn hi hℓ
  let D (i : ℕ) := closedBall (p i).1 (p i).2
  let A (i : ℕ) := closedBall (p i).1 (4*(p i).2)
  let U := ⋃ i, D i
  let F (i : ℕ) := A i \ U
  let E (i : ℕ) := D i ∪ disjointed F i
  have dA (i : ℕ) : D i ⊆ A i := by
    rcases hp i with hc | he
    · exact closedBall_subset_closedBall (by linarith [hc.1])
    · simp [D,he]
  have mF (i : ℕ) : MeasurableSet (F i) :=
    measurableSet_closedBall.diff (MeasurableSet.iUnion fun _ => measurableSet_closedBall)
  have fsub (i : ℕ) : disjointed F i ⊆ F i := disjointed_subset _ _
  have eA (i : ℕ) : E i ⊆ A i :=
    union_subset (dA i) ((fsub i).trans sdiff_subset)
  have de : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro z zi zj
    rcases zi with zi | zi <;> rcases zj with zj | zj
    · exact Set.disjoint_left.mp (disj ne) zi zj
    · exact (fsub j zj).2 (mem_iUnion.mpr ⟨i,zi⟩)
    · exact (fsub i zi).2 (mem_iUnion.mpr ⟨j,zj⟩)
    · exact Set.disjoint_left.mp (disjoint_disjointed F ne) zi zj
  refine ⟨⟨fun i => (p i).1,fun i => (p i).2,E,hp,fun i =>
    measurableSet_closedBall.union (MeasurableSet.disjointed mF i),de,
    fun i => subset_union_left,eA,?_⟩⟩
  filter_upwards [cov] with z hz lt
  obtain ⟨i,hi⟩ := hz lt
  by_cases hmem : z ∈ U
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hmem
    exact mem_iUnion.mpr ⟨j,Or.inl hj⟩
  · have hF : z ∈ ⋃ i, F i := mem_iUnion.mpr ⟨i,hi,hmem⟩
    rw [← iUnion_disjointed] at hF
    obtain ⟨j,hj⟩ := mem_iUnion.mp hF
    exact mem_iUnion.mpr ⟨j,Or.inr hj⟩

namespace CriticalCells
variable {h : ℂ → ℝ} {ℓ : ℝ} (P : CriticalCells h ℓ)

theorem cell_empty (i : ℕ) (hr : P.r i = -1) : P.cell i = ∅ := by
  apply subset_empty_iff.mp
  exact (P.cell_subset i).trans (by simp [hr])

theorem cell_finite (i : ℕ) : (volume : Measure ℂ) (P.cell i) ≠ ∞ :=
  ((measure_mono (P.cell_subset i)).trans_lt measure_closedBall_lt_top).ne

theorem cell_real_pos (i : ℕ) (hr : 0 < P.r i) : 0 < (volume : Measure ℂ).real (P.cell i) := by
  have le := measure_mono (μ := (volume : Measure ℂ)) (P.core_subset i)
  have hlt := ENNReal.toReal_mono (P.cell_finite i) le
  change volume.real (closedBall (P.c i) (P.r i)) ≤ volume.real (P.cell i) at hlt
  rw [closedBall_real_volume _ hr.le] at hlt
  exact (by positivity : 0 < Real.pi*(P.r i)^2).trans_le hlt

theorem cell_average_bound (hn : ∀ z, 0 ≤ h z) (hi : Integrable h)
    (hℓ : 0 < ℓ) (i : ℕ) :
    (∫ z in P.cell i, h z) ≤ (16*ℓ) * (volume : Measure ℂ).real (P.cell i) := by
  rcases P.critical i with hc | he
  · have vm := ENNReal.toReal_mono (P.cell_finite i)
      (measure_mono (μ := (volume : Measure ℂ)) (P.core_subset i))
    change volume.real (closedBall (P.c i) (P.r i)) ≤ volume.real (P.cell i) at vm
    rw [closedBall_real_volume _ hc.1.le] at vm
    calc
      _ ≤ diskMass h (P.c i) (4*P.r i) := integral_mono_measure
          (Measure.restrict_mono (P.cell_subset i) le_rfl)
          (Eventually.of_forall hn) hi.integrableOn
      _ ≤ ℓ*(Real.pi*(4*P.r i)^2) := hc.2.2 _ (by linarith [hc.1])
      _ = (16*ℓ)*(Real.pi*(P.r i)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left vm (by positivity)
  · simp [P.cell_empty i he]

theorem core_mass_bound (hn : ∀ z, 0 ≤ h z) (hi : Integrable h)
    (hℓ : 0 < ℓ) (i : ℕ) :
    ENNReal.ofReal ℓ * (volume : Measure ℂ) (closedBall (P.c i) (P.r i)) ≤
      ∫⁻ z in closedBall (P.c i) (P.r i), ENNReal.ofReal (h z) := by
  rcases P.critical i with hc | he
  · rw [← ENNReal.ofReal_toReal (measure_closedBall_lt_top.ne :
        (volume : Measure ℂ) (closedBall (P.c i) (P.r i)) ≠ ∞),
      ← ENNReal.ofReal_mul hℓ.le,
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall hn)]
    change ENNReal.ofReal (ℓ * volume.real (closedBall (P.c i) (P.r i))) ≤
      ENNReal.ofReal (diskMass h (P.c i) (P.r i))
    rw [closedBall_real_volume _ hc.1.le]
    exact ENNReal.ofReal_le_ofReal hc.2.1.le
  · simp [he]

theorem enlarged_volume_bound (i : ℕ) :
    (volume : Measure ℂ) (ball (P.c i) (2*(5*P.r i))) ≤
      100 * volume (closedBall (P.c i) (P.r i)) := by
  rcases P.critical i with hc | he
  · apply (measure_mono ball_subset_closedBall).trans
    rw [← ENNReal.ofReal_toReal (measure_closedBall_lt_top.ne :
        (volume : Measure ℂ) (closedBall (P.c i) (2*(5*P.r i))) ≠ ∞),
        ← ENNReal.ofReal_toReal (measure_closedBall_lt_top.ne :
        (volume : Measure ℂ) (closedBall (P.c i) (P.r i)) ≠ ∞)]
    change ENNReal.ofReal (volume.real (closedBall (P.c i) (2*(5*P.r i)))) ≤
      100 * ENNReal.ofReal (volume.real (closedBall (P.c i) (P.r i)))
    rw [closedBall_real_volume _ (by linarith [hc.1] : 0 ≤ 2*(5*P.r i)),closedBall_real_volume _ hc.1.le,
      show (100:ℝ≥0∞) = ENNReal.ofReal 100 by norm_num,← ENNReal.ofReal_mul (by norm_num : 0 ≤ (100:ℝ))]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    · exact le_rfl
  · simp [he]

theorem exceptional_mass_bound (hn : ∀ z, 0 ≤ h z) (hi : Integrable h) (hℓ : 0 < ℓ) :
    (volume : Measure ℂ) (doubledDisks P.c (fun i => 5*P.r i)) ≤
      100 * (∫⁻ z, ENNReal.ofReal (h z))/ENNReal.ofReal ℓ := by
  let D (i : ℕ) := closedBall (P.c i) (P.r i)
  have disj : Pairwise (fun i j => Disjoint (D i) (D j)) :=
    fun i j ne => (P.disjoint ne).mono (P.core_subset i) (P.core_subset j)
  have hs : ENNReal.ofReal ℓ * (∑' i, volume (D i)) ≤ ∫⁻ z, ENNReal.ofReal (h z) := by
    rw [← ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' i, ∫⁻ z in D i, ENNReal.ofReal (h z) := tsum_le_tsum (P.core_mass_bound hn hi hℓ)
      _ = ∫⁻ z in ⋃ i, D i, ENNReal.ofReal (h z) :=
        (lintegral_iUnion (fun _ => measurableSet_closedBall) disj _).symm
      _ ≤ _ := by simpa only [Measure.restrict_univ] using lintegral_mono_set (f := fun z => ENNReal.ofReal (h z)) (subset_univ (⋃ i, D i))
  have divb : (∑' i, volume (D i)) ≤ (∫⁻ z, ENNReal.ofReal (h z))/ENNReal.ofReal ℓ :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hℓ))
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
  calc
    _ ≤ ∑' i, volume (ball (P.c i) (2*(5*P.r i))) := measure_iUnion_le _
    _ ≤ ∑' i, 100 * volume (D i) := tsum_le_tsum P.enlarged_volume_bound
    _ = 100 * (∑' i, volume (D i)) := ENNReal.tsum_mul_left
    _ ≤ 100 * ((∫⁻ z, ENNReal.ofReal (h z))/ENNReal.ofReal ℓ) := by gcongr
    _ = _ := by rw [div_eq_mul_inv,div_eq_mul_inv,mul_assoc]

end CriticalCells
end Quasiconformal.AhlforsBers
end
