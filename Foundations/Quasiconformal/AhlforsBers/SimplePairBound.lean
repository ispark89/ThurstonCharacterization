/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.FinitePairBound
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

@[expose] public section
/-! # Realize integrable simple functions as exact finite atoms. -/
open MeasureTheory Set Filter Topology Complex
open scoped ENNReal BigOperators
noncomputable section
namespace Quasiconformal.AhlforsBers

def simpleNonzeroRange (s : SimpleFunc ℂ ℂ) : Finset ℂ := by
  classical
  exact s.range.filter (fun x => x ≠ 0)

abbrev SimpleAtomIndex (s : SimpleFunc ℂ ℂ) := ↥(simpleNonzeroRange s)

theorem simpleAtomIndex_ne_zero (s : SimpleFunc ℂ ℂ) (i : SimpleAtomIndex s) : (i:ℂ) ≠ 0 := by
  classical
  have hi := i.property
  unfold simpleNonzeroRange at hi
  exact (Finset.mem_filter.mp hi).2

def simpleAtoms (s : SimpleFunc ℂ ℂ) (hs : MemLp s 2 volume) : FiniteAtoms (SimpleAtomIndex s) where
  atom i := s ⁻¹' {(i:ℂ)}
  measurable i := s.measurable (measurableSet_singleton _)
  finite i := ((SimpleFunc.memLp_iff (p := (2:ℝ≥0∞)) (by norm_num)).mp hs _
      (simpleAtomIndex_ne_zero s i)).ne
  disjoint := by
    intro i j h
    apply Set.disjoint_left.mpr
    intro z hi hj
    apply h
    apply Subtype.ext
    exact (show s z = i.val from hi).symm.trans (show s z = j.val from hj)

theorem simpleAtoms_vector (s : SimpleFunc ℂ ℂ) (hs : MemLp s 2 volume) :
    (simpleAtoms s hs).vector (fun i => (i:ℂ)) = hs.toLp s := by
  classical
  apply Lp.ext
  filter_upwards [(simpleAtoms s hs).vector_ae (fun i => (i:ℂ)),hs.coeFn_toLp] with z hz he
  rw [hz,he]
  by_cases hn : s z = 0
  · rw [hn]
    apply Finset.sum_eq_zero
    intro i _
    exact indicator_of_notMem (fun hi => simpleAtomIndex_ne_zero s i
      ((show s z = i.val from hi).symm.trans hn)) _
  · let i : SimpleAtomIndex s := ⟨s z,Finset.mem_filter.mpr ⟨s.mem_range_self z,hn⟩⟩
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem (show s z = i.val from rfl) _
    · intro j _ h
      exact indicator_of_notMem (fun hj => h (Subtype.ext (show s z = j.val from hj).symm)) _
    · simp

theorem simple_pair_bound (s t : SimpleFunc ℂ ℂ) (hs : MemLp s 2 volume) (ht : MemLp t 2 volume)
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) :
    ENNReal.ofReal ‖bilinearL2 (beurlingL2 (hs.toLp s)) (ht.toLp t)‖ ≤
      ENNReal.ofReal (beurlingFourConstant^θ) *
        (eLpNorm (hs.toLp s) (ENNReal.ofReal (interpP θ)) volume *
          eLpNorm (ht.toLp t) (ENNReal.ofReal (interpQ θ)) volume) := by
  have b := finiteAtom_pair_bound (simpleAtoms s hs) (simpleAtoms t ht) hθ
    (fun i => (i:ℂ)) (fun j => (j:ℂ))
  rw [simpleAtoms_vector,simpleAtoms_vector] at b
  exact b

end Quasiconformal.AhlforsBers
end
