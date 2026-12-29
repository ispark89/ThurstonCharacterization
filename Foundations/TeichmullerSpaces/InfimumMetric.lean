/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.QCMetric

@[expose] public section
/-! # Infimum distance prior to extremal-map existence

No attainment statement is needed for the diagonal, symmetry or triangle
inequality. Nonemptiness of the QC classes ensures that the real infimum
is meaningful. Separation is a separate input to the metric structure.
-/
open Surface Surface.FiniteType Teichmuller.Extremal Set
noncomputable section
namespace Surface.FiniteType
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
  {M N L : MarkedRiemannSurface S P}

theorem qcInf_bddBelow (M N : MarkedRiemannSurface S P) :
    BddBelow {K : ℝ | RepresentsQC M N K} :=
  ⟨1,fun _ h => RepresentsQC.one_le h⟩

/-- The infimum equals any actual least admissible bound. -/
theorem qcInf_eq_of_isLeast {K : ℝ} (h : IsLeast {J : ℝ | RepresentsQC M N J} K) :
    qcInf M N = K :=
  le_antisymm (RepresentsQC.inf_le h.1) (le_csInf ⟨K,h.1⟩ h.2)

/-- If an extremal map is produced, the infimum is a minimum. -/
theorem qcInf_isLeast_of_minimum {K : ℝ} (h : RepresentsQC M N K)
    (lower : ∀ J, RepresentsQC M N J → K ≤ J) :
    IsLeast {J : ℝ | RepresentsQC M N J} (qcInf M N) := by
  have least : IsLeast {J : ℝ | RepresentsQC M N J} K := ⟨h,lower⟩
  rw [qcInf_eq_of_isLeast least]
  exact least

/-- The exact corollary interface for an extremal-map theorem:
a representative together with the lower bound gives a minimum. -/
theorem qcInf_isLeast_of_sharp
    (h : ∃ K : ℝ, RepresentsQC M N K ∧ ∀ J, LowerBound M N K J) :
    IsLeast {J : ℝ | RepresentsQC M N J} (qcInf M N) := by
  obtain ⟨K,rep,low⟩ := h
  apply qcInf_isLeast_of_minimum rep
  rintro J ⟨g,qc,_,iso⟩
  exact low J g qc iso

theorem qcInf_refl (M : MarkedRiemannSurface S P) : qcInf M M = 1 := by
  have r : RepresentsQC M M 1 := represents_of_equivalent (TeichEquivalent.refl M)
  exact le_antisymm r.inf_le r.one_le_inf

/-- Approximate the infimum by admissible distortion constants. -/
theorem represents_of_inf_lt {K : ℝ} (ne : ∃ J, RepresentsQC M N J)
    (h : qcInf M N < K) : RepresentsQC M N K := by
  obtain ⟨J,hJ,jlt⟩ := exists_lt_of_csInf_lt (s := {J : ℝ | RepresentsQC M N J}) ne h
  exact RepresentsQC.mono hJ jlt.le

/-- Multiplicativity of upper bounds gives submultiplicativity of the
infimum itself, without a minimizing map. -/
theorem qcInf_mul_le (mn : ∃ J, RepresentsQC M N J)
    (nl : ∃ J, RepresentsQC N L J) :
    qcInf M L ≤ qcInf M N * qcInf N L := by
  obtain ⟨a,ha⟩ := mn
  obtain ⟨b,hb⟩ := nl
  have hpos : 0 < qcInf M N := zero_lt_one.trans_le ha.one_le_inf
  have hpos' : 0 < qcInf N L := zero_lt_one.trans_le hb.one_le_inf
  have first (B : ℝ) (hB : RepresentsQC N L B) : qcInf M L ≤ qcInf M N * B := by
    have bpos : 0 < B := zero_lt_one.trans_le hB.one_le
    have bound : qcInf M L / B ≤ qcInf M N := by
      apply le_csInf ⟨a,ha⟩
      intro A hA
      exact (div_le_iff₀ bpos).mpr ((RepresentsQC.trans hA hB).inf_le)
    exact (div_le_iff₀ bpos).mp bound
  have second : qcInf M L / qcInf M N ≤ qcInf N L := by
    apply le_csInf ⟨b,hb⟩
    intro B hB
    apply (div_le_iff₀ hpos).mpr
    simpa [mul_comm] using first B hB
  simpa [mul_comm] using (div_le_iff₀ hpos).mp second

theorem distance_self_of_inf (x : TeichmullerSpace S P) : distance x x = 0 := by
  obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) x
  change distance (TeichmullerSpace.mk M) (TeichmullerSpace.mk M) = 0
  rw [distance_mk,qcInf_refl,Real.log_one,zero_div]

theorem distance_comm_of_inf (x y : TeichmullerSpace S P) : distance x y = distance y x := by
  obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) x
  obtain ⟨N,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) y
  change distance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N) =
    distance (TeichmullerSpace.mk N) (TeichmullerSpace.mk M)
  rw [distance_mk,distance_mk,qcInf_comm]

theorem distance_triangle_of_inf
    (nonempty : ∀ M N : MarkedRiemannSurface S P, ∃ J, RepresentsQC M N J)
    (x y z : TeichmullerSpace S P) : distance x z ≤ distance x y + distance y z := by
  obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) x
  obtain ⟨N,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) y
  obtain ⟨L,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) z
  obtain ⟨_,hmn⟩ := nonempty M N
  obtain ⟨_,hnl⟩ := nonempty N L
  obtain ⟨_,hml⟩ := nonempty M L
  have p : 0 < qcInf M N := zero_lt_one.trans_le hmn.one_le_inf
  have q : 0 < qcInf N L := zero_lt_one.trans_le hnl.one_le_inf
  have b := Real.log_le_log (zero_lt_one.trans_le hml.one_le_inf)
    (qcInf_mul_le (nonempty M N) (nonempty N L))
  rw [Real.log_mul p.ne' q.ne'] at b
  change distance (TeichmullerSpace.mk M) (TeichmullerSpace.mk L) ≤
    distance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N) +
    distance (TeichmullerSpace.mk N) (TeichmullerSpace.mk L)
  rw [distance_mk,distance_mk,distance_mk]
  linarith

/-- The infimum gives a pseudometric once QC classes are nonempty. -/
@[instance_reducible] def pseudoMetricOfInf
    (nonempty : ∀ M N : MarkedRiemannSurface S P, ∃ J, RepresentsQC M N J) :
    PseudoMetricSpace (TeichmullerSpace S P) where
  dist := distance
  dist_self := distance_self_of_inf
  dist_comm := distance_comm_of_inf
  dist_triangle := distance_triangle_of_inf nonempty

/-- To promote to a metric, it suffices to prove separation at infimum one.
This assumption contains no claim of attainment at positive distance. -/
@[instance_reducible] def metricOfInf
    (nonempty : ∀ M N : MarkedRiemannSurface S P, ∃ J, RepresentsQC M N J)
    (separates : ∀ M N : MarkedRiemannSurface S P, qcInf M N = 1 → TeichEquivalent M N) :
    MetricSpace (TeichmullerSpace S P) where
  toPseudoMetricSpace := pseudoMetricOfInf nonempty
  eq_of_dist_eq_zero := by
    intro x y h
    obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) x
    obtain ⟨N,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) y
    obtain ⟨_,rep⟩ := nonempty M N
    have p : 0 < qcInf M N := zero_lt_one.trans_le rep.one_le_inf
    change distance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N) = 0 at h
    rw [distance_mk,div_eq_zero_iff,or_iff_left (by norm_num : (2:ℝ) ≠ 0)] at h
    have e : qcInf M N = 1 := by
      have t := congrArg Real.exp h
      rwa [Real.exp_log p,Real.exp_zero] at t
    exact TeichmullerSpace.mk_eq_mk.mpr (separates M N e)

end Surface.FiniteType
end
