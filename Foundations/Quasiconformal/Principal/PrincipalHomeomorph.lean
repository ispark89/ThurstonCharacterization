/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.PrincipalCompact
public import Foundations.SurfaceTopology.Disk.SurfaceInvariance
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

theorem compact_principal_homeomorph {μ : Coeff} {R : ℝ} (rp : 0 < R)
    (s : Supported R μ) (small : ‖μ‖ < 1) : IsHomeomorph (principalAt R μ) := by
  obtain ⟨k,mk,kl⟩ := exists_between small
  obtain ⟨ν,b,lim⟩ := smooth_approx rp s mk
  have inj := principal_motion s mk.le ((norm_nonneg _).trans_lt mk) kl
    (fun n => (b n).1) (fun n => (b n).2.1) lim (fun n => (b n).2.2)
  obtain ⟨θ,hθ,inst,con⟩ := exists_beurlingLp_contraction ‖μ‖ small (norm_nonneg _)
  let f := localizedDensity beurlingL2 R μ
  have h2 : ‖μ‖ * ‖beurlingL2‖ < 1 :=
    (mul_le_mul_of_nonneg_left beurlingL2_opNorm (norm_nonneg _)).trans_lt (by simpa using small)
  have hs := localizedDensity_support beurlingL2 R μ h2
  have hi : Integrable (⇑f) := memLp_one_iff_integrable.mp
    (memLp_of_diskSupport (by norm_num : (1:ℝ≥0∞) ≤ 2) (Lp.memLp f) R hs)
  have t : Tendsto (principalAt R μ) (cobounded ℂ) (cobounded ℂ) := principalMap_tendsto_infty hi R hs
  have c : Continuous (principalAt R μ) := continuous_id.add
    (cauchyPotential_continuous (interp_holderConjugate ⟨hθ.1.le,hθ.2.le⟩) (interpQ_lt_two hθ)
      (localizedDensity_two_memLp hθ R μ small con) R hs)
  rw [Metric.cobounded_eq_cocompact] at t
  have cl := (isProperMap_iff_tendsto_cocompact.mpr ⟨c,t⟩).isClosedMap
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ℂ :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding.singletonChartedSpace
  have op : IsOpenMap (principalAt R μ) := fun _ o =>
    Surface.Disk.surface_invariance_of_domain o c.continuousOn inj.injOn
  have co : IsClopen (range (principalAt R μ)) := ⟨cl.isClosed_range,op.isOpen_range⟩
  exact ⟨c,op,inj,range_eq_univ.mp (co.eq_univ (range_nonempty _))⟩

end Quasiconformal.AhlforsBers
end
