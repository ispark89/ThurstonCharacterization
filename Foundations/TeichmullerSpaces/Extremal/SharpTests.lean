/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.ForwardTypes
@[expose] public section
open Surface Surface.FiniteType
/-! # Sharpness tests do not strengthen the original extremality assumption -/
open Surface Thurston Set
noncomputable section
namespace Teichmuller.Extremal
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
  {M N : MarkedRiemannSurface S P}

theorem witnesses_at_distance (M N : MarkedRiemannSurface S P) :
    HeightWitness M N (Real.exp (2 * heightDistance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N))) := by
  intro k hk h
  let x := TeichmullerSpace.mk M
  let y := TeichmullerSpace.mk N
  have kp : 0 < k := zero_lt_one.trans_le hk
  have kn := Real.log_nonneg hk
  have strict : Real.log k < 2 * heightDistance x y := (Real.log_lt_iff_lt_exp kp).mpr h
  by_contra! no
  have bd : heightDistance x y ≤ Real.log k / 2 := by
    apply csSup_le ⟨0,Or.inl rfl⟩
    rintro _ (rfl|⟨C,c,rfl⟩)
    · exact div_nonneg kn (by norm_num)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have pos (z : TeichmullerSpace S P) : 0 ≤ cylinderHeight z C true :=
      Real.sSup_nonneg (by rintro _ ⟨_,_,t⟩; exact t.1.le)
    rcases (pos y).eq_or_lt with b|b
    · rw [← b,div_zero,Real.log_zero]; exact kn
    rcases (pos x).eq_or_lt with a|a
    · rw [← a,zero_div,Real.log_zero]; exact kn
    exact Real.log_le_log (div_pos a b) ((div_le_iff₀ b).mpr (no C c b))
  linarith

theorem _root_.Surface.FiniteType.HeightExtremalPair.sharp_representatives (h : HeightExtremalPair M N) :
    SharpRepresentatives M N := by
  unfold SharpRepresentatives
  split
  · exact ⟨_,h.2.1,h.2.2.1,witnesses_at_distance M N⟩
  · exact ⟨h.1,h.2.1,h.2.2.1⟩

end Teichmuller.Extremal
end
