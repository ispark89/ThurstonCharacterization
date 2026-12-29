/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Asymptotic

@[expose] public section
/-! # Rigidity of geodesics via their powers

A nonzero power of a closed geodesic is represented by a strip with
rescaled height. Comparing these strips for homotopic powers forces
equal traces. A nonzero power cannot be freely homotopic to a constant. -/

open Set Filter Topology
open scoped Manifold ContDiff unitInterval
noncomputable section
namespace Surface
open Collar
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
   [IsManifold 𝓘(ℂ) ω X] {C : Cover X}

theorem power_strip (g : ClosedGeodesic C) (k : ℤ) (hk : k ≠ 0) :
    ∃ (H : ℝ) (A : StripCover X H),
      ∀ s : ℝ, A.p s = g.path (g.length * ((k:ℝ) * s)) := by
  obtain ⟨H,A,_,core⟩ := External.cyclic_strip inferInstance inferInstance g
  have nz : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have pos : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  let h := H / |(k:ℝ)|
  have hp : 0 < h := div_pos A.pos pos
  have iff (z : ℂ) : (k:ℂ)*z ∈ Strip H ↔ z ∈ Strip h := by
    change |((k:ℂ)*z).im| < H/2 ↔ |z.im| < H/|(k:ℝ)|/2
    rw [Complex.mul_im,Complex.intCast_re,Complex.intCast_im,zero_mul,add_zero,abs_mul,
        div_right_comm H,lt_div_iff₀ pos,mul_comm]
  let e : Strip h ≃ₜ Strip H := {
    toFun := fun z => ⟨(k:ℂ)*z.val, (iff _).mpr z.property⟩
    invFun := fun z => ⟨z.val/k,(iff _).mp (by rw [mul_div_cancel₀ _ nz]; exact z.property)⟩
    left_inv := fun z => Subtype.ext (mul_div_cancel_left₀ _ nz)
    right_inv := fun z => Subtype.ext (mul_div_cancel₀ _ nz)
    continuous_toFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _
    continuous_invFun := (continuous_subtypeVal.div_const _).subtype_mk _ }
  let p : ℂ → X := fun z => A.p (k*z)
  have cv : IsCoveringMap ((Strip h).domRestrict p) := A.covering.comp_homeomorph e
  have hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p (Strip h) :=
    A.holomorphic.comp (Differentiable.differentiableOn (f := fun z : ℂ => (k:ℂ)*z)
      (by fun_prop) |>.mdifferentiableOn) (fun z hz => (iff z).mpr hz)
  have per : ∀ z ∈ Strip h, ∀ j : ℤ, p (z+j) = p z := by
    intro z hz j
    unfold p
    rw [mul_add,← Int.cast_mul, A.period _ ((iff _).mpr hz)]
  refine ⟨h,⟨hp,p,cv,per,strip_inverse cv hol⟩, fun s => ?_⟩
  change A.p (k * (s:ℂ)) = _
  rw [← core,Complex.ofReal_mul,Complex.ofReal_intCast]

omit [T2Space X] in
theorem power_compare (g h : ClosedGeodesic C) (k l : ℤ)
    (H : ContinuousMap (I × I) X) (loops : ∀ t, H (t, 0) = H (t, 1))
    (first : ∀ s, H (0, s) = g.path (g.length * ((k:ℝ) * (s:ℝ))))
    (last : ∀ s, H (1, s) = h.path (h.length * ((l:ℝ) * (s:ℝ))))
    {a : ℝ} (A : StripCover X a)
    (ac : ∀ s : ℝ, A.p s = g.path (g.length * ((k:ℝ)*s))) :
    l ≠ 0 ∧ ∀ {b : ℝ} (B : StripCover X b),
      (∀ s : ℝ, B.p s = h.path (h.length * ((l:ℝ)*s))) →
      b ≤ a ∧ (b = a → h.trace ⊆ g.trace) := by
  let α : ContinuousMap I (Strip a) :=
    ⟨fun s => ⟨((s : ℝ) : ℂ), Strip.real A.pos _⟩, by fun_prop⟩
  have base (s : I) : H (0,s) = A.p (α s) := (first s).trans (ac s).symm
  have step : α 1 = StripCover.shift 1 (α 0) := by apply Subtype.ext; simp [α,StripCover.shift]
  obtain ⟨β,line,w⟩ := A.move_loop H loops α base step
  have nz : l ≠ 0 := by
    intro e
    have eq : (fun t => β t) = fun _ => β 0 := by
      apply A.covering.eq_of_comp_eq β.continuous continuous_const _ 0 rfl
      funext t
      change A.p (β t) = A.p (β 0)
      simp [line,last,e]
    have z : β 1 = β 0 := congrFun eq 1
    rw [z] at w
    simpa [StripCover.shift] using congrArg Subtype.val w
  refine ⟨nz,fun {b} B bc => ?_⟩
  obtain ⟨v,into,proj,rule,hol⟩ := A.lift_strip B.pos B.p B.holomorphic
    (fun z hz => by simpa using B.period z hz 1) β
    (fun s => (line s).trans ((last s).trans (bc s).symm)) w
  obtain ⟨le,real⟩ := StripEstimate.compare B.pos A.pos v into hol 1 (Or.inl rfl) rule
  refine ⟨le, ?_⟩
  rintro he _ ⟨t,rfl⟩
  let x := (t/h.length) / (l:ℝ)
  have eq : ((v x).re : ℂ) = v x := by
    simpa [real he x] using Complex.re_add_im (v x)
  refine ⟨g.length * ((k:ℝ)*(v x).re),?_⟩
  rw [← ac, eq, proj _ (Strip.real B.pos x), bc]
  rw [show (l:ℝ) * x = t/h.length from mul_div_cancel₀ _ (by exact_mod_cast nz),
    mul_div_cancel₀ _ h.pos.ne']

theorem geodesic_powers (g h : ClosedGeodesic C) (k l : ℤ) (ne : k ≠ 0 ∨ l ≠ 0)
    (H : ContinuousMap (I × I) X) (loops : ∀ t, H (t, 0) = H (t, 1))
    (first : ∀ s, H (0, s) = g.path (g.length * ((k:ℝ) * (s:ℝ))))
    (last : ∀ s, H (1, s) = h.path (h.length * ((l:ℝ) * (s:ℝ)))) : g.trace = h.trace := by
  let J : ContinuousMap (I × I) X := ⟨fun z => H (σ z.1,z.2), by fun_prop⟩
  have rev {a : ℝ} (A : StripCover X a) := power_compare h g l k J (fun t => loops (σ t))
    (by intro s; simpa [J] using last s) (by intro s; simpa [J] using first s) A
  have cmp {a : ℝ} (A : StripCover X a) := power_compare g h k l H loops first last A
  have kn : k ≠ 0 := by
    rcases ne with hk|hl
    · exact hk
    obtain ⟨_,B,bc⟩ := power_strip h l hl
    exact (rev B bc).1
  obtain ⟨_,A,ac⟩ := power_strip g k kn
  obtain ⟨_,B,bc⟩ := power_strip h l (cmp A ac).1
  obtain ⟨le,sub⟩ := (cmp A ac).2 B bc
  obtain ⟨ge,sup⟩ := (rev B bc).2 A ac
  exact Subset.antisymm (sup (le_antisymm ge le)) (sub (le_antisymm le ge))

end Surface
end
