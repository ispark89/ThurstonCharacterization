/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.GlobalPieces

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}

omit [T2Space X] in
/-- Cut a flat cylinder along a single transverse seam. -/
theorem cylinder_box (A : Cylinder P) (nf : NaturalDevelopment q (strip A.h) A.g) :
    ∃ (J : Set X) (R : ReturnBox q J), R.cylinder = true ∧
      InjOn R.f (flowBox R.T R.H) ∧ R.region ⊆ A.region ∧ A.region ⊆ closure R.region := by
  let a := -(A.h/2)
  let b := A.h/2
  have ab : a < b := by unfold a b; linarith [A.hpos]
  let J := (fun y => A.g (xy 0 y)) '' Ioo a b
  let K := {z : ℂ | z ∈ strip A.h ∧ z.re ∈ Ico 0 A.c}
  have ik : InjOn A.g K := by
    intro z hz w hw eq
    obtain ⟨k,hk⟩ := (A.embedded z hz.1 w hw.1).mp eq
    have re : z.re - k • A.c = w.re := by rw [hk]; simp [zsmul_eq_mul]
    obtain ⟨m,_,uniq⟩ := existsUnique_sub_zsmul_mem_Ico A.cpos z.re 0
    have hm : k = m := uniq _ (by dsimp only; rw [re,zero_add]; exact hw.2)
    have h0 : 0 = m := uniq _ (by dsimp only; rw [zero_smul,sub_zero,zero_add]; exact hz.2)
    simpa [hm.trans h0.symm] using hk
  have op : IsOpen (strip A.h) := isOpen_lt continuous_im.abs continuous_const
  have dom (t y : ℝ) (hy : y ∈ Ioo a b) : xy t y ∈ strip A.h := by
    simpa [strip,xy,abs_lt,a,b] using hy
  have seam (y : ℝ) (hy : y ∈ Ioo a b) : A.g (xy 0 y) = A.g (xy A.c y) := by
    apply ((A.embedded _ (dom A.c y hy) _ (dom 0 y hy)).mpr ?_).symm
    exact ⟨1,by simp [xy,add_comm]⟩
  have ret (y : ℝ) (hy : y ∈ Ioo a b) : FirstReturn (strip A.h) A.g J y A.c := by
    refine ⟨A.cpos,fun t _ => dom t y hy,⟨y,hy,rfl⟩,⟨y,hy,seam y hy⟩,?_⟩
    rintro t ht ⟨v,hv,e⟩
    have eq := ik (x₁ := xy 0 v) (x₂ := xy t y)
      ⟨dom _ _ hv,by simpa [xy] using A.cpos⟩
      ⟨dom _ _ hy,by simpa [xy] using (show t ∈ Ico 0 A.c from ⟨ht.1.le,ht.2⟩)⟩ e
    exact ht.1.ne (by simpa [xy] using congrArg Complex.re eq)
  let B := returnBox_of_interval ab A.cpos op nf ret
  let τ := fun z : ℂ => z + (a:ℂ)*I
  have shift (t y : ℝ) : τ (xy t y) = xy t (y+a) := by simp [τ,xy]; ring
  have sb (y : ℝ) (hy : y ∈ B.base) : B.f (xy 0 y) = B.f (xy B.T y) := by
    change y ∈ Ioo 0 (b-a) at hy
    change A.g (τ (xy 0 y)) = A.g (τ (xy A.c y))
    rw [shift,shift]
    exact seam (y+a) ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have sub (z : ℂ) (hz : z ∈ flowBox B.T B.H) : τ z ∈ K := by
    change z.re ∈ Ioo 0 A.c ∧ z.im ∈ Ioo 0 (b-a) at hz
    refine ⟨B.domain_sub hz,?_⟩
    simpa [τ] using (show z.re ∈ Ico 0 A.c from ⟨hz.1.1.le,hz.1.2⟩)
  refine ⟨J,{B with cylinder := true, seam := fun _ => sb},rfl,?_,?_,?_⟩
  · intro z hz w hw e
    exact add_right_cancel (ik (sub z hz) (sub w hw) e)
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨τ z,(sub z hz).1,rfl⟩
  change A.region ⊆ closure B.region
  have mem (y : ℝ) (hy : y ∈ Ioo a b) (t : ℝ) (ht : t ∈ Ioo 0 A.c) :
      A.g (xy t y) ∈ B.region := by
    refine ⟨xy t (y-a),?_,?_⟩
    · change (xy t (y-a)).re ∈ Ioo 0 A.c ∧ (xy t (y-a)).im ∈ Ioo 0 (b-a)
      simpa [xy] using And.intro ht (show y-a ∈ Ioo 0 (b-a) from
        ⟨by linarith [hy.1],by linarith [hy.2]⟩)
    change A.g (τ (xy t (y-a))) = _
    rw [shift,sub_add_cancel]
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico A.cpos w.re 0
  let z := w - (k : ℂ) * (A.c : ℂ)
  have hz : z ∈ strip A.h := by simpa [z,strip] using hw
  have x : z.re ∈ Ico 0 A.c := by simpa [z,zsmul_eq_mul] using hk
  have y : z.im ∈ Ioo a b := abs_lt.mp hz
  have e := (A.embedded _ hw _ hz).mpr ⟨k,by simp [z]⟩
  rw [e,← show xy z.re z.im = z from re_add_im z]
  rcases x.1.eq_or_lt with eq|lt
  · rw [← eq]
    have ct : Continuous (fun t => xy t z.im) := by unfold xy; fun_prop
    have td : Tendsto (fun t => A.g (xy t z.im)) (𝓝[>] 0) (𝓝 (A.g (xy 0 z.im))) :=
      (nf.hol.continuousOn.continuousAt (op.mem_nhds (dom 0 _ y))).tendsto.comp
        (ct.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    apply mem_closure_of_tendsto td
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds A.cpos)] with t ht hs
    exact mem _ y _ ⟨ht,hs⟩
  exact subset_closure (mem _ y _ ⟨lt,x.2⟩)
end Teichmuller.Hubbard
