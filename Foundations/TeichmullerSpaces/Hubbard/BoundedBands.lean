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
  {J : Set ℝ} {f : ℂ → X} {c : ℝ}

private theorem band_interval [MeasurableSpace X] [BorelSpace X]
    (C : StretchAtlas q h pos) [IsFiniteMeasure C.sourceArea]
    (o : IsOpen J) (cv : Convex ℝ J) (ne : J.Nonempty)
    (nf : NaturalDevelopment q (Complex.im ⁻¹' J) f) (cp : 0 < c)
    (inj : ∀ z : ℂ, z.im ∈ J → ∀ w : ℂ, w.im ∈ J → f z = f w →
      ∃ k : ℤ, z = w + (k:ℂ)*(c:ℂ)) :
    ∃ a b, a < b ∧ J = Ioo a b := by
  let B := (C.sourceArea univ).toReal / c
  have bound (a b : ℝ) (ha : a ∈ J) (hb : b ∈ J) : b - a ≤ B := by
    let S := Ico (0:ℝ) c ×ˢ Ioo a b
    let E := measurableEquivRealProd ⁻¹' S
    have ms : MeasurableSet S := measurableSet_Ico.prod measurableSet_Ioo
    have me : MeasurableSet E := ms.preimage measurableEquivRealProd.measurable
    have sub : E ⊆ Complex.im ⁻¹' J :=
      fun z hz => cv.ordConnected.out ha hb (Ioo_subset_Icc_self hz.2)
    have one : InjOn f E := by
      intro z hz w hw eq
      obtain ⟨k,hk⟩ := inj z (sub hz) w (sub hw) eq
      have re : z.re - k • c = w.re := by rw [hk]; simp [zsmul_eq_mul]
      obtain ⟨m,_,uniq⟩ := existsUnique_sub_zsmul_mem_Ico cp z.re 0
      have hm : k = m := uniq _ (by dsimp only; rw [re,zero_add]; exact hw.1)
      have h0 : 0 = m := uniq _ (by dsimp only; rw [zero_smul,sub_zero,zero_add]; exact hz.1)
      simpa [hm.trans h0.symm] using hk
    have area : ENNReal.ofReal ((b-a)*c) ≤ C.sourceArea univ := by
      rw [show ENNReal.ofReal ((b-a)*c) = volume E from ?_,
        ← C.source_natural_injOn (o.preimage continuous_im) nf sub me one]
      · exact measure_mono (subset_univ _)
      rw [show volume E = volume S from
        volume_preserving_equiv_real_prod.measure_preimage ms.nullMeasurableSet]
      change _ = (volume.prod volume) S
      rw [show S = _ from rfl,Measure.prod_prod,Real.volume_Ico,Real.volume_Ioo,sub_zero,
        mul_comm (b-a),← ENNReal.ofReal_mul cp.le]
    exact (le_div_iff₀ cp).mpr ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp area)
  obtain ⟨t,ht⟩ := ne
  have lo : BddBelow J := ⟨t-B,fun y hy => by linarith [bound y t hy ht]⟩
  have hi : BddAbove J := ⟨t+B,fun y hy => by linarith [bound t y ht hy]⟩
  have inside : J ⊆ Ioo (sInf J) (sSup J) := by
    intro y hy
    obtain ⟨l,ly,lj⟩ := ((show ∀ᶠ l in 𝓝[<] y, l < y from self_mem_nhdsWithin).and
      (show ∀ᶠ l in 𝓝[<] y, l ∈ J from mem_nhdsWithin_of_mem_nhds (o.mem_nhds hy))).exists
    obtain ⟨r,yr,rj⟩ := ((show ∀ᶠ r in 𝓝[>] y, y < r from self_mem_nhdsWithin).and
      (show ∀ᶠ r in 𝓝[>] y, r ∈ J from mem_nhdsWithin_of_mem_nhds (o.mem_nhds hy))).exists
    exact ⟨(csInf_le lo lj).trans_lt ly,yr.trans_le (le_csSup hi rj)⟩
  refine ⟨_,_,(inside ht).1.trans (inside ht).2,subset_antisymm inside ?_⟩
  intro y hy
  obtain ⟨l,lj,ly⟩ := exists_lt_of_csInf_lt (show J.Nonempty from ⟨t,ht⟩) hy.1
  obtain ⟨r,rj,yr⟩ := exists_lt_of_lt_csSup (show J.Nonempty from ⟨t,ht⟩) hy.2
  exact cv.ordConnected.out lj rj ⟨ly.le,yr.le⟩

/-- A periodic band embedded modulo one horizontal period is a flat cylinder.
The finite source area bounds the height, even for an initially unbounded band. -/
theorem bounded_cylinder [MeasurableSpace X] [BorelSpace X]
    (C : StretchAtlas q h pos) [IsFiniteMeasure C.sourceArea]
    (o : IsOpen J) (cv : Convex ℝ J) (ne : J.Nonempty)
    (nf : NaturalDevelopment q (Complex.im ⁻¹' J) f) (cp : 0 < c)
    (per : ∀ z : ℂ, z.im ∈ J → f (z+c) = f z)
    (inj : ∀ z : ℂ, z.im ∈ J → ∀ w : ℂ, w.im ∈ J → f z = f w →
      ∃ k : ℤ, z = w + (k:ℂ)*(c:ℂ)) :
    ∃ A : Surface.FiniteType.Cylinder P, NaturalDevelopment q (strip A.h) A.g ∧
      A.region = f '' (Complex.im ⁻¹' J) := by
  obtain ⟨a,b,ab,e⟩ := band_interval C o cv ne nf cp inj
  let d : ℂ := ((a+b)/2:ℝ) * Complex.I
  let τ := fun z : ℂ => z+d
  have dom (z : ℂ) : z ∈ strip (b-a) ↔ (τ z).im ∈ J := by
    rw [e]
    change |z.im| < (b-a)/2 ↔ _
    simp only [abs_lt,mem_Ioo,τ,d,add_im,mul_I_im,ofReal_re]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
  have nt : NaturalDevelopment q (strip (b-a)) (f ∘ τ) := by
    have n : NaturalDevelopment q (τ ⁻¹' (Complex.im ⁻¹' J)) (f ∘ τ) := by
      rw [show τ = fun z => (1:ℂ)*(z- -d) by funext z; simp [τ]]
      exact nf.affine_precomp (o.preimage continuous_im) (by norm_num)
    exact n.mono (fun z hz => (dom z).mp hz)
  have emb (z : ℂ) (hz : z ∈ strip (b-a)) (w : ℂ) (hw : w ∈ strip (b-a)) :
      (f ∘ τ) z = (f ∘ τ) w ↔ ∃ k : ℤ, z = w + (k:ℂ)*(c:ℂ) := by
    constructor
    · intro eq
      obtain ⟨k,hk⟩ := inj _ ((dom z).mp hz) _ ((dom w).mp hw) eq
      refine ⟨k,add_right_cancel (b := d) ?_⟩
      simpa [τ,add_right_comm w d] using hk
    rintro ⟨k,rfl⟩
    have p : Function.Periodic (fun t : ℝ => f (τ w + t)) c := by
      intro t
      simpa [add_assoc] using per (τ w + t) (by simpa using (dom w).mp hw)
    have eq := p.zsmul k 0
    simp only [zero_add,zsmul_eq_mul,ofReal_mul,ofReal_intCast,ofReal_zero,add_zero] at eq
    simpa [τ,add_right_comm w d] using eq
  let A : Cylinder P := ⟨b-a,c,sub_pos.mpr ab,cp,f ∘ τ,nt.hol,nt.avoids,emb⟩
  refine ⟨A,nt,subset_antisymm ?_ ?_⟩
  · rintro _ ⟨z,hz,rfl⟩; exact ⟨τ z,(dom z).mp hz,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  have eq : τ (z-d) = z := sub_add_cancel z d
  exact ⟨z-d,(dom _).mpr (by rw [eq]; exact hz),congrArg f eq⟩

end Teichmuller.Hubbard
