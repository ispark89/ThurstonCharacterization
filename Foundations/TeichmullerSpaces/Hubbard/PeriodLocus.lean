/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.SaddleTrace

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {T : ℝ} {p : X} {D : Set ℂ} {f : ℂ → X}

def periodSet (q : QuadraticDifferential P) (T : ℝ) : Set X :=
  {p | ∃ (D : Set ℂ) (f : ℂ → X) (z : ℂ), IsOpen D ∧ NaturalDevelopment q D f ∧
    (∀ t ∈ Icc 0 T, z+(t:ℂ) ∈ D) ∧ f z = p ∧ f (z+(T:ℂ)) = p}

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem seg_near (op : IsOpen D) {z : ℂ} (seg : ∀ t ∈ Icc 0 T, z+(t:ℂ) ∈ D) :
    ∀ᶠ w in 𝓝 z, ∀ t ∈ Icc 0 T, w+(t:ℂ) ∈ D := by
  let g := fun a : ℂ × ℝ => a.1+(a.2:ℂ)
  have ct : Continuous g := by unfold g; fun_prop
  obtain ⟨U,V,uo,_,uz,vt,sub⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (op.preimage ct) (show ({z} : Set ℂ) ×ˢ Icc 0 T ⊆ g ⁻¹' D from by
      rintro ⟨w,t⟩ ⟨hw,ht⟩; change w = z at hw; subst w; exact seg t ht)
  filter_upwards [uo.mem_nhds (uz (mem_singleton _))] with w hw t ht
  exact sub (a := (w,t)) ⟨hw,vt ht⟩

theorem period_open (q : QuadraticDifferential P) (tp : 0 < T) : IsOpen (periodSet q T) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨D,f,z,op,nf,seg,rfl,e⟩
  have zd : z ∈ D := by simpa using seg 0 ⟨le_rfl,tp.le⟩
  have idz (t : ℝ) : xy (z.re+t) z.im = z+(t:ℂ) := by
    apply Complex.ext <;> simp [xy]
  have shift := horizontal_translation nf op (show z.re < z.re+T by linarith)
    (x := z.im) (by
      intro t ht
      rw [show t = z.re+(t-z.re) by ring,idz]
      exact seg _ ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    (by rw [idz,e,show xy z.re z.im = z from re_add_im z])
  rw [show xy z.re z.im = z from re_add_im z,idz] at shift
  rw [← nf.map_nhds op zd,Filter.mem_map]
  filter_upwards [seg_near op seg,shift] with w sw ew
  refine ⟨D,f,w,op,nf,sw,rfl,?_⟩
  exact (show w+(T:ℂ) = z+T+(w-z) by ring) ▸ (by simpa [add_comm,add_assoc,sub_eq_add_neg,add_left_comm] using ew.symm)

theorem period_hit (tp : 0 < T) (op : IsOpen D) (nf : NaturalDevelopment q D f)
    {u : ℂ} (seg : ∀ t ∈ Icc 0 T, u+(t:ℂ) ∈ D) (m : f u ∈ periodSet q T) :
    f (u+T) = f u := by
  obtain ⟨E,g,v,oe,ng,run,st,en⟩ := m
  have ud : u ∈ D := by simpa using seg 0 ⟨le_rfl,tp.le⟩
  have vd : v ∈ E := by simpa using run 0 ⟨le_rfl,tp.le⟩
  obtain ⟨s,ss,ev⟩ := nf.match_germs ng op oe ud vd st.symm
  have go (w : ℂ) (h : f =ᶠ[𝓝 u] (g ∘ fun z => w+s*(z-u)))
      (sub : ∀ t ∈ Icc 0 T, w+s*((u+(t:ℂ))-u) ∈ E) :
      f (u+T) = g (w+s*((u+T)-u)) := by
    let K := (fun t : ℝ => u+(t:ℂ)) '' Icc 0 T
    have hK : IsPreconnected K := isPreconnected_Icc.image _ (by fun_prop)
    have uk : u ∈ K := ⟨0,⟨le_rfl,tp.le⟩,by simp⟩
    have tk : u+(T:ℂ) ∈ K := ⟨T,⟨tp.le,le_rfl⟩,rfl⟩
    let τ := fun z : ℂ => w+s*(z-u)
    have map : MapsTo τ K E := by rintro _ ⟨t,ht,rfl⟩; exact sub t ht
    have kd : K ⊆ D := image_subset_iff.mpr seg
    let G := D ∩ τ ⁻¹' E
    let W := connectedComponentIn G u
    have ct : Continuous τ := continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
    have og : IsOpen G := op.inter (oe.preimage ct)
    have wo : IsOpen W := og.connectedComponentIn
    have we : W ⊆ G := connectedComponentIn_subset _ _
    have kw : K ⊆ W := hK.subset_connectedComponentIn uk (fun z hz => ⟨kd hz,map hz⟩)
    have nτ : NaturalDevelopment q (τ ⁻¹' E) (g ∘ τ) := by
      have he : τ = (fun z => s*(z-(u-s*w))) := by
        funext z
        dsimp [τ]
        linear_combination -w*ss
      rw [he]
      exact ng.affine_precomp oe ss
    have eq : EqOn f (g ∘ τ) W :=
      holomorphic_eqOn_of_eventuallyEq wo isPreconnected_connectedComponentIn
        (nf.hol.mono (we.trans inter_subset_left)) (nτ.hol.mono (we.trans inter_subset_right))
        (kw uk) h
    exact eq (kw tk)
  rcases sq_eq_one_iff.mp ss with rfl|rfl
  · simpa using go v ev (by intro t ht; simpa using run t ht) |>.trans (by simpa using en)
  have sh := horizontal_translation ng oe (show v.re < v.re+T by linarith)
    (x := v.im) (by
      intro t ht
      convert run (t-v.re) ⟨by linarith [ht.1],by linarith [ht.2]⟩ using 1
      apply Complex.ext <;> simp [xy])
    (by rw [show xy v.re v.im = v from re_add_im v,show xy (v.re+T) v.im = v+T by
              apply Complex.ext <;> simp [xy],st,en])
  rw [show xy v.re v.im = v from re_add_im v,show xy (v.re+T) v.im = v+T by
        apply Complex.ext <;> simp [xy]] at sh
  have td : Tendsto (fun z : ℂ => v+ -1*(z-u)) (𝓝 u) (𝓝 v) := by
    simpa using (show Continuous (fun z : ℂ => v+ -1*(z-u)) by fun_prop).continuousAt (x := u) |>.tendsto
  have h : f =ᶠ[𝓝 u] (g ∘ fun z => v+T+ -1*(z-u)) := by
    filter_upwards [ev,td.eventually sh] with z hz he
    rw [hz,Function.comp_apply,he,Function.comp_apply,Function.comp_apply]
    congr 1; ring
  rw [go (v+T) h (by
    intro t ht
    convert run (T-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩ using 1
    push_cast; ring)]
  simpa using st
end Teichmuller.Hubbard
