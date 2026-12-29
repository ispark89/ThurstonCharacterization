/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.SweepBoxes

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {Y : Set X} {L H : ℝ}
local notation "D" => horizontalDomain
local notation "F" => horizontalDevelopment

namespace ReturnBox
variable (R S : ReturnBox q J)

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem inside {z : ℂ} (hz : z ∈ transverseRect 0 R.T 0 R.H) :
    z ∈ R.D ∧ R.f z ∉ J := by
  have h : z.im ∈ R.base := by rw [R.interval]; exact hz.2.2
  exact ⟨R.domain_sub ⟨⟨hz.1,hz.2.1⟩,hz.2.2⟩,
    by simpa [xy,re_add_im] using R.free _ h _ ⟨hz.1,hz.2.1⟩⟩

theorem no_reverse {y w : ℝ} (hy : y ∈ R.base) (hw : w ∈ R.base) :
    ¬ R.f =ᶠ[𝓝 (xy 0 y)] (R.f ∘ fun z => xy R.T w - (z-xy 0 y)) := by
  intro rev
  let a := xy 0 y
  let b := xy R.T w
  let τ := fun z => b+(-1:ℂ)*(z-a)
  have ev : R.f =ᶠ[𝓝 a] (R.f ∘ τ) := by simpa [τ,a,b,sub_eq_add_neg] using rev
  let K := segment ℝ a b
  have sub : K ⊆ R.D := by
    rintro _ ⟨s,t,sp,tp,st,rfl⟩
    have ly := hy
    have lw := hw
    rw [R.interval] at ly lw
    have v := (convex_Ioo 0 R.H) ly lw sp tp st
    rw [← R.interval] at v
    have e : s • a + t • b = xy (t*R.T) (s*y+t*w) := by
      apply Complex.ext <;> simp [xy,a,b]
    rw [e]
    exact R.domain _ v _ ⟨mul_nonneg tp R.length.le,by nlinarith [R.length]⟩
  have mapK : MapsTo τ K R.D := by
    rintro _ ⟨s,t,sp,tp,st,rfl⟩
    apply sub
    refine ⟨t,s,tp,sp,by linarith,?_⟩
    unfold τ
    rw [Complex.real_smul,Complex.real_smul,Complex.real_smul,Complex.real_smul]
    have e : (s:ℂ)+t = 1 := by exact_mod_cast st
    linear_combination (a+b)*e
  let m := (a+b)/2
  have mk : m ∈ K := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    rw [Complex.real_smul,Complex.real_smul]; unfold m; push_cast; ring
  have eg := R.nat.propagate_affine_germ R.op (show (-1:ℂ)^2 = 1 by norm_num) ev
    (convex_segment a b).isPreconnected (left_mem_segment ℝ _ _) sub mapK mk
  obtain ⟨U,uo,mu,_,inj⟩ := R.nat.locally_injective q R.op (sub mk)
  have ct : Continuous τ := by unfold τ; fun_prop
  have fix : τ m = m := by unfold τ m; ring
  have near : ∀ᶠ z in 𝓝 m, z ∈ U ∧ τ z ∈ U :=
    (uo.eventually_mem mu).and (ct.continuousAt (uo.mem_nhds (by rwa [fix])))
  obtain ⟨z,⟨h,zu,tu⟩,ne⟩ := (((eg.and near).filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] m ≤ 𝓝 m)).and self_mem_nhdsWithin).exists
  have e : z = τ z := inj zu tu h
  apply ne
  change z = m
  unfold τ at e fix
  linear_combination (e+fix)/2

theorem embedded (good : GoodBox R L) : InjOn R.f (flowBox R.T R.H) := by
  intro z sz u su eq
  have hy : z.im ∈ R.base := by rw [R.interval]; exact sz.2
  have hw : u.im ∈ R.base := by rw [R.interval]; exact su.2
  have e : R.f (xy z.re z.im) = R.f (xy u.re u.im) := by simpa [xy,re_add_im] using eq
  rcases R.collision R.toHorizontalRun hy hw sz.1 su.1 e with ⟨er,m⟩|⟨_,rev⟩
  · exact Complex.ext er (good.2.2 hy hw (by simpa using m.eq_of_nhds))
  exact (R.no_reverse hy hw (rev (R.back _ hw))).elim

def cuts : Set ℝ := {y ∈ Ioo 0 R.H | ∃ t ∈ Ioo 0 R.T, R.f (xy t y) ∈ frontier S.region}

theorem whole_cut {y : ℝ} (hy : y ∈ R.cuts S) {u : ℝ} (hu : u ∈ Ioo 0 R.T) :
    R.f (xy u y) ∈ frontier S.region := by
  obtain ⟨h,t,ht,hit⟩ := hy
  have mem (a : ℝ) (ha : a ∈ Ioo 0 R.T) : xy a y ∈ transverseRect 0 R.T 0 R.H := by
    simpa [transverseRect,xy] using And.intro ha.1 (And.intro ha.2 h)
  constructor
  · have c := closure_plaque (fun _ : Unit => S) R.op R.nat (fun _ h => R.inside h)
      (mem t ht) (mem u hu) (by simp [xy]) (by simpa using hit.1)
    simpa using c
  · intro bad
    apply hit.2
    rw [S.open_region.interior_eq]
    apply S.plaque R.op R.nat _ (interior_subset bad)
    intro a ha
    exact R.inside (mem a ⟨(lt_min hu.1 ht.1).trans_le ha.1,ha.2.trans_lt (max_lt hu.2 ht.2)⟩)

theorem finite_cuts (good : GoodBox R L) : (R.cuts S).Finite := by
  let T := R.cuts S
  have localF (y : ℝ) (hy : y ∈ Icc 0 R.H) :
      ∃ V ∈ 𝓝[Icc 0 R.H] y, (T ∩ V).Finite := by
    have al := S.aligned R.op R.nat.hol.continuousOn R.nat _ (good.2.1 y hy)
    let g := fun p : ℝ × ℝ => xy p.1 p.2
    have ct : Continuous g := by unfold g xy; fun_prop
    obtain ⟨r,rp,b⟩ := Metric.eventually_nhds_iff.mp (ct.continuousAt (x := (0,y)) |>.eventually al)
    obtain ⟨u,up,us⟩ := exists_between (lt_min rp R.length)
    refine ⟨Metric.ball y r,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ rp),
      (finite_singleton y).subset ?_⟩
    rintro w ⟨hw,wb⟩
    have h := b (y := (u,w)) (by
      rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos up]
      exact max_lt (lt_min_iff.mp us).1 wb) (R.whole_cut S hw ⟨up,(lt_min_iff.mp us).2⟩)
    simpa [g,xy,up.ne'] using h
  suffices (T ∩ Icc 0 R.H).Finite by
    exact this.subset (fun _ ht => ⟨ht,Ioo_subset_Icc_self ht.1⟩)
  refine isCompact_Icc.induction_on (p := fun U => (T ∩ U).Finite) (by simp)
    (fun _ _ h k => k.subset (inter_subset_inter_right _ h)) ?_ localF
  intro A B ha hb
  rw [inter_union_distrib_left]; exact ha.union hb

end ReturnBox
end Teichmuller.Hubbard
