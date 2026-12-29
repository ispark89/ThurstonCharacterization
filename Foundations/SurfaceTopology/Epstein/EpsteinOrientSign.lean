/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinRegion
public import Foundations.SurfaceTopology.Epstein.EpsteinOrientGood
public import Foundations.SurfaceTopology.OrientationConj
public import Foundations.SurfaceTopology.Epstein.EpsteinIncreasing
public import Foundations.SurfaceTopology.Epstein.EpsteinOpenArc
public import Foundations.SurfaceTopology.Epstein.EpsteinSeparate

@[expose] public section
open HyperbolicSurface.Representatives Surface.Annulus
open Set Function Topology Surface Thurston Filter Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

open Surface.Orientation
open scoped ComplexConjugate

/-- Opposite sides with the same direction along the axis would make the
reflected transition have a continuous logarithm of its quotient. -/
private theorem quotient_slit {u v : ℂ} (nu : u ≠ 0)
    (h : 0 < u.re * v.re ∨ u.im * v.im < 0) :
    conj v / u ∈ Complex.slitPlane := by
  let q := conj v / u
  change q ∈ Complex.slitPlane
  by_cases hz : q.im = 0
  · have e : q * u = conj v := div_mul_cancel₀ _ nu
    left
    by_contra! le
    rcases h with h|h
    · have f := congrArg Complex.re e
      rw [Complex.mul_re,hz,zero_mul,sub_zero,Complex.conj_re] at f
      rw [← f] at h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg le (sq_nonneg u.re)]
    · have f := congrArg Complex.im e
      rw [Complex.mul_im,hz,zero_mul,add_zero,Complex.conj_im] at f
      rw [show v.im = -(q.re*u.im) by linarith] at h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg le (sq_nonneg u.im)]
  exact Or.inr hz

variable {S : Type} [TopologicalSpace S] {f : ℝ → S}
  {c d : OpenPartialHomeomorph S ℂ} {x : S}

private theorem no_reverse (cx : x ∈ c.source) (dx : x ∈ d.source)
    (o : SameOrientation x c d)
    (r : ∀ᶠ y in 𝓝[≠] x,
      0 < (c y - c x).re * (d y - d x).re ∨ (c y - c x).im * (d y - d x).im < 0) :
    False := by

  have pos : SameOrientation x c (conj ∘ d) := by
    refine ⟨fun y => Complex.log (conj (d y - d x) / (c y - c x)),?_⟩
    filter_upwards [r,self_mem_nhdsWithin,nhdsWithin_le_nhds (c.open_source.mem_nhds cx),
      nhdsWithin_le_nhds (d.open_source.mem_nhds dx)] with y h ne cy dy
    have nz : c y - c x ≠ 0 := sub_ne_zero.mpr (fun i => ne (c.injOn cy cx i))
    have good := quotient_slit nz h
    constructor
    · exact ((Complex.continuous_conj.continuousAt.comp
        ((d.continuousAt dy).sub continuousAt_const)).div
          ((c.continuousAt cy).sub continuousAt_const) nz).clog good
    · rw [Complex.exp_log (Complex.slitPlane_ne_zero good),mul_div_cancel₀ _ nz,
        map_sub,Function.comp_apply,Function.comp_apply]
  have h := (o.symm.trans pos).chart d.symm (d.map_source dx) (d.left_inv dx)
  apply no_conj_orientation (d x)
  refine h.congr ?_ ?_
  · filter_upwards [d.open_target.mem_nhds (d.map_source dx)] with y hy
    exact d.right_inv hy
  · filter_upwards [d.open_target.mem_nhds (d.map_source dx)] with y hy
    exact congrArg (conj : ℂ → ℂ) (d.right_inv hy)

variable [T2Space S]

private theorem same_direction (hf : Simple f) {J K : Set ℝ}
    (cj : StrictMonoOn (fun t => (c (f t)).re) J)
    (dk : StrictMonoOn (fun t => (d (f t)).re) K) (oj : IsOpen J) (ok : IsOpen K)
    (a : x ∈ f '' J) (b : x ∈ f '' K) :
    ∀ᶠ y in 𝓝[≠] x, y ∈ range f → 0 < (c y - c x).re * (d y - d x).re := by
  obtain ⟨t,ht,tx⟩ := a
  obtain ⟨s,hs,sx⟩ := b
  obtain ⟨n,hn⟩ := hf.inj s t (sx.trans tx.symm)
  subst s
  let L := J ∩ (fun u : ℝ => u + n) ⁻¹' K
  have ol : IsOpen L := oj.inter (ok.preimage (continuous_id.add continuous_const))
  obtain ⟨O,o,vo⟩ := walk_open hf ol
  have xO : x ∈ O := (vo x ⟨t,tx⟩).mpr ⟨t,⟨ht,hs⟩,tx⟩
  have per (u : ℝ) : f (u + n) = f u := by simpa using hf.period.zsmul n u
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (o.mem_nhds xO)] with y ne p hy
  obtain ⟨u,⟨uj,uk⟩,uy⟩ := (vo y hy).mp p
  have lt : u ≠ t := fun h => ne (uy.symm.trans ((congrArg f h).trans tx))
  rw [Complex.sub_re,Complex.sub_re,← uy,← tx]

  change u + n ∈ K at uk
  rcases lt_or_gt_of_ne lt with h|h
  · have l : (d (f (u+n))).re < (d (f (t+n))).re := dk uk hs (add_lt_add_left h _)
    rw [per,per] at l
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (cj uj ht h)) (sub_neg.mpr l)
  · have l : (d (f (t+n))).re < (d (f (u+n))).re := dk hs uk (add_lt_add_left h _)
    rw [per,per] at l
    exact mul_pos (sub_pos.mpr (cj ht uj h)) (sub_pos.mpr l)

variable [ChartedSpace Plane S] [SecondCountableTopology S] [OrientedSurface S]
  {U V : Set S}

/-- An oriented straightening, with increasing real coordinate along the arc. -/
structure Directed (f : ℝ → S) (c : OpenPartialHomeomorph S ℂ) (U : Set S) : Prop where
  op : IsOpen U
  src : U ⊆ c.source
  pos : ∀ y ∈ U, test c y
  axis : ∀ y ∈ U, y ∈ range f ↔ (c y).im = 0
  inc : ∃ J : Set ℝ, IsOpen J ∧ StrictMonoOn (fun t => (c (f t)).re) J ∧
    range f ∩ U ⊆ f '' J

theorem directed_at (hf : Simple f) (h : x ∈ range f) :
    ∃ (c : OpenPartialHomeomorph S ℂ) (U : Set S), x ∈ U ∧ Directed f c U := by
  obtain ⟨c,J,s,o,m,l,p,a⟩ := increasing_chart hf h
  obtain ⟨W,w,g⟩ := walk_open hf o
  have n := (nearby c x s).mono fun y i => i.mp p
  obtain ⟨U,sub,op,xu⟩ := mem_nhds_iff.mp (inter_mem (c.open_source.mem_nhds s)
    (inter_mem (w.mem_nhds ((g _ h).mpr m)) (n.and a)))
  exact ⟨c,U,xu,op,fun _ u => (sub u).1,fun _ u => (sub u).2.2.1,
    fun _ u => (sub u).2.2.2,J,o,l,fun y z => (g y z.1).mp (sub z.2).2.1⟩

def upper (c : OpenPartialHomeomorph S ℂ) (U : Set S) :=
  {y | y ∈ U ∧ 0 < (c y).im}

omit [SecondCountableTopology S] [OrientedSurface S] in
theorem agree_upper (hf : Simple f) (p : Directed f c U) (q : Directed f d V)
    (hx : x ∈ range f) (a : x ∈ U) (b : x ∈ V) :
    ∀ᶠ y in 𝓝 x, y ∈ upper c U ↔ y ∈ upper d V := by
  classical
  have g := goodside_of_chart c p.op p.src p.axis
  have k := goodside_of_chart d q.op q.src q.axis
  have xu := p.op.mem_nhds a
  have xv := q.op.mem_nhds b
  obtain ⟨i,hi⟩ := g.label.diff k.label (Jordan.sides hf.circle) xu xv
  change ∀ᶠ y in 𝓝 x, y ∉ range f →
    (upper c U).indicator (fun _ => (1 : ZMod 2)) y -
    (upper d V).indicator (fun _ => (1 : ZMod 2)) y = i at hi
  by_cases z : i = 0
  · filter_upwards [hi,xu,xv] with y t u v
    by_cases m : y ∈ range f
    · simp [upper,(p.axis _ u).mp m,(q.axis _ v).mp m]
    have e := sub_eq_zero.mp ((t m).trans z)
    by_cases l : y ∈ upper c U <;> by_cases r : y ∈ upper d V <;>
      simp [l,r] at e ⊢
  apply False.elim
  obtain ⟨J,oj,j,cj⟩ := p.inc
  obtain ⟨K,ok,l,dk⟩ := q.inc
  have dir := same_direction hf j l oj ok (cj ⟨hx,a⟩) (dk ⟨hx,b⟩)
  refine no_reverse (p.src a) (q.src b) ((p.pos _ a).symm.trans (q.pos _ b)) ?_

  filter_upwards [dir,nhdsWithin_le_nhds hi,nhdsWithin_le_nhds xu,
    nhdsWithin_le_nhds xv] with y dr t u v
  by_cases m : y ∈ range f
  · exact Or.inl (dr m)
  right
  rw [Complex.sub_im,Complex.sub_im,(p.axis _ a).mp hx,(q.axis _ b).mp hx,sub_zero,sub_zero]
  have diff := t m
  rcases lt_or_gt_of_ne (mt (p.axis _ u).mpr m) with l|l <;>
    rcases lt_or_gt_of_ne (mt (q.axis _ v).mpr m) with r|r
  · exact (z (by simpa [upper,u,v,l.not_gt,r.not_gt] using diff.symm)).elim
  · exact mul_neg_of_neg_of_pos l r
  · exact mul_neg_of_pos_of_neg l r
  · exact (z (by simpa [upper,u,v,l,r] using diff.symm)).elim

/-- Every topological Jordan curve on an orientable surface is two-sided. -/
theorem oriented_bicollar (hf : Simple f) : Bicollar (range f) := by
  choose c U m h using (fun x : range f => directed_at hf x.property)
  refine bicollar_of_compatible hf.circle U (fun i => upper (c i) (U i))
    (fun i => {y | y ∈ U i ∧ (c i y).im < 0})
    (fun i => goodside_of_chart (c i) (h i).op (h i).src (h i).axis) m ?_
  exact fun i k _ x => agree_upper hf (h i) (h k) x.1 x.2.1 x.2.2

end Surface.Epstein
end

