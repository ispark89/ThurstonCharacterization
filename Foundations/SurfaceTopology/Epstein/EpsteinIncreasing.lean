/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinLocalJordan
public import Foundations.SurfaceTopology.Orientation

/-! # Positive local coordinates increasing along a Jordan parametrization -/
@[expose] public section
open Set Filter Function Topology Surface Thurston
open scoped ComplexConjugate
noncomputable section
namespace Surface.Epstein
open Surface.Curves

theorem increasing_chart {S : Type} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [ChartedSpace Plane S] [OrientedSurface S]
    {f : ℝ → S} (hf : Simple f) {x : S} (hx : x ∈ range f) :
    ∃ (c : OpenPartialHomeomorph S ℂ) (J : Set ℝ),
      x ∈ c.source ∧ IsOpen J ∧ x ∈ f '' J ∧ StrictMonoOn (fun t => (c (f t)).re) J ∧
      Surface.Orientation.test c x ∧ ∀ᶠ y in 𝓝 x, y ∈ range f ↔ (c y).im = 0 := by
  obtain ⟨u,su,zu,h⟩ := local_jordan_chart hf.circle hx
  let c := (u.transHomeomorph (Homeomorph.prodComm ℝ ℝ)).transHomeomorph
    Complex.equivRealProdCLM.symm.toHomeomorph
  have src : x ∈ c.source := su
  have cz : c x = 0 := by
    change Complex.equivRealProdCLM.symm (u x).swap = 0
    rw [zu]
    exact map_zero Complex.equivRealProdCLM.symm
  have m : ∀ᶠ y in 𝓝 x, y ∈ range f ↔ (c y).im = 0 := by
    filter_upwards [h] with y hy
    exact hy
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨W,o,w,i⟩ := hf.cover.isLocalHomeomorph.isLocallyInjective t
  have n : ∀ᶠ s in 𝓝 t, s ∈ W ∧ f s ∈ c.source ∧ (c (f s)).im = 0 := by
    filter_upwards [o.mem_nhds w,hf.cont.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds src),hf.cont.continuousAt.eventually m] with s a b e
    exact ⟨a,b,e.mp (mem_range_self _)⟩
  obtain ⟨l,r,⟨lt,tr⟩,a⟩ := mem_nhds_iff_exists_Ioo_subset.mp n
  obtain ⟨p,lp,pt⟩ := exists_between lt
  obtain ⟨q,tq,qr⟩ := exists_between tr
  have b (s) (hs : s ∈ Icc p q) : s ∈ W ∧ f s ∈ c.source ∧ (c (f s)).im = 0 :=
    a ⟨lp.trans_le hs.1,hs.2.trans_lt qr⟩
  have cf : ContinuousOn (fun s => (c (f s)).re) (Icc p q) :=
    Complex.continuous_re.comp_continuousOn (c.continuousOn.comp hf.cont.continuousOn
      (fun s hs => (b s hs).2.1))
  have ii : InjOn (fun s => (c (f s)).re) (Icc p q) := by
    intro v hv z hz eq
    exact i (b _ hv).1 (b _ hz).1 (Subtype.ext (c.injOn (b _ hv).2.1 (b _ hz).2.1
      (Complex.ext eq ((b _ hv).2.2.trans (b _ hz).2.2.symm))))
  obtain ⟨d,sd,zd,mon,im⟩ : ∃ d : OpenPartialHomeomorph S ℂ, f t ∈ d.source ∧
      d (f t) = 0 ∧ StrictMonoOn (fun s => (d (f s)).re) (Icc p q) ∧
      ∀ᶠ y in 𝓝 (f t), y ∈ range f ↔ (d y).im = 0 := by
    rcases cf.strictMonoOn_of_injOn_Icc' (pt.trans tq).le ii with inc|dec
    · exact ⟨c,src,cz,inc,m⟩
    let d := c.transHomeomorph (Homeomorph.neg ℂ)
    refine ⟨d,src,show -c (f t) = 0 by rw [cz,neg_zero],?_,?_⟩
    · intro v hv z hz vz
      exact neg_lt_neg (dec hv hz vz)
    · filter_upwards [m] with y hy
      change y ∈ range f ↔ (-c y).im = 0
      rwa [Complex.neg_im,neg_eq_zero]
  have tt : f t ∈ f '' Ioo p q := ⟨t,⟨pt,tq⟩,rfl⟩
  rcases Surface.Orientation.either d _ sd zd with s|s
  · exact ⟨d,Ioo p q,sd,isOpen_Ioo,tt,mon.mono Ioo_subset_Icc_self,s,im⟩
  let e := d.transHomeomorph Complex.conjCLE.toHomeomorph
  refine ⟨e,Ioo p q,sd,isOpen_Ioo,tt,mon.mono Ioo_subset_Icc_self,s,?_⟩
  filter_upwards [im] with y hy
  change y ∈ range f ↔ (conj (d y)).im = 0
  rwa [Complex.conj_im,neg_eq_zero]

end Surface.Epstein
end

#print axioms Surface.Epstein.increasing_chart
