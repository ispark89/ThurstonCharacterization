/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.ReturnGeometry

@[expose] public section
/-! # Finite subdivisions in natural coordinates

Compactness reduces locally horizontal/vertical frontiers to finite grids.
Each component off the grid lies wholly in or wholly outside the region.
-/
open Complex Set Topology Filter Surface Surface.FiniteType
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat
namespace Mesh

def box (a b c d : ℝ) := transverseRect a b c d

theorem box_open (a b c d : ℝ) : IsOpen (box a b c d) :=
  transverseRect_open _ _ _ _

theorem box_prod (a b c d : ℝ) :
    box a b c d = equivRealProdCLM ⁻¹' (Ioo a b ×ˢ Ioo c d) := by
  ext z
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩

theorem box_closure {a b c d : ℝ} (ab : a < b) (cd : c < d) :
    closure (box a b c d) = equivRealProdCLM ⁻¹' (Icc a b ×ˢ Icc c d) := by
  rw [box_prod]
  change closure (equivRealProdCLM.toHomeomorph ⁻¹' (Ioo a b ×ˢ Ioo c d)) = _
  rw [← equivRealProdCLM.toHomeomorph.preimage_closure,closure_prod_eq,
    closure_Ioo ab.ne,closure_Ioo cd.ne]
  rfl

theorem box_compact {a b c d : ℝ} (ab : a < b) (cd : c < d) :
    IsCompact (closure (box a b c d)) := by
  rw [box_closure ab cd]
  exact equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)

theorem box_edge {a b c d : ℝ} (ab : a < b) (cd : c < d) {z : ℂ}
    (hz : z ∈ frontier (box a b c d)) :
    z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d := by
  rw [frontier,(box_open a b c d).interior_eq,box_closure ab cd] at hz
  change (z.re ∈ Icc a b ∧ z.im ∈ Icc c d) ∧ ¬ (a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d) at hz
  by_contra! h
  exact hz.2 ⟨lt_of_le_of_ne hz.1.1.1 h.1.symm,lt_of_le_of_ne hz.1.1.2 h.2.1,
    lt_of_le_of_ne hz.1.2.1 h.2.2.1.symm,lt_of_le_of_ne hz.1.2.2 h.2.2.2⟩

def gap (L : Finset ℝ) (a b : ℝ) : Prop :=
  a ∈ L ∧ b ∈ L ∧ a < b ∧ ∀ t ∈ L, t ∉ Ioo a b

theorem gap_through {L : Finset ℝ} {a b x : ℝ}
    (al : a ∈ L) (bl : b ∈ L) (hx : x ∈ Ioo a b) (xn : x ∉ L) :
    ∃ l r, gap L l r ∧ x ∈ Ioo l r := by
  classical
  obtain ⟨l,hl,le⟩ := Finset.exists_max_image (L.filter (· < x)) id
    ⟨a,Finset.mem_filter.mpr ⟨al,hx.1⟩⟩
  obtain ⟨r,hr,ge⟩ := Finset.exists_min_image (L.filter (x < ·)) id
    ⟨b,Finset.mem_filter.mpr ⟨bl,hx.2⟩⟩
  obtain ⟨ll,lx⟩ := Finset.mem_filter.mp hl
  obtain ⟨rl,xr⟩ := Finset.mem_filter.mp hr
  refine ⟨l,r,⟨ll,rl,lx.trans xr,?_⟩,⟨lx,xr⟩⟩
  intro t ht mem
  rcases lt_trichotomy t x with h|h|h
  · exact (not_lt_of_ge (le t (Finset.mem_filter.mpr ⟨ht,h⟩))) mem.1
  · exact xn (h ▸ ht)
  · exact (not_lt_of_ge (ge t (Finset.mem_filter.mpr ⟨ht,h⟩))) mem.2

theorem gap_eq {L : Finset ℝ} {a b c d x : ℝ} (h : gap L a b) (k : gap L c d)
    (u : x ∈ Ioo a b) (v : x ∈ Ioo c d) : a = c ∧ b = d := by
  exact ⟨le_antisymm (le_of_not_gt (fun t => k.2.2.2 a h.1 ⟨t,u.1.trans v.2⟩))
    (le_of_not_gt (fun t => h.2.2.2 c k.1 ⟨t,v.1.trans u.2⟩)),
    le_antisymm (le_of_not_gt (fun t => h.2.2.2 d k.2.1 ⟨u.1.trans v.2,t⟩))
    (le_of_not_gt (fun t => k.2.2.2 b h.2.1 ⟨v.1.trans u.2,t⟩))⟩

def cells (L : Finset ℝ) (O : Set ℂ) : Set (Set ℂ) :=
  {S | S ⊆ O ∧ ∃ a b c d, gap L a b ∧ gap L c d ∧ S = box a b c d}

theorem cells_finite (L : Finset ℝ) (O : Set ℂ) : (cells L O).Finite := by
  have l := L.finite_toSet
  apply ((l.prod (l.prod (l.prod l))).image
    (fun p : ℝ × ℝ × ℝ × ℝ => box p.1 p.2.1 p.2.2.1 p.2.2.2)).subset
  rintro S ⟨_,a,b,c,d,h,k,rfl⟩
  exact ⟨(a,b,c,d),⟨h.1,h.2.1,k.1,k.2.1⟩,rfl⟩

theorem cells_unique {L : Finset ℝ} {O S T : Set ℂ} (hs : S ∈ cells L O)
    (ht : T ∈ cells L O) {z : ℂ} (zs : z ∈ S) (zt : z ∈ T) : S = T := by
  obtain ⟨_,a,b,c,d,h,k,rfl⟩ := hs
  obtain ⟨_,e,f,g,i,m,n,rfl⟩ := ht
  obtain ⟨rfl,rfl⟩ := gap_eq (x := z.re) h m ⟨zs.1,zs.2.1⟩ ⟨zt.1,zt.2.1⟩
  obtain ⟨rfl,rfl⟩ := gap_eq (x := z.im) k n zs.2.2 zt.2.2
  rfl

theorem cells_cover {L : Finset ℝ} {O : Set ℂ} (op : IsOpen O)
    {a b c d : ℝ} (al : a ∈ L) (bl : b ∈ L) (cl : c ∈ L) (dl : d ∈ L)
    (sub : O ⊆ box a b c d)
    (cuts : ∀ z ∈ frontier O, z.re ∈ L ∨ z.im ∈ L) :
    O ⊆ closure (⋃₀ cells L O) := by
  have dens : Dense ((↑L : Set ℝ)ᶜ) := L.finite_toSet.countable.dense_compl ℝ
  have dense : Dense (equivRealProdCLM ⁻¹' ((↑L : Set ℝ)ᶜ ×ˢ (↑L : Set ℝ)ᶜ)) :=
    (dens.prod dens).preimage equivRealProdCLM.toHomeomorph.isOpenMap
  intro z hz
  apply closure_mono _ (op.inter_closure ⟨hz,dense z⟩)
  rintro w ⟨wo,wn⟩
  have wb := sub wo
  obtain ⟨l,r,h,hw⟩ := gap_through (x := w.re) al bl ⟨wb.1,wb.2.1⟩ wn.1
  obtain ⟨p,q,k,kw⟩ := gap_through (x := w.im) cl dl wb.2.2 wn.2
  have wm : w ∈ box l r p q := ⟨hw.1,hw.2,kw⟩
  have inc : box l r p q ⊆ O := by
    apply (transverseRect_convex l r p q).isPreconnected.subset_of_closure_inter_subset op ⟨w,wm,wo⟩
    rintro u ⟨hc,hu⟩
    by_contra no
    rcases cuts u ⟨hc,fun hi => no (interior_subset hi)⟩ with re|im
    · exact h.2.2.2 _ re ⟨hu.1,hu.2.1⟩
    · exact k.2.2.2 _ im hu.2.2
  exact mem_sUnion.mpr ⟨_,⟨inc,l,r,p,q,h,k,rfl⟩,wm⟩

end Mesh
end RiemannSurface.Flat
