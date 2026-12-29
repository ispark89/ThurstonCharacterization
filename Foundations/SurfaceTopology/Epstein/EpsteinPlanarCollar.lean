/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinComponents

@[expose] public section
open Surface.Annulus Surface.Separation
/-! # Pulling back a collar from an open embedding in the sphere

Shrink a bicollar in the ambient space to a compact band contained in
the open image, and pull the band back. The central level is unchanged.
-/
open Set Function Topology Surface Thurston Thurston.Sphere
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.Cut
open Surface.Curves

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]

theorem mid_bicollar (D : Cut S) : Bicollar (D.level mid) := by
  let q : ℝ → I := fun t => ⟨Real.arctan t / Real.pi + 1/2,by
    have l : -(1/2:ℝ) < Real.arctan t / Real.pi :=
      (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.neg_pi_div_two_lt_arctan t])
    have r : Real.arctan t / Real.pi < 1/2 :=
      (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.arctan_lt_pi_div_two t])
    exact ⟨by linarith,by linarith⟩⟩
  have cq : Continuous q :=
    ((Real.continuous_arctan.div_const Real.pi).add continuous_const).subtype_mk _
  have iq : Injective q := by
    intro a b h
    exact Real.arctan_injective ((div_left_inj₀ Real.pi_pos.ne').mp
      (add_right_cancel (congrArg Subtype.val h)))
  have q0 : q 0 = mid := Subtype.ext (by simp [q,mid])
  let F : C(Circle × ℝ,S) := ⟨fun w => D.b (w.1,q w.2),
    D.b.continuous.comp (continuous_fst.prodMk (cq.comp continuous_snd))⟩
  refine ⟨F,?_,?_⟩
  · intro x y h
    have e : (x.1,q x.2) = (y.1,q y.2) := D.inj h
    exact Prod.ext (Prod.mk.inj e).1 (iq (Prod.mk.inj e).2)
  · change range (fun z => D.b (z,q 0)) = D.level mid
    rw [q0]; rfl

theorem bicollar_pullback [T2Space T] {j : S → T} (hj : IsOpenEmbedding j)
    {C : Set S} (b : Bicollar (j '' C)) : Bicollar C := by
  have d : Disjoint (j '' C) (range j)ᶜ :=
    disjoint_left.mpr (fun _ h k => k (image_subset_range j C h))
  obtain ⟨D,lev,avoid⟩ := exists_avoiding b hj.isOpen_range.isClosed_compl d
  have sub (w : Circle × I) : D.b w ∈ range j := by
    by_contra h
    exact disjoint_left.mp avoid (mem_range_self w) h
  choose a ha using sub
  have eq : j ∘ a = D.b := funext ha
  have ca : Continuous a := hj.isEmbedding.isInducing.continuous_iff.mpr
    (by rw [eq]; exact D.b.continuous)
  have ia : Injective a := by
    intro v w e
    apply D.inj
    rw [← ha v,← ha w,e]
  let K : Cut S := ⟨⟨a,ca⟩,ia⟩
  have core : K.level mid = C := by
    apply hj.injective.image_injective
    change j '' range (fun z => a (z,mid)) = j '' C
    rw [← range_comp, ← lev]
    exact congrArg Set.range (funext (fun z => ha (z,mid)))
  rw [← core]
  exact K.mid_bicollar

theorem planar_bicollar {j : S → Y} (hj : IsOpenEmbedding j)
    {C : Set S} (hc : Nonempty (C ≃ₜ Circle)) : Bicollar C := by
  obtain ⟨r,hr⟩ := round_sphere_circle (C := j '' C)
    ⟨(hj.isEmbedding.homeomorphImage C).symm.trans hc.some⟩
  exact bicollar_pullback hj (bicollar_of_round r hr)

theorem avoiding_planar [T2Space S] {j : S → Y} (hj : IsOpenEmbedding j)
    {C G : Set S} (hc : Nonempty (C ≃ₜ Circle)) (cl : IsClosed G) (d : Disjoint C G) :
    ∃ D : Cut S, D.level mid = C ∧ Disjoint (range D.b) G :=
  exists_avoiding (planar_bicollar hj hc) cl d

end Surface.Epstein.Cut
end
open Surface.Epstein
#print axioms Cut.planar_bicollar
#print axioms Cut.avoiding_planar
