/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import DouadyHubbard.RoundStart
@[expose] public section
open Surface Thurston Thurston.Sphere Set Filter Topology Function
open scoped Manifold OnePoint Thurston.Sphere
noncomputable section
namespace DouadyHubbard.Initial
open SphereQuadratic Surface.Pants Surface.Separation Surface.Annulus Surface.Peripheral
variable {P C W : Set Y} {p q : Y}

theorem insert_ring (fin : P.Finite) (hc : EssentialCurve P C) (hp : p ∈ P)
    (wc : IsClosed W) (wp : P ⊆ W) (awayW : Disjoint W C) {H : ℝ} (hH : 0 < H) :
    ∃ u : Y ≃ₜ Y, Positive u ∧ (∀ x ∈ side C p, u x = x) ∧
      ∃ A : Cylinder (u '' P), A.modulus = H ∧ CurveIsotopic (u '' P) A.core (u '' C) ∧
        Disjoint A.region (u '' W) ∧ Disjoint A.region (side C p) := by
  obtain ⟨q,⟨hq,nq⟩,_⟩ := cluster_size hc hp
  have pc := away hc hp
  have qc := away hc hq
  have apart : Disjoint (side C p) (side C q) :=
    disjoint_left.mpr fun _ a b => nq (by rw [same a b]; exact mem_connectedComponentIn qc)
  let K := W ∩ (side C p)ᶜ
  have kk : IsCompact K := (wc.inter (open_side hc p).isClosed_compl).isCompact
  have sub : K ⊆ side C q := fun _ h =>
    two_of_circle hc.1 pc qc (disjoint_left.mp awayW h.1) nq h.2
  obtain ⟨z,hz,sh⟩ := squeeze_compact hc.1 qc pc
    (disjoint_left.mp apart (mem_connectedComponentIn pc)) kk sub
  obtain ⟨R,rp,rs⟩ := Metric.mem_nhds_iff.mp (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds
    (x := z) ((open_side hc q).mem_nhds hz))
  have inside : disk z R ⊆ side C q := image_subset_iff.mpr rs
  obtain ⟨δ,dp,round⟩ := round_start z hH rp
  obtain ⟨u,pos,fix,mov⟩ := sh (disk z δ) ((disk_open z δ).mem_nhds
    (mem_image_of_mem _ (Metric.mem_ball_self dp)))
  have stay (x) (hx : x ∈ side C p) : u x = x := fix x (disjoint_left.mp apart hx)
  have sameC : u '' C = C := by
    have eq : EqOn u id C := fun x hx => fix x (fun h => side_sub q C h hx)
    rw [eq.image_eq, image_id]
  have out (x) (hx : x ∈ side C p) : u x ∉ disk z R := by
    rw [stay x hx]
    exact fun h => disjoint_left.mp apart hx (inside h)
  obtain ⟨A,mod,band,circ,inn⟩ := round (u '' P) (by
    rintro _ ⟨x,hx,rfl⟩ h
    exact mov ⟨wp hx,fun e => out x e h⟩)
  have ar : A.region ⊆ side C q := fun _ h => inside (band h).1
  have aw : Disjoint A.region (u '' W) := by
    apply disjoint_right.mpr
    rintro _ ⟨x,hx,rfl⟩ h
    exact (band h).2 (mov ⟨hx,fun e => out x e (band h).1⟩)
  refine ⟨u,pos,stay,A,mod,?_,aw,apart.symm.mono_left ar⟩
  rw [sameC]
  obtain ⟨small,big⟩ := inn (u q) (mov ⟨wp hq,nq⟩)
  have core : A.core ⊆ A.region := by
    rintro _ ⟨t,rfl⟩
    exact ⟨t,by change |(t:ℂ).im| < A.h/2; simpa using half_pos A.hpos,rfl⟩
  have outer : OuterSides (u '' P) C A.core p (u q) := by
    refine ⟨⟨p,hp,stay _ (mem_connectedComponentIn pc)⟩,mem_image_of_mem _ hq,
      apart.mono_right (big.trans inside),apart.mono_right (core.trans ar),
      disjoint_left.mpr (fun _ h => side_sub q C (inside (big h))),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    by_cases e : x ∈ side C p
    · exact Or.inl (by rwa [stay x e])
    exact Or.inr (small (mov ⟨wp hx,e⟩))
  have clear : Disjoint C (u '' P) := sameC ▸ disjoint_image_of_injective u.injective hc.2.1
  obtain ⟨e,l,r⟩ := outer.annulus_of_circles hc.1 circ clear
    (aw.mono core (image_mono wp)) (disjoint_right.mpr fun _ h => side_sub q C (ar (core h)))
  have free : Disjoint (betweenRegion C A.core p (u q)) (u '' P) :=
    disjoint_right.mpr fun _ h h' => h' (outer.cover h)
  have iso := annulus_ends_of_rounding (fun c => round_sphere_circle c)
    (Homeomorph.refl Y) e (fin.image u).isClosed free
  rw [← l,← r] at iso
  exact iso.symm

end DouadyHubbard.Initial
end
