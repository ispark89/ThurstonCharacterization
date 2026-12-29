/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Separation.SideIntersection
public import Foundations.SurfaceTopology.Annulus.AnnulusCollars

@[expose] public section
open HyperbolicSurface.Representatives Surface.Separation Surface.Curves
/-! # Parallel circles and radial annuli on a marked sphere

A Jordan disk chart gives parallel copies of a circle on a specified
side inside an arbitrary neighbourhood. The same construction works
with variable inner radius when the second circle is a radial graph.
-/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval
noncomputable section
namespace Surface.Annulus
open Pants
variable {U C D P : Set Y} {p q : Y}

/-- Interpolate radially between the boundary of a Jordan disk and a
continuous positive radial graph strictly inside the disk. -/
theorem annulus_of_radial_graph {k : ℂ → Y} (ck : Continuous k) (ik : Injective k)
    (ρ : Circle → ℝ) (cr : Continuous ρ) (hr : ∀ z, 0 < ρ z ∧ ρ z < 1) :
    ∃ (A : Set Y) (e : Circle × I ≃ₜ A),
      annulusLevel e 0 = k '' Metric.sphere (0:ℂ) 1 ∧
      annulusLevel e 1 = range (fun z : Circle => k (ρ z • (z:ℂ))) ∧
      ∀ z : Circle, ∀ t : I, (e (z,t)).val = k ((1 - (1 - ρ z) * t.val) • (z:ℂ)) := by
  let R (w : Circle × I) := 1 - (1 - ρ w.1) * w.2.val
  have pos (w : Circle × I) : 0 < R w := by
    have h := (hr w.1).2
    unfold R
    linarith [(hr w.1).1,mul_le_of_le_one_right (sub_nonneg.mpr h.le) w.2.property.2]
  let g : Circle × I → Y := fun w => k (R w • (w.1:ℂ))
  have cg : Continuous g := ck.comp ((show Continuous R from by unfold R; fun_prop).smul
    (continuous_subtypeVal.comp continuous_fst))
  have norm (w : Circle × I) : ‖R w • (w.1:ℂ)‖ = R w := by
    rw [norm_smul,Real.norm_of_nonneg (pos w).le,Circle.norm_coe,mul_one]
  have ig : Injective g := by
    rintro ⟨x,t⟩ ⟨y,u⟩ h
    have eq : R (x,t) • (x:ℂ) = R (y,u) • (y:ℂ) := ik h
    have radii : R (x,t) = R (y,u) := (norm (x,t)).symm.trans
      ((congrArg Norm.norm eq).trans (norm (y,u)))
    rw [← radii] at eq
    have xy : x = y := Subtype.ext ((smul_right_inj (pos _).ne').mp eq)
    subst y
    change 1 - (1 - ρ x) * t.val = 1 - (1 - ρ x) * u.val at radii
    have l : (1 - ρ x) * t.val = (1 - ρ x) * u.val := by linarith
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ (sub_pos.mpr (hr x).2).ne' l))
  let e := (cg.isClosedEmbedding ig).isEmbedding.toHomeomorph
  have first (z : Circle) : (e (z,0)).val = k (z:ℂ) := by
    change k ((1 - (1 - ρ z) * 0) • (z:ℂ)) = _
    simp
  refine ⟨_,e,?_,?_,fun _ _ => rfl⟩
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z,z.property,(first z).symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,first ⟨z,hz⟩⟩
  · apply congrArg Set.range
    funext z
    change k ((1 - (1 - ρ z) * 1) • (z:ℂ)) = _
    rw [mul_one,sub_sub_cancel]

/-- A parallel circle on the chosen side bounds a closed embedded
annulus with C, contained in any prescribed open neighbourhood U.
The relative isotopy fixes *every* point outside U. -/
theorem parallel_annulus_in (hc : Nonempty (C ≃ₜ Circle)) (hp : p ∈ Cᶜ)
    (op : IsOpen U) (inside : C ⊆ U) :
    ∃ (A : Set Y) (e : Circle × I ≃ₜ A),
      annulusLevel e 0 = C ∧ A ⊆ U ∧ A \ C ⊆ side C p ∧
      annulusLevel e 1 ⊆ side C p ∧
      CurveIsotopic Uᶜ C (annulusLevel e 1) := by
  obtain ⟨k,ck,_,ik,ball,edge⟩ := side_disk_chart hc hp
  let F : Circle × ℝ → Y := fun w => k (w.2 • (w.1:ℂ))
  have cf : Continuous F := ck.comp
    (continuous_snd.smul (continuous_subtypeVal.comp continuous_fst))
  obtain ⟨u,v,_,ov,hu,hv,sub⟩ := generalized_tube_lemma
    (isCompact_univ (X := Circle)) (isCompact_singleton (x := (1:ℝ)))
    (op.preimage cf)
    (by
      rintro ⟨z,t⟩ ⟨_,ht⟩
      change t = 1 at ht
      change k (t • (z:ℂ)) ∈ U
      rw [ht,one_smul]
      exact inside (edge.subset ⟨z,z.property,rfl⟩))
  obtain ⟨δ,pos,bound⟩ := Metric.isOpen_iff.mp ov 1 (hv (mem_singleton _))
  let ε := min (δ/2) (1/2)
  have ep : 0 < ε := lt_min (by linarith) (by norm_num)
  have es : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have es' : ε ≤ 1/2 := min_le_right _ _
  obtain ⟨A,e,first,_,param⟩ := annulus_of_radial_graph ck ik
    (fun _ => 1 - ε) continuous_const (fun _ => ⟨by linarith,by linarith⟩)
  rw [edge] at first
  simp only [sub_sub_cancel] at param
  have au : A ⊆ U := by
    intro x hx
    obtain ⟨⟨z,t⟩,eq⟩ := e.surjective ⟨x,hx⟩
    rw [← show (e (z,t)).val = x from congrArg Subtype.val eq,param]
    apply sub (a := (z,1 - ε * t.val))
    refine ⟨hu trivial,bound ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    have h := mul_le_of_le_one_right ep.le t.property.2
    have h' := mul_nonneg ep.le t.property.1
    constructor <;> linarith
  have core (z : Circle) (t : I) (ht : 0 < t.val) : (e (z,t)).val ∈ side C p := by
    rw [param,← ball]
    refine ⟨_,?_,rfl⟩
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg
      (by linarith [mul_le_of_le_one_right ep.le t.property.2] : 0 ≤ 1 - ε * t.val),
      Circle.norm_coe,mul_one]
    linarith [mul_pos ep ht]
  refine ⟨A,e,first,au,?_,?_,?_⟩
  · rintro x ⟨hx,miss⟩
    obtain ⟨⟨z,t⟩,eq⟩ := e.surjective ⟨x,hx⟩
    rcases t.property.1.eq_or_lt with h|h
    · have ht : t = 0 := Subtype.ext h.symm
      subst t
      exact (miss (first.subset ⟨z,congrArg Subtype.val eq⟩)).elim
    · exact (show (e (z,t)).val = x from congrArg Subtype.val eq) ▸ core z t h
  · rintro _ ⟨z,rfl⟩
    exact core z 1 zero_lt_one
  · rw [← first]
    exact annulus_ends_of_rounding (fun h => round_sphere_circle h) (Homeomorph.refl Y)
      e op.isClosed_compl (disjoint_left.mpr (fun _ hx hy => hy (au hx)))

/-- The marked version applies to any closed forbidden set, including
the union of finitely many marks and an additional disjoint curve. -/
theorem parallel_annulus (hc : Nonempty (C ≃ₜ Circle)) (hp : p ∈ Cᶜ)
    (cl : IsClosed P) (dis : Disjoint C P) :
    ∃ (A : Set Y) (e : Circle × I ≃ₜ A),
      annulusLevel e 0 = C ∧ Disjoint A P ∧ A \ C ⊆ side C p ∧
      Disjoint C (annulusLevel e 1) ∧ CurveIsotopic P C (annulusLevel e 1) := by
  obtain ⟨A,e,eq,sub,side',away,iso⟩ :=
    parallel_annulus_in hc hp cl.isOpen_compl (disjoint_left.mp dis)
  rw [compl_compl] at iso
  exact ⟨A,e,eq,disjoint_left.mpr sub,side',
    disjoint_right.mpr (fun _ h => side_sub _ _ (away h)),iso⟩


/-- For arbitrary disjoint circles, choose an exterior point of D on
the side away from C. In a chart centered there, every ray cuts out
an arc from C to its last point on D. The arcs are pairwise disjoint
and avoid both boundary circles in their interiors. Only the individual
arcs are asserted continuous; the last-hit radius can jump. -/
theorem radial_crosscuts (hc : Nonempty (C ≃ₜ Circle)) (hd : Nonempty (D ≃ₜ Circle))
    (apart : Disjoint C D) (hp : p ∈ Cᶜ) (pd : p ∈ Dᶜ)
    (out : Disjoint (side D p) C) :
    ∃ F : Circle × I → Y, Injective F ∧
      (∀ z, Continuous (fun t : I => F (z,t))) ∧
      range (fun z => F (z,0)) = C ∧
      (∀ z, F (z,1) ∈ D) ∧
      ∀ z (t : I), 0 < t.val → t.val < 1 → F (z,t) ∈ side C p \ D := by
  obtain ⟨j,cj,_,ij,ball,sph⟩ := side_disk_chart hc hp
  have center : j 0 ∈ side C p := ball.subset ⟨0,Metric.mem_ball_self zero_lt_one,rfl⟩
  have no (z : Y) (hz : z ∈ C) : z ∉ side C p := fun h => side_sub _ _ h hz
  obtain ⟨a,fix,zero⟩ := Pants.move (open_side_of_circle hc p)
    isPreconnected_connectedComponentIn center (mem_connectedComponentIn hp)
    (no _ (hc.some.symm 1).property)
  let k := a ∘ j
  have ck : Continuous k := a.continuous.comp cj
  have ik : Injective k := a.injective.comp ij
  have edge (z : Circle) : k (z:ℂ) = j (z:ℂ) :=
    fix _ (no _ (sph.subset ⟨z,z.property,rfl⟩))
  have start (z : Circle) : k (z:ℂ) ∈ C := by
    rw [edge]
    exact sph.subset ⟨z,z.property,rfl⟩
  have hit (z : Circle) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ k (r • (z:ℂ)) ∈ D ∧
      ∀ u ∈ Ioc r 1, k (u • (z:ℂ)) ∉ D := by
    let f (u : ℝ) := k (u • (z:ℂ))
    have cf : Continuous f := ck.comp (continuous_id.smul continuous_const)
    have h0 : f 0 = p := by unfold f; rw [zero_smul]; exact zero
    have h1 : f 1 ∈ C := by unfold f; rw [one_smul]; exact start z
    let L := Icc (0:ℝ) 1 ∩ f ⁻¹' D
    have lc : IsCompact L := isCompact_Icc.inter_right ((closed_of_circle hd).preimage cf)
    have ln : L.Nonempty := by
      by_contra n
      have m : f '' Icc 0 1 ⊆ Dᶜ := by
        rintro _ ⟨u,hu,rfl⟩ b
        exact n ⟨u,hu,b⟩
      have occ : p ∈ f '' Icc 0 1 := ⟨0,left_mem_Icc.mpr zero_le_one,h0⟩
      have one : f 1 ∈ f '' Icc 0 1 := ⟨1,right_mem_Icc.mpr zero_le_one,rfl⟩
      exact disjoint_left.mp out ((isPreconnected_Icc.image f cf.continuousOn
        ).subset_connectedComponentIn occ m one) h1
    obtain ⟨r,⟨hr,hrd⟩,mx⟩ := lc.exists_isMaxOn ln continuousOn_id
    change f r ∈ D at hrd
    refine ⟨r,lt_of_le_of_ne hr.1 ?_,lt_of_le_of_ne hr.2 ?_,hrd,?_⟩
    · intro h
      exact pd ((h ▸ h0 : f r = p) ▸ hrd)
    · intro h
      subst r
      exact disjoint_left.mp apart h1 hrd
    · intro u hu hy
      exact hu.1.not_ge (mx (show u ∈ L from ⟨⟨hr.1.trans hu.1.le,hu.2⟩,hy⟩))
  choose r pos small last avoid using hit
  let R (z : Circle) (t : I) := 1 - (1 - r z) * t.val
  have bounds (z : Circle) (t : I) : r z ≤ R z t ∧ R z t ≤ 1 := by
    unfold R
    have a := sub_nonneg.mpr (small z).le
    constructor <;> linarith [mul_le_of_le_one_right a t.property.2,mul_nonneg a t.property.1]
  let F (w : Circle × I) := k (R w.1 w.2 • (w.1:ℂ))
  have norm (z : Circle) (t : I) : ‖R z t • (z:ℂ)‖ = R z t := by
    rw [norm_smul,Real.norm_of_nonneg ((pos z).le.trans (bounds z t).1),Circle.norm_coe,mul_one]
  have init (z : Circle) : F (z,0) = j (z:ℂ) := by
    change k ((1 - (1 - r z) * 0) • (z:ℂ)) = _
    rw [mul_zero,sub_zero,one_smul,edge]
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · rintro ⟨z,t⟩ ⟨w,u⟩ h
    have eq : R z t • (z:ℂ) = R w u • (w:ℂ) := ik h
    have same : R z t = R w u := (norm z t).symm.trans ((congrArg Norm.norm eq).trans (norm w u))
    rw [← same] at eq
    have zw : z = w := Subtype.ext ((smul_right_inj ((pos z).trans_le (bounds z t).1).ne').mp eq)
    subst w
    unfold R at same
    have l : (1 - r z)*t.val = (1 - r z)*u.val := by linarith
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ (sub_pos.mpr (small z)).ne' l))
  · intro z
    change Continuous (fun t : I => k (R z t • (z:ℂ)))
    exact ck.comp ((show Continuous (R z) from by unfold R; fun_prop).smul continuous_const)
  · rw [← sph]
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z,z.property,(init z).symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,init ⟨z,hz⟩⟩
  · intro z
    change k ((1 - (1 - r z) * 1) • (z:ℂ)) ∈ D
    rw [mul_one,sub_sub_cancel]
    exact last z
  · intro z t ht hu
    have a' := sub_pos.mpr (small z)
    have r1 : R z t < 1 := sub_lt_self _ (mul_pos a' ht)
    have r0 : r z < R z t := by unfold R;linarith [mul_lt_of_lt_one_right a' hu]
    refine ⟨?_,avoid z _ ⟨r0,r1.le⟩⟩
    have inside : j (R z t • (z:ℂ)) ∈ side C p :=
      ball.subset ⟨_,by rw [Metric.mem_ball,dist_zero_right,norm];exact r1,rfl⟩
    by_contra bad
    have eq : F (z,t) = j (R z t • (z:ℂ)) := a.injective (fix _ bad)
    exact bad (eq.symm ▸ inside)


/-- For a marked pair with all marks in the two outer sides, the
crosscuts just constructed lie in the intervening region. -/
theorem OuterSides.crosscuts (h : OuterSides P C D p q)
    (ec : EssentialCurve P C) (ed : EssentialCurve P D) (apart : Disjoint C D) :
    ∃ F : Circle × I → Y, Injective F ∧
      (∀ z, Continuous (fun t : I => F (z,t))) ∧
      range (fun z => F (z,0)) = C ∧
      (∀ z, F (z,1) ∈ D) ∧ Disjoint (range F) P ∧
      ∀ z (t : I), 0 < t.val → t.val < 1 → F (z,t) ∉ C ∪ D := by
  have cq := away ec h.right
  have dq := away ed h.right
  obtain ⟨F,fi,cf,first,last,mid⟩ := radial_crosscuts ec.1 ed.1 apart cq dq h.right_clear
  have start (z : Circle) : F (z,0) ∈ C := first.subset ⟨z,rfl⟩
  have ok (z : Circle) (t : I) (ht : 0 < t.val) (hu : t.val < 1) :
      F (z,t) ∉ C ∪ D :=
    fun m => m.elim (side_sub _ _ (mid z t ht hu).1) (mid z t ht hu).2
  refine ⟨F,fi,cf,first,last,?_,ok⟩
  apply disjoint_left.mpr
  rintro _ ⟨⟨z,t⟩,rfl⟩ marked
  rcases t.property.1.eq_or_lt with a|a
  · rw [show t = 0 from Subtype.ext a.symm] at marked
    exact away ec marked (start z)
  rcases t.property.2.eq_or_lt with b|b
  · rw [show t = 1 from Subtype.ext b] at marked
    exact away ed marked (last z)
  rcases h.cover marked with l|r
  · have qp : q ∈ side C p := by
      rw [← same (mid z t a b).1 l]
      exact mem_connectedComponentIn cq
    exact disjoint_left.mp h.apart qp (mem_connectedComponentIn dq)
  · let g : I → Y := fun u => F (z,u)
    have av : g '' Iio 1 ⊆ Dᶜ := by
      rintro _ ⟨u,hu,rfl⟩
      rcases u.property.1.eq_or_lt with j|j
      · rw [show u = 0 from Subtype.ext j.symm]
        exact disjoint_left.mp apart (start z)
      exact (mid z u j hu).2
    have sub := (isPreconnected_Iio.image g (cf z).continuousOn).subset_connectedComponentIn
      (show F (z,t) ∈ g '' Iio 1 from ⟨t,b,rfl⟩) av
    apply disjoint_left.mp h.right_clear _ (start z)
    rw [show side D q = side D (F (z,t)) from connectedComponentIn_eq r]
    exact sub ⟨0,zero_lt_one,rfl⟩

end Surface.Annulus
end
