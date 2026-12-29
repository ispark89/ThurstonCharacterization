/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.CyclicMaximum
public import Foundations.HyperbolicSurfaces.SphereStraighteningModels

@[expose] public section
open HyperbolicSurface.Representatives

/-! # Uniformization of one marked surface and the cyclic height formula

The geometric input concerns a single surface. It contains no length or
extremal assertion, no forgetful map and no comparison between covers. -/
open Surface Thurston Set Function
open scoped Manifold ContDiff unitInterval
noncomputable section
namespace Surface
open Collar Curves

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P Q : Set S}

attribute [local instance] Punctured.topology Punctured.hausdorff
  Punctured.charted Punctured.analytic
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.analytic
namespace Punctured
variable {M : MarkedRiemannSurface S P} (A : Punctured P)

theorem lift_embedded_test (fin : P.Finite) (ha : A.Conformal M) (g : ClosedGeodesic A.cover)
    {H : ℝ} (B : StripCover A.X H) (core : ∀ t : ℝ, B.p t = g.path (g.length*t))
    {m : ℝ} (pos : 0 < m) (u : ℂ → M.X)
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (Strip m))
    (av : ∀ z ∈ Strip m, M.f.symm (u z) ∉ P)
    (per : ∀ z ∈ Strip m, u (z + 1) = u z)
    (same : Free P (fun t : ℝ => M.f.symm (u t)) (A.route g))
    (emb : ∀ z ∈ Strip m, ∀ w ∈ Strip m, u z = u w → ∃ n : ℤ, z = w + n) :
    ∃ w : ℂ → ℂ, EssentialStrip m H w ∧
      ∀ z ∈ Strip m, M.f (A.coord (B.p (w z))) = u z := by
  classical
  have into (z) (hz : z ∈ Strip m) : ∃ p, M.f (A.coord p) = u z := by
    refine ⟨A.mark.symm ⟨_,av z hz⟩,?_⟩
    unfold coord
    rw [A.mark.apply_symm_apply]
    exact M.f.apply_symm_apply _
  let v (z : ℂ) : A.X := if h : z ∈ Strip m then (into z h).choose else g.path 0
  have eq (z) (hz : z ∈ Strip m) : M.f (A.coord (v z)) = u z := by
    unfold v
    rw [dite_eq_left hz]
    exact (into z hz).choose_spec
  have hv := holomorphic_lift_on (M.f.isOpenEmbedding.comp (A.embedding fin)) ha
    (Strip.isOpen m) hol (g := v) eq
  have pv (z) (hz : z ∈ Strip m) : v (z+1) = v z := by
    apply A.inj
    apply M.f.injective
    rw [eq _ (by simpa using Strip.add_int hz 1),eq _ hz,per z hz]
  obtain ⟨a,sign,L,avoid,loop,first,last⟩ := same
  let F : ContinuousMap (I × I) A.X :=
    ⟨fun z => A.mark.symm ⟨L (σ z.1,z.2),avoid _⟩, A.mark.symm.continuous.comp
      ((L.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        continuous_snd)).subtype_mk _)⟩
  have E (t s : I) : A.coord (F (t,s)) = L (σ t,s) :=
    congrArg Subtype.val (A.mark.apply_symm_apply _)
  let α : ContinuousMap I (Strip H) :=
    ⟨fun s => ⟨↑(a * (s:ℝ)), Strip.real B.pos _⟩, by fun_prop⟩
  have base (s) : F (0,s) = B.p (α s) := by
    apply A.inj
    rw [E,unitInterval.symm_zero,last]
    exact congrArg A.coord (core _).symm
  obtain ⟨k,sk,eqk⟩ : ∃ k : ℤ, (k=1 ∨ k= -1) ∧ a = k := by
    rcases sign with rfl|rfl
    · exact ⟨1,Or.inl rfl,by simp⟩
    · exact ⟨-1,Or.inr rfl,by simp⟩
  have step : α 1 = StripCover.shift k (α 0) := by
    apply Subtype.ext
    simp [α,StripCover.shift,eqk]
  obtain ⟨β,line,rule⟩ := B.move_loop F (fun t => A.inj
    (by rw [E,E,loop])) α base step
  have endpt (s : I) : B.p (β s) = v (s:ℝ) := by
    apply A.inj
    rw [line,E,unitInterval.symm_one,first]
    exact M.f.symm_apply_eq.mpr (eq _ (Strip.real pos _)).symm
  obtain ⟨w,hw,lifted,pw,dw⟩ := B.lift_strip pos v hv pv β endpt rule
  have comm (z : ℂ) (hz : z ∈ Strip m) : M.f (A.coord (B.p (w z))) = u z := by
    rw [lifted z hz, eq z hz]
  refine ⟨w, ⟨pos,dw,hw,⟨k,sk,pw⟩,?_⟩,comm⟩
  intro z hz t ht l he
  apply emb z hz t ht
  rw [← comm z hz, ← comm t ht, he, B.period _ (hw ht) l]


/-- Total modulus of disjoint embedded cylinders in one essential class is
bounded by the cyclic cover height, even when their union is disconnected. -/
theorem pack_tests (fin : P.Finite) (ha : A.Conformal M) (g : ClosedGeodesic A.cover)
    {H : ℝ} (B : StripCover A.X H) (core : ∀ t : ℝ, B.p t = g.path (g.length*t))
    {n : ℕ} (m : Fin n → ℝ) (u : Fin n → ℂ → M.X)
    (pos : ∀ i, 0 < m i)
    (hol : ∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (u i) (Strip (m i)))
    (av : ∀ i z, z ∈ Strip (m i) → M.f.symm (u i z) ∉ P)
    (per : ∀ i z, z ∈ Strip (m i) → u i (z + 1) = u i z)
    (same : ∀ i, Free P (fun t : ℝ => M.f.symm (u i t)) (A.route g))
    (emb : ∀ i z, z ∈ Strip (m i) → ∀ w, w ∈ Strip (m i) →
      u i z = u i w → ∃ k : ℤ, z = w + k)
    (sep : ∀ i j, i ≠ j → Disjoint (u i '' Strip (m i)) (u j '' Strip (m j))) :
    ∑ i, m i ≤ H := by
  choose w data comm using fun i => A.lift_embedded_test fin ha g B core (pos i) (u i)
    (hol i) (av i) (per i) (same i) (emb i)
  apply External.groetzsch B.pos m w data
  intro i j ne z hz t ht k eq
  have h : u i z = u j t := by
    rw [← comm i z hz, ← comm j t ht, eq, B.period _ ((data j).into ht) k]
  exact disjoint_left.mp (sep i j ne) ⟨z,hz,rfl⟩ ⟨t,ht,h.symm⟩

/-- Packing directly for the existing finite-type cylinder datatype. -/
theorem pack_cylinders (fin : P.Finite) (ha : A.Conformal M) {C : Set S}
    (g : ClosedGeodesic A.cover) (hg : g.Simple) (iso : CurveIsotopic P C (A.trace g))
    {n : ℕ} (D : Fin n → Surface.FiniteType.Cylinder (M.f '' P))
    (same : ∀ i, CurveIsotopic P (M.f.symm '' (D i).core) C)
    (sep : ∀ i j, i ≠ j → Disjoint (D i).region (D j).region) :
    ∑ i, (D i).modulus ≤ Real.pi / (2*g.length) := by
  obtain ⟨H,B,scale,core⟩ := External.cyclic_strip inferInstance inferInstance g
  let d (i : Fin n) (z : ℂ) := z * ((D i).c : ℂ)
  let u (i : Fin n) (z : ℂ) := (D i).g (d i z)
  have pos (i : Fin n) : 0 < (D i).modulus := div_pos (D i).hpos (D i).cpos
  have mem (i : Fin n) (z : ℂ) : d i z ∈ strip (D i).h ↔ z ∈ strip (D i).modulus := by
    simp only [d,strip,mem_ofPred_eq,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_add,abs_mul,abs_of_pos (D i).cpos,Surface.FiniteType.Cylinder.modulus]
    rw [← lt_div_iff₀ (D i).cpos,div_right_comm]
  have eq (i : Fin n) (z : ℂ) (hz : z ∈ Strip (D i).modulus)
      (w : ℂ) (hw : w ∈ Strip (D i).modulus) :
      u i z = u i w ↔ ∃ k : ℤ, z = w + k := by
    change (D i).g (d i z) = (D i).g (d i w) ↔ _
    rw [(D i).embedded _ ((mem i _).mpr hz) _ ((mem i _).mpr hw)]
    exact exists_congr fun k => by
      dsimp [d]
      rw [← add_mul,mul_left_inj' (Complex.ofReal_ne_zero.mpr (D i).cpos.ne')]
  have hol (i : Fin n) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (u i) (Strip (D i).modulus) :=
    (D i).hol.comp ((show Differentiable ℂ (d i) by unfold d; fun_prop).mdifferentiable.mdifferentiableOn)
      (fun z hz => (mem i z).mpr hz)
  have av (i : Fin n) (z : ℂ) (hz : z ∈ Strip (D i).modulus) :
      M.f.symm (u i z) ∉ P := fun hp => (D i).avoids _ ((mem i _).mpr hz)
        ⟨_,hp,M.f.apply_symm_apply _⟩
  have per (i : Fin n) (z : ℂ) (hz : z ∈ Strip (D i).modulus) : u i (z+1) = u i z :=
    (eq i _ (by simpa [Strip] using hz) _ hz).mpr ⟨1,by simp⟩
  have simpU (i : Fin n) : Simple (fun t : ℝ => M.f.symm (u i t)) := by
    refine ⟨M.f.symm.continuous.comp ((hol i).continuousOn.comp_continuous
      Complex.continuous_ofReal (fun t => Strip.real (pos i) t)),?_,?_⟩
    · intro t
      exact congrArg M.f.symm (by simpa using per i t (Strip.real (pos i) t))
    · intro t s h
      obtain ⟨k,hk⟩ := (eq i _ (Strip.real (pos i) t) _ (Strip.real (pos i) s)).mp
        (M.f.symm.injective h)
      exact ⟨k,Complex.ofReal_injective (by push_cast; exact hk)⟩
  have rangeU (i : Fin n) : range (fun t : ℝ => M.f.symm (u i t)) = M.f.symm '' (D i).core := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨_,⟨t*(D i).c,by simp [u,d]⟩,rfl⟩
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      refine ⟨t/(D i).c,?_⟩
      simp [u,d,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (D i).cpos.ne')]
  have h := A.pack_tests fin ha g B core (fun i => (D i).modulus) u pos hol av per
    (fun i => of_iso (simpU i) (A.simple g hg) (fun t => av i t (Strip.real (pos i) t))
      (by rw [rangeU,A.route_range]; exact (same i).trans iso))
    (fun i z hz w hw => (eq i z hz w hw).mp)
    (fun i j ne => (sep i j ne).mono
      (by rintro _ ⟨z,hz,rfl⟩; exact ⟨d i z,(mem i z).mpr hz,rfl⟩)
      (by rintro _ ⟨z,hz,rfl⟩; exact ⟨d j z,(mem j z).mpr hz,rfl⟩))
  exact h.trans_eq ((eq_div_iff (mul_pos (by norm_num) g.pos).ne').mpr
    ((mul_comm _ _).trans scale))

end Punctured
end Surface
