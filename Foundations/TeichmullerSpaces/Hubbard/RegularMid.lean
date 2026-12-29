/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.MidRule

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X} {q : QuadraticDifferential P} {K : ℝ}

private theorem avg_shrink {z : ℂ} {S : Set ℂ} (n : S ∈ 𝓝 z) :
    ∃ V ∈ 𝓝 z, ∀ a ∈ V, ∀ b ∈ V, (a+b)/2 ∈ S := by
  have t : Tendsto (fun w : ℂ × ℂ => (w.1+w.2)/2) (𝓝 (z,z)) (𝓝 z) := by
    have t := (show Continuous (fun w : ℂ × ℂ => (w.1+w.2)/2) by fun_prop).tendsto (z,z)
    simpa only [show (z+z)/2 = z by ring] using t
  exact diagonal_shrink (p := fun a b => (a+b)/2 ∈ S) (t n)

omit [T2Space X] in
/-- A midpoint formula in one natural coordinate implies the same formula
in every natural coordinate through the point. -/
theorem midRule_of_chart {Y : Set X} {d : ↥Y → ↥Y → ℝ} {m : ↥Y → ↥Y → ↥Y}
    {x : ↥Y} {D : Set ℂ} {f : ℂ → X} (op : IsOpen D) (nf : NaturalDevelopment q D f)
    {z : ℂ} (hz : z ∈ D) (e : f z = x.val) {V : Set ℂ} (vn : V ∈ 𝓝 z)
    (formula : ∀ u ∈ V, ∀ v ∈ V, ∀ a b : ↥Y, f u = a.val → f v = b.val →
      d a b = max |(u-v).re| (1/K*|(u-v).im|) ∧ (m a b).val = f ((u+v)/2)) :
    MidRule q K d m x := by
  intro E g oe ng p hp ep
  obtain ⟨s,ss,near⟩ := ng.match_germs nf oe op hp hz (ep.trans e.symm)
  let φ := fun w : ℂ => z+s*(w-p)
  have t : Tendsto φ (𝓝 p) (𝓝 z) := by
    simpa [φ] using (show Continuous φ by unfold φ; fun_prop).tendsto p
  let S := {w | g w = f (φ w)}
  have sn : S ∈ 𝓝 p := near
  obtain ⟨T,tn,h⟩ := avg_shrink sn
  refine ⟨(φ ⁻¹' V ∩ S) ∩ T,inter_mem (inter_mem (t vn) sn) tn,?_⟩
  intro u hu v hv a b ea eb
  have eu : g u = f (φ u) := hu.1.2
  have ev : g v = f (φ v) := hv.1.2
  obtain ⟨ed,em⟩ := formula (φ u) hu.1.1 (φ v) hv.1.1 a b
    (eu.symm.trans ea) (ev.symm.trans eb)
  constructor
  · rw [ed,show φ u - φ v = s*(u-v) by unfold φ; ring]
    rcases sq_eq_one_iff.mp ss with rfl|rfl <;> simp only [one_mul,neg_one_mul,neg_re,neg_im,abs_neg]
  · have em' : g ((u+v)/2) = f (φ ((u+v)/2)) := h _ hu.2 _ hv.2
    rw [em,em',show φ ((u+v)/2) = (φ u+φ v)/2 by unfold φ; ring]

omit [T2Space X] in
private theorem regular_model {Y F : Set X} (kp : 0<K) (x : ↥Y) (reg : x.val ∉ singularSet q)
    (kind : x.val ∈ interior Y ∨ SquareBoundary q Y F x.val) :
    ∃ (D : Set ℂ) (f : ℂ → X) (Z : Set ℂ) (d : ↥Z → ↥Z → ℝ) (m : ↥Z → ↥Z → ↥Z),
      IsOpen D ∧ NaturalDevelopment q D f ∧ (0:ℂ) ∈ D ∧ f 0 = x.val ∧
      (∀ᶠ u in 𝓝 (0:ℂ), f u ∈ Y ↔ u ∈ Z) ∧ LocalMid d m univ ∧
      (∀ y : ↥Z, (y.val ≠ 0 ∨ x.val ∉ F) → ∃ V ∈ 𝓝 y, ∀ u ∈ V, ∀ v ∈ V,
        d u v = max |(u.val-v.val).re| (1/K*|(u.val-v.val).im|) ∧
        (m u v).val = (u.val+v.val)/2) := by
  have chart : ∃ (D : Set ℂ) (f : ℂ → X) (Z : Set ℂ) (σ τ : ℝ),
      IsOpen D ∧ NaturalDevelopment q D f ∧ (0:ℂ) ∈ D ∧ f 0 = x.val ∧
      (∀ᶠ u in 𝓝 (0:ℂ), f u ∈ Y ↔ u ∈ Z) ∧ (σ=1 ∨ σ= -1) ∧ (τ=1 ∨ τ= -1) ∧
      ((x.val ∈ F ∧ Z = {u : ℂ | 0 ≤ σ*u.re ∨ 0 ≤ τ*u.im}) ∨
      Z = {u : ℂ | 0 ≤ σ*u.re} ∨ Z = {u : ℂ | 0 ≤ τ*u.im} ∨ Z = univ) := by
    rcases kind with inside|⟨D,f,σ,τ,op,nf,h0,e,hs,ht,bc⟩
    · obtain ⟨_,D,_,f,_,op,_,h0,_,e,_,_,_,_,_,nf,_⟩ := regular_local_development reg
      refine ⟨D,f,univ,1,1,op,nf,h0,e,?_,Or.inl rfl,Or.inl rfl,Or.inr (Or.inr (Or.inr rfl))⟩
      have ct := nf.hol.continuousOn.continuousAt (op.mem_nhds h0)
      have n : Y ∈ 𝓝 (f 0) := by rw [e]; exact mem_interior_iff_mem_nhds.mp inside
      filter_upwards [ct n] with u hu
      exact iff_of_true hu (mem_univ _)
    rcases bc with ⟨xc,ev⟩|ev|ev
    · exact ⟨D,f,_,σ,τ,op,nf,h0,e,ev,hs,ht,Or.inl ⟨xc,rfl⟩⟩
    · exact ⟨D,f,_,σ,τ,op,nf,h0,e,ev,hs,ht,Or.inr (Or.inl rfl)⟩
    exact ⟨D,f,_,σ,τ,op,nf,h0,e,ev,hs,ht,Or.inr (Or.inr (Or.inl rfl))⟩
  obtain ⟨D,f,Z,σ,τ,op,nf,h0,e,hz,hs,ht,bc⟩ := chart
  obtain ⟨d,m,lm,rule⟩ := wedge_mid kp σ τ hs ht Z (x.val ∈ F) bc
  exact ⟨D,f,Z,d,m,op,nf,h0,e,hz,lm,rule⟩

omit [T2Space X] in
/-- On a regular point of the excised surface, pull the model metric
and midpoint back through a small injective natural coordinate. -/
theorem regular_mid {Y F : Set X} (kp : 0<K) (x : ↥Y) (reg : x.val ∉ singularSet q)
    (kind : x.val ∈ interior Y ∨ SquareBoundary q Y F x.val) :
    ∃ (d : ↥Y → ↥Y → ℝ) (m : ↥Y → ↥Y → ↥Y) (U : Set ↥Y),
      U ∈ 𝓝 x ∧ LocalMid d m U ∧ ∀ y ∈ U, (y ≠ x ∨ x.val ∉ F) → MidRule q K d m y := by
  obtain ⟨D,f,Z,d,m,op,nf,h0,e,ev,lm,rule⟩ := regular_model kp x reg kind
  obtain ⟨V,vo,v0,vd,inj⟩ := nf.locally_injective q op h0
  obtain ⟨W,sub,wo,w0⟩ := mem_nhds_iff.mp (ev.and (vo.eventually_mem v0))
  have model (u : ℂ) (hu : u ∈ W) : f u ∈ Y ↔ u ∈ Z := (sub hu).1
  have wd : W ⊆ D := fun _ hu => vd (sub hu).2
  let g := Function.invFunOn f V
  have inv (u : ℂ) (hu : u ∈ W) : g (f u) = u := inj.leftInvOn_invFunOn (sub hu).2
  have io : IsOpen (f '' W) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨u,hu,rfl⟩
    rw [← nf.map_nhds op (wd hu)]
    exact image_mem_map (wo.mem_nhds hu)
  have cg (a : X) (ha : a ∈ f '' W) : ContinuousAt g a := by
    obtain ⟨u,hu,rfl⟩ := ha
    change Tendsto g (𝓝 (f u)) (𝓝 (g (f u)))
    rw [inv u hu,← nf.map_nhds op (wd hu),tendsto_map'_iff]
    apply tendsto_id.congr'
    filter_upwards [wo.mem_nhds hu] with w hw
    exact (inv w hw).symm
  let z : ↥Z := ⟨0,(model _ w0).mp (e.symm ▸ x.property)⟩
  let t := fun a : ↥Y => pin z (g a.val)
  let j := fun b : ↥Z => pin x (f b.val)
  let A := (Subtype.val : ↥Y → X) ⁻¹' (f '' W)
  have ao : IsOpen A := io.preimage continuous_subtypeVal
  have ax : x ∈ A := ⟨0,w0,e⟩
  have gt (a : ↥Y) (ha : a ∈ A) : g a.val ∈ W ∧ f (g a.val) = a.val ∧ g a.val ∈ Z := by
    obtain ⟨u,hu,ea⟩ := ha
    rw [← ea,inv u hu]
    exact ⟨hu,rfl,(model u hu).mp (ea.symm ▸ a.property)⟩
  have tv (a : ↥Y) (ha : a ∈ A) : (t a).val = g a.val := pin_val z (gt a ha).2.2
  have jt : ∀ᶠ a in 𝓝 x, ContinuousAt t a ∧ j (t a) = a := by
    filter_upwards [ao.mem_nhds ax] with a ha
    constructor
    · apply pin_ct z ((cg a.val ha).comp continuousAt_subtypeVal)
      filter_upwards [ao.mem_nhds ha] with b hb
      exact (gt b hb).2.2
    · unfold j
      rw [tv _ ha,(gt a ha).2.1,pin_sub]
  have tj : ∀ᶠ b in 𝓝 (t x), ContinuousAt j b ∧ t (j b) = b := by
    have tx : (t x).val ∈ W := (tv x ax).symm ▸ (gt x ax).1
    filter_upwards [continuous_subtypeVal.continuousAt (wo.mem_nhds tx)] with b hb
    constructor
    · apply pin_ct x ((nf.hol.continuousOn.continuousAt
        (op.mem_nhds (wd hb))).comp continuousAt_subtypeVal)
      filter_upwards [continuous_subtypeVal.continuousAt (wo.mem_nhds hb)] with c hc
      exact (model _ hc).mpr c.property
    · unfold t j
      rw [pin_val x ((model _ hb).mpr b.property),inv _ hb,pin_sub]
  obtain ⟨U,un,localU⟩ := mid_transport t j jt tj univ_mem lm
  refine ⟨_,_,U ∩ A,inter_mem un (ao.mem_nhds ax),localU.mono inter_subset_left,?_⟩
  intro y hy away
  have hw : (t y).val ∈ W := (tv y hy.2).symm ▸ (gt y hy.2).1
  have ey : f (t y).val = y.val := by rw [tv y hy.2,(gt y hy.2).2.1]
  have away' : (t y).val ≠ 0 ∨ x.val ∉ F := away.imp_left fun ne h =>
    ne (Subtype.ext (ey.symm.trans ((congrArg f h).trans e)))
  obtain ⟨B,bn,formula⟩ := rule (t y) away'
  obtain ⟨S,sn,inc⟩ := subtype_nhds bn
  obtain ⟨T,tn,avg⟩ := avg_shrink (wo.mem_nhds hw)
  have back {u : ℂ} (hu : u ∈ W ∩ S ∩ T) {a : ↥Y} (ea : f u = a.val) :
      (t a).val = u ∧ t a ∈ B := by
    have val : (t a).val = u := by
      unfold t
      rw [← ea,inv u hu.1.1,pin_val z ((model _ hu.1.1).mp (ea.symm ▸ a.property))]
    exact ⟨val,inc _ (val.symm ▸ hu.1.2)⟩
  apply midRule_of_chart op nf (wd hw) ey (inter_mem (inter_mem (wo.mem_nhds hw) sn) tn)
  intro u hu v hv a b ea eb
  obtain ⟨ta,ba⟩ := back hu ea
  obtain ⟨tb,bb⟩ := back hv eb
  obtain ⟨ed,em⟩ := formula _ ba _ bb
  rw [ta,tb] at ed em
  refine ⟨ed,?_⟩
  change (pin x (f (m (t a) (t b)).val)).val = _
  have mw : (m (t a) (t b)).val ∈ W := em.symm ▸ avg _ hu.2 _ hv.2
  rw [pin_val x ((model _ mw).mpr (m (t a) (t b)).property),em]

end Teichmuller.Hubbard
