/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.GlobalMid
@[expose] public section
open Set Filter Topology Function
noncomputable section
namespace Teichmuller.Hubbard
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem diagonal_shrink {x : X} {p : X → X → Prop}
    (h : ∀ᶠ z in 𝓝 (x,x), p z.1 z.2) :
    ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V, p a b := by
  obtain ⟨S,sn,T,tn,sub⟩ := mem_nhds_prod_iff.mp h
  exact ⟨S ∩ T,inter_mem sn tn,fun a ha b hb =>
    sub (show (a,b) ∈ S ×ˢ T from ⟨ha.1,hb.2⟩)⟩

theorem mid_transport (f : X → Y) (g : Y → X) {x : X}
    (fg : ∀ᶠ a in 𝓝 x, ContinuousAt f a ∧ g (f a) = a)
    (gf : ∀ᶠ b in 𝓝 (f x), ContinuousAt g b ∧ f (g b) = b)
    {d : Y → Y → ℝ} {m : Y → Y → Y} {U : Set Y} (un : U ∈ 𝓝 (f x))
    (h : LocalMid d m U) :
    ∃ V ∈ 𝓝 x, LocalMid (fun a b => d (f a) (f b)) (fun a b => g (m (f a) (f b))) V := by
  have hf := fg.self_of_nhds.1
  have hx := mem_of_mem_nhds un
  have tm : Tendsto (fun z : X × X => m (f z.1) (f z.2)) (𝓝 (x,x)) (𝓝 (f x)) := by
    have c : ContinuousAt (fun z : X × X => (f z.1,f z.2)) (x,x) :=
      (hf.comp continuousAt_fst).prodMk_nhds (hf.comp continuousAt_snd)
    have cm : Tendsto (uncurry m) (𝓝 (f x,f x)) (𝓝 (f x)) := by
      simpa only [uncurry_apply_pair,h.same _ hx] using (h.ct_mid _ hx).tendsto
    exact cm.comp c.tendsto
  obtain ⟨W,wn,e⟩ := diagonal_shrink (p := fun a b => ContinuousAt g (m (f a) (f b)) ∧
    f (g (m (f a) (f b))) = m (f a) (f b)) (tm.eventually gf)
  let V := {a | ContinuousAt f a ∧ g (f a) = a} ∩ (f ⁻¹' U ∩ W)
  have inc {a} (ha : a ∈ V) : f a ∈ U := ha.2.1
  have ci {a} (ha : a ∈ V) : ContinuousAt f a := ha.1.1
  have inv {a} (ha : a ∈ V) : g (f a) = a := ha.1.2
  refine ⟨V,inter_mem fg (inter_mem (hf un) wn),⟨fun _ ha _ hb => h.nonneg _ (inc ha) _ (inc hb),
    fun _ ha => h.refl _ (inc ha),fun _ ha _ hb => h.symm _ (inc ha) _ (inc hb),?_,?_,?_,
    fun _ ha _ hb _ hc => h.triangle _ (inc ha) _ (inc hb) _ (inc hc),?_,?_⟩⟩
  · intro a ha b hb ne
    apply h.pos _ (inc ha) _ (inc hb)
    exact fun eq => ne ((inv ha).symm.trans ((congrArg g eq).trans (inv hb)))
  · have c : ContinuousOn f V := fun _ ha => (ci ha).continuousWithinAt
    exact h.ct.comp (c.prodMap c) (fun _ ab => ⟨inc ab.1,inc ab.2⟩)
  · intro a ha
    have c : ContinuousAt (fun z : X × X => (f z.1,f z.2)) (a,a) :=
      ((ci ha).comp continuousAt_fst).prodMk_nhds ((ci ha).comp continuousAt_snd)
    have sub : Tendsto (fun z : X × X => m (f z.1) (f z.2)) (𝓝 (a,a)) (𝓝 (m (f a) (f a))) :=
      (h.ct_mid _ (inc ha)).tendsto.comp c.tendsto
    exact (e a ha.2.2 a ha.2.2).1.tendsto.comp sub
  · intro a ha
    rw [h.same _ (inc ha),inv ha]
  · intro a ha b hb c hc k hk
    rw [(e _ ha.2.2 _ hb.2.2).2,(e _ hc.2.2 _ hk.2.2).2]
    exact h.avg _ (inc ha) _ (inc hb) _ (inc hc) _ (inc hk)

open Classical in
def pin {U : Set X} (x : ↥U) (a : X) : ↥U := if h : a ∈ U then ⟨a,h⟩ else x

omit [TopologicalSpace X] in
theorem pin_val {U : Set X} (x : ↥U) {a : X} (ha : a ∈ U) : (pin x a).val = a := by
  simp [pin,ha]

omit [TopologicalSpace X] in
@[simp] theorem pin_sub {U : Set X} (x a : ↥U) : pin x a.val = a :=
  Subtype.ext (pin_val x a.property)

theorem pin_ct {U : Set Y} (y : ↥U) {f : X → Y} {x : X}
    (ct : ContinuousAt f x) (ev : ∀ᶠ a in 𝓝 x, f a ∈ U) :
    ContinuousAt (fun a => pin y (f a)) x := by
  apply IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
  apply ct.congr
  filter_upwards [ev] with a ha
  exact (pin_val y ha).symm

theorem pin_ct_at {U : Set X} (x : ↥U) {a : X} (ha : U ∈ 𝓝 a) :
    ContinuousAt (pin x) a := pin_ct x continuousAt_id ha

theorem subtype_nhds {U : Set X} {x : ↥U} {V : Set ↥U} (n : V ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x.val, ∀ y : ↥U, y.val ∈ W → y ∈ V := by
  obtain ⟨W,a,b⟩ := Filter.mem_comap.mp (show V ∈ comap Subtype.val (𝓝 x.val) by
    rw [← nhds_subtype_eq_comap]; exact n)
  exact ⟨W,a,fun _ h => b h⟩

end Teichmuller.Hubbard
