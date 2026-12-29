/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Separation.ReturnArc
public import Foundations.SurfaceTopology.Bigon.ReturnCap
public import Foundations.HyperbolicSurfaces.Collar.ReturnSign
public import Foundations.HyperbolicSurfaces.Collar.AxisLines
public import Foundations.SurfaceTopology.Curves.BaerEpsteinReduction

@[expose] public section
open Surface.Bigon Surface.Separation Surface Surface.Curves
/-! # The returning arc for a transverse geodesic representative -/
open Set Function Surface Thurston Topology Filter
open scoped OnePoint unitInterval Thurston.Sphere Manifold ContDiff
noncomputable section
namespace HyperbolicSurface.Representatives
open Pants Collar Collar.Holonomy Collar.Holonomy.Bands
local notation "Z" => OnePoint ℂ
variable {P : Set Z} {f : ℝ → Z}
attribute [local instance] UniformizedSurface.topology UniformizedSurface.hausdorff
  UniformizedSurface.charted UniformizedSurface.analytic

/-- An unmarked cap cut off by a returning lift of the first curve. -/
theorem geodesic_return_cap (fin : P.Finite) (A : UniformizedSurface P)
    {D : Cover A.X} (g : ClosedGeodesic D) (sg : g.Simple) (hf : Simple f)
    (mv : Move P f (fun t => (A.mark (g.path (g.length*t))).val))
    (B : Set Z) (eB : B = (fun x => (A.mark x).val) '' g.trace)
    (cross : CrossesLocally (range f) B) (meet : (range f ∩ B).Nonempty) :
    ∃ (α : I → Z) (p : Z) (U V : Set Z), Continuous α ∧ Injective α ∧
      range α ⊆ range f ∧ α 0 ∈ B ∧ α 1 ∈ B ∧ p ∈ Bᶜ ∧
      (∀ t : I, t ≠ 0 → t ≠ 1 → α t ∈ side B p) ∧
      SphereCut B p (range α) U V ∧ Disjoint (closure U) P := by
  let j (x : A.X) := (A.mark x).val
  have oj : IsOpenEmbedding j :=
    fin.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp A.mark.isOpenEmbedding
  have ij := oj.injective
  have av (t : ℝ) : f t ∉ P := (free_iff.mpr (Or.inl mv)).avoid hf.period t
  let F (t : ℝ) := A.mark.symm ⟨f t,av t⟩
  have sf : Simple F := ⟨A.mark.symm.continuous.comp (hf.cont.subtype_mk _),
    fun t => congrArg A.mark.symm (Subtype.ext (hf.period t)),
    fun s t h => hf.inj s t (congrArg Subtype.val (A.mark.symm.injective h))⟩
  have m : Move ∅ F (fun t => g.path (g.length*t)) := by
    obtain ⟨H,ha,loop,start,last⟩ := mv
    let h (z : I × I) := A.mark.symm ⟨H z,ha z⟩
    refine ⟨⟨h,A.mark.symm.continuous.comp (H.continuous.subtype_mk _)⟩,
      fun _ => notMem_empty _,fun t => congrArg A.mark.symm (Subtype.ext (loop t)), ?_, ?_⟩
    · intro s
      exact congrArg A.mark.symm (Subtype.ext (start s))
    · intro s
      change A.mark.symm ⟨H (1,s),ha (1,s)⟩ = g.path (g.length*(s:ℝ))
      rw [← A.mark.symm_apply_apply (g.path (g.length*(s:ℝ)))]
      exact congrArg A.mark.symm (Subtype.ext (last s))
  obtain ⟨p,cov,hol,line⟩ := disk_projection g 0
  simp only [zero_add] at line
  have axis : AxisCover g p := ⟨cov,hol,line,sg⟩
  have m' : Move ∅ F (fun t => p (Real.tanh (g.length*t):ℂ)) := by
    rwa [show (fun t => p (Real.tanh (g.length*t):ℂ)) = (fun t => g.path (g.length*t))
      from funext (fun t => line _)]
  obtain ⟨u,pr,step⟩ := lift_with_axis_period cov sf.cont sf.period axis.transl m'
  let π := j ∘ disk.domRestrict p
  have loc : IsLocalHomeomorph π := oj.isLocalHomeomorph.comp cov.isLocalHomeomorph
  have proj (t) : π (u t) = f t := by
    change (A.mark (p (u t))).val = f t
    rw [pr]; simp [F]
  obtain ⟨apart,conn,fib⟩ := axis_lines axis
  let G := {m : Holonomy.U // Deck p m}
  let L (i : G) := axisLine i.val
  let ht (i : G) (z : disk) := (i.val.act z).im
  have ch (i : G) : Continuous (ht i) :=
    Complex.continuous_im.comp ((Deck.hol i.property.1).continuousOn.domRestrict)
  have fiber : π ⁻¹' B = ⋃ i, L i := by
    change B = j '' g.trace at eB
    rw [eB,← fib,preimage_comp,ij.preimage_image]
  have signs (i : G) (t) (hit : u t ∈ L i) :
      (∃ᶠ s in 𝓝 t, ht i (u s) < 0) ∧ (∃ᶠ s in 𝓝 t, 0 < ht i (u s)) := by
    have ax : ∀ z : disk, (i.val.act z).im = 0 → π z ∈ B := by
      intro z h
      exact (show z ∈ π ⁻¹' B by rw [fiber]; exact mem_iUnion.mpr ⟨i,h⟩)
    constructor <;> apply frequently_iff.mpr <;> intro W hw <;>
      obtain ⟨a,ha,b,hb,na,pb⟩ := lift_crossing_sign loc hf cross u.continuous proj i.property.1 ax hit hw
    · exact ⟨a,ha,na⟩
    · exact ⟨b,hb,pb⟩
  have twice : ∃ i a b, a ≠ b ∧ u a ∈ L i ∧ u b ∈ L i := by
    obtain ⟨_,⟨t,rfl⟩,hit⟩ := meet
    have m : u t ∈ π ⁻¹' B := show π (u t) ∈ B by rwa [proj]
    rw [fiber] at m
    obtain ⟨i,hi⟩ := mem_iUnion.mp m
    obtain ⟨x,hx⟩ := (signs i t hi).1.exists
    obtain ⟨y,hy⟩ := (signs i t hi).2.exists
    obtain ⟨s,ne,hs⟩ := repeated_lift_hit cov u.continuous g.pos axis.transl step
      i.property (axis.non_crossing i.property) (t := t) hi ⟨x,y,hx,hy⟩
    exact ⟨i,s,t,ne,hs,hi⟩
  have hd : Nonempty (B ≃ₜ Circle) := by
    obtain ⟨sg',rg⟩ := Cuts.simple_route g sg
    have sj : Simple (j ∘ Cuts.route g) :=
      ⟨oj.continuous.comp sg'.cont,sg'.period.comp j,fun s t h => sg'.inj s t (ij h)⟩
    have eq : range (j ∘ Cuts.route g) = B := by rw [range_comp,rg,eB]
    exact eq ▸ sj.circle
  obtain ⟨α,β,H,x,ca,ia,sub,l,r,ox,inside,cb,proj',co,ha,hb,h⟩ :=
    return_arc hf hd cross u.continuous proj L ht ch (fun _ _ => Iff.rfl)
      apart conn fiber signs twice
  let : ContractibleSpace disk := (convex_ball (0:ℂ) 1).contractibleSpace ⟨0,origin⟩
  let : LocallyPathConnectedSpace disk := Convex.locallyPathConnectedSpace _ (convex_ball (0:ℂ) 1)
  have ab : Disjoint B P := by
    rw [eB]
    exact disjoint_left.mpr (by rintro _ ⟨y,_,rfl⟩; exact (A.mark y).property)
  obtain ⟨U,V,cut,clear⟩ := unmarked_return_cap loc.continuous
    (fun z => (A.mark (p z)).property) hd ab ox ca ia l r inside cb proj' co ha hb h
  exact ⟨α,x,U,V,ca,ia,sub,l,r,ox,inside,cut,clear⟩

end HyperbolicSurface.Representatives
end
