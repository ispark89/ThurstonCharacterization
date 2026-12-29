/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinChord
@[expose] public section
open Surface.Disk
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.ModTwo
open Surface.Curves
theorem linear_line (L : ℂ →L[ℝ] ℝ) (a b : UnitDisk) (t : I) :
    L (line a b t).val = (1-t.val)*L a.val + t.val*L b.val := by
  simp only [line,map_add,map_smul,smul_eq_mul]

/-- The three faces are singular squares. The central face collapses its
upper half to the chord. The outside edge retains the original speed. -/
structure Three {X : Type} [TopologicalSpace X] (γ : I → X) (U V : Set X) where
  A : Tile X
  B : Tile X
  M : Tile X
  a0 : ∀ t, A (0,t) ∈ U
  b0 : ∀ t, B (0,t) ∈ V
  a1 : ∀ t, A (1,t) = M (0,t)
  b1 : ∀ t, B (1,t) = M (1,t)
  al : ∀ t, A (t,0) = A (t,1)
  bl : ∀ t, B (t,0) = B (t,1)
  bottom : ∀ t, M (t,0) = γ t
  top : ∀ t, M (t,1) = M (0,1)

def avoids (H : Tile UnitDisk) (p q : UnitDisk) := ∀ z, H z ≠ p ∧ H z ≠ q

theorem divided (γ : C(I,UnitDisk)) (m : I) (L : ℂ →L[ℝ] ℝ) (d : ℝ)
    (closed : γ 0 = γ 1) (bd : ∀ t, ‖(γ t).val‖ = 1)
    (x : L (γ 0).val = d) (y : L (γ m).val = d)
    (lo : ∀ t, t ≤ m → L (γ t).val ≤ d) (hi : ∀ t, m ≤ t → d ≤ L (γ t).val)
    {p q : UnitDisk} (lp : L p.val < d) (lq : d < L q.val)
    (ip : ‖p.val‖ < 1) (iq : ‖q.val‖ < 1)
    {U V : Set UnitDisk} (op : IsOpen U) (oq : IsOpen V) (hp : p ∈ U) (hq : q ∈ V) :
    ∃ T : Three γ U V, avoids T.A p q ∧ avoids T.B p q ∧ avoids T.M p q := by
  let M := splitTile γ m
  obtain ⟨bottom,top,shape⟩ := split_values γ m
  have eq (r) : L (line (γ m) (γ 0) r).val = d := by rw [linear_line,x,y]; ring
  have away : avoids M p q := by
    intro z
    obtain ⟨s,t⟩ := z
    unfold M
    rcases shape s t with ⟨r,e⟩|⟨r,e⟩
    · rw [e]
      exact ⟨fun h => ip.ne (h ▸ bd _),fun h => iq.ne (h ▸ bd _)⟩
    · rw [e]
      exact ⟨fun h => lp.ne (h ▸ eq r),fun h => lq.ne' (h ▸ eq r)⟩
  let a : C(I,UnitDisk) := ⟨fun t => M (0,t),M.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let b : C(I,UnitDisk) := ⟨fun t => M (1,t),M.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have left (t) : L (a t).val ≤ d := by
    change L (splitTile γ m (0,t)).val ≤ d
    rcases shape 0 t with ⟨r,e⟩|⟨r,e⟩
    · rw [e]; exact lo _ (Icc.convexComb_le (show (0:I) ≤ m from m.property.1) _)
    · rw [e,eq]
  have right (t) : d ≤ L (b t).val := by
    change d ≤ L (splitTile γ m (1,t)).val
    rcases shape 1 t with ⟨r,e⟩|⟨r,e⟩
    · rw [e,← Icc.convexComb_symm]
      exact hi _ (Icc.le_convexComb (show m ≤ (1:I) from m.property.2) _)
    · rw [e,eq]
  obtain ⟨A,aa,au,al,ap,ax⟩ := radial_tile p a ((bottom 0).trans (top 0).symm)
    (fun t => (away (0,t)).1) op hp
  obtain ⟨B,bb,bv,bl,bq,bx⟩ := radial_tile q b ((bottom 1).trans (closed.symm.trans (top 1).symm))
    (fun t => (away (1,t)).2) oq hq
  refine ⟨⟨A,B,M,au,bv,aa,bb,al,bl,bottom,fun t => (top t).trans (top 0).symm⟩,?_,?_,away⟩
  · intro z
    refine ⟨ap z,fun h => ?_⟩
    obtain ⟨s,e⟩ := ax z
    have k := linear_line L p (a z.2) s
    rw [← e, h] at k
    nlinarith [left z.2,s.property.1,s.property.2]
  · intro z
    refine ⟨fun h => ?_,bq z⟩
    obtain ⟨s,e⟩ := bx z
    have k := linear_line L q (b z.2) s
    rw [← e,h] at k
    nlinarith [right z.2,s.property.1,s.property.2]

theorem three_disks (γ : ℝ → UnitDisk) (hg : Simple γ) (onto : range γ = boundarySet)
    (p : Bool → UnitDisk) (ne : p false ≠ p true) (inside : ∀ i, ‖(p i).val‖ < 1)
    (U : Bool → Set UnitDisk) (op : ∀ i, IsOpen (U i)) (hp : ∀ i, p i ∈ U i) :
    ∃ (s : ℝ) (i : Bool) (T : Three (fun t => γ (s+t.val)) (U i) (U (!i))),
      ∀ j, p j ∉ range T.A ∧ p j ∉ range T.B ∧ p j ∉ range T.M := by
  obtain ⟨A,h⟩ := axis_exists ne
  let c := (A.L (p false).val + A.L (p true).val)/2
  have small (i) := abs_lt.mp ((A.small (p i).val).trans_lt (inside i))
  have hc : |c| < 1 := by unfold c; rw [abs_lt]; constructor <;> linarith [small false,small true]
  obtain ⟨s,m,L,d,orient,x,y,lo,hi⟩ := chord γ hg onto A c hc
  have order : ∃ i : Bool, L (p i).val < d ∧ d < L (p (!i)).val := by
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h.lt_or_gt with a|a
    · exact ⟨false,by unfold c; simp; constructor <;> linarith⟩
    · exact ⟨true,by unfold c; simp; constructor <;> linarith⟩
    · exact ⟨true,by unfold c; simp; constructor <;> linarith⟩
    · exact ⟨false,by unfold c; simp; constructor <;> linarith⟩
  obtain ⟨i,l,r⟩ := order
  let w : C(I,UnitDisk) := ⟨fun t => γ (s+t.val),hg.cont.comp (continuous_const.add continuous_subtypeVal)⟩
  have eq : w 0 = γ s := by simp [w]
  have cl : w 0 = w 1 := eq.trans (hg.period s).symm
  have bd (t) : ‖(w t).val‖ = 1 := show w t ∈ boundarySet by rw [← onto]; exact mem_range_self _
  obtain ⟨T,a,b,e⟩ := divided w m L d cl bd (by rw [eq]; exact x) y lo hi l r
    (inside i) (inside (!i)) (op i) (op (!i)) (hp i) (hp (!i))
  have miss (F : Tile UnitDisk) (k : avoids F (p i) (p (!i))) (j : Bool) : p j ∉ range F := by
    rintro ⟨z,hz⟩
    rcases (show j = i ∨ j = !i by cases i <;> cases j <;> decide) with rfl|rfl
    · exact (k z).1 hz
    · exact (k z).2 hz
  exact ⟨s,i,T,fun j => ⟨miss _ a j,miss _ b j,miss _ e j⟩⟩
end Surface.Epstein.ModTwo
end
