/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.CutKernel
public import Mathlib.Topology.Subpath
@[expose] public section
open Surface Surface.Epstein Set Function Topology Filter
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.Reglue
variable {X : Type} [TopologicalSpace X] {x y z : X}
open Path.Homotopic.Quotient
abbrev Q := @Path.Homotopic.Quotient X _
def InSet (U : Set X) (a : Path x y) := ∀ t, a t ∈ U
lemma cat {U : Set X} {a : Path x y} {b : Path y z} (h : InSet U a) (k : InSet U b) :
    InSet U (a.trans b) := by
  intro t; rw [Path.trans_apply]; split; exact h _; exact k _
def rel (K : Subgroup (FundamentalGroup X x)) (a b : Q x y) :=
  (show FundamentalGroup X x from .of (a.trans b.symm)) ∈ K
variable {K : Subgroup (FundamentalGroup X x)}
lemma same (a : Q x y) : rel K a a := by
  unfold rel
  rw [trans_symm]
  exact K.one_mem
lemma flipRel {a b : Q x y} (h : rel K a b) : rel K b a := by
  obtain ⟨a,rfl⟩ := mk_surjective a
  obtain ⟨b,rfl⟩ := mk_surjective b
  have e : ((mk a).trans (mk b).symm).symm = (mk b).trans (mk a).symm := by
    rw [← mk_symm,← mk_trans,← mk_symm,Path.trans_symm,Path.symm_symm,mk_trans,mk_symm]
  have v := K.inv_mem h
  rw [FundamentalGroup.inv_def] at v
  exact (show (show FundamentalGroup X x from .of (((mk a).trans (mk b).symm).symm)) ∈ K from v) |>
    fun u => by rw [e] at u; exact u
lemma combine {a b c : Q x y} (h : rel K a b) (k : rel K b c) : rel K a c := by
  have m := K.mul_mem k h
  change (show FundamentalGroup X x from .of ((a.trans b.symm).trans (b.trans c.symm))) ∈ K at m
  rw [trans_assoc,← trans_assoc b.symm,symm_trans,refl_trans] at m
  exact m
lemma extend_rel (a b : Q x y) (t : Path y z) :
    rel K (a.trans (mk t)) (b.trans (mk t)) ↔ rel K a b := by
  obtain ⟨b,rfl⟩ := mk_surjective b
  unfold rel
  rw [← mk_trans,← mk_symm,Path.trans_symm,mk_trans,mk_symm,mk_symm,
    trans_assoc,← trans_assoc (mk t),trans_symm,refl_trans]

def Good (K : Subgroup (FundamentalGroup X x)) (U V : Set X) (p : Q x y) :=
  ∃ a : Path x y, (InSet U a ∨ InSet V a) ∧ rel K p (mk a)

/-- For a cover by interiors, it suffices to control loops obtained by switching
from one piece to the other. Propagate membership along subpaths. -/
lemma full {U V : Set X} (cover : ∀ y, U ∈ 𝓝 y ∨ V ∈ 𝓝 y)
    (u : IsPathConnected U) (v : IsPathConnected V) (xu : x ∈ U) (xv : x ∈ V)
    (switch : ∀ {y} (a b : Path x y), InSet U a → InSet V b → rel K (mk a) (mk b))
    (l : Path x x) : (show FundamentalGroup X x from .of (mk l)) ∈ K := by
  have extend {y z} {p : Q x y} (h : Good K U V p) (t : Path y z)
      (small : InSet U t ∨ InSet V t) : Good K U V (p.trans (mk t)) := by
    obtain ⟨a,s,k⟩ := h
    have step (b : Path x y) (r : rel K (mk a) (mk b))
        (e : InSet U (b.trans t) ∨ InSet V (b.trans t)) : Good K U V (p.trans (mk t)) :=
      ⟨b.trans t,e,by rw [mk_trans]; exact (extend_rel _ _ _).mpr (combine k r)⟩
    rcases s with s|s <;> rcases small with d|d
    · exact step a (same _) (.inl (cat s d))
    · obtain ⟨b,hb⟩ := v.joinedIn x xv y (t.source ▸ d 0)
      exact step b (switch a b s hb) (.inr (cat hb d))
    · obtain ⟨b,hb⟩ := u.joinedIn x xu y (t.source ▸ d 0)
      exact step b (flipRel (switch b a hb s)) (.inl (cat hb d))
    exact step a (same _) (.inr (cat s d))
  let j : Q x (l 0) := (Path.Homotopic.Quotient.refl x).cast rfl l.source
  let P (s : I) := Good K U V (j.trans (mk (l.subpath 0 s)))
  have localStep (s : I) : ∀ᶠ t in 𝓝 s, P s ↔ P t := by
    obtain ⟨W,hW,m⟩ : ∃ W, W ∈ 𝓝 (l s) ∧ (W = U ∨ W = V) :=
      (cover _).elim (fun h => ⟨U,h,.inl rfl⟩) (fun h => ⟨V,h,.inr rfl⟩)
    obtain ⟨b,c,hs,n,r⟩ := exists_Icc_mem_subset_of_mem_nhds
      (l.continuous.continuousAt.preimage_mem_nhds hW)
    have step (i k : I) (hi : i ∈ Icc b c) (hk : k ∈ Icc b c) (p : P i) : P k := by
      have sub : range (l.subpath i k) ⊆ W := by
        rw [Path.range_subpath]
        exact image_subset_iff.mpr ((ordConnected_Icc.uIcc_subset hi hk).trans r)
      have q : InSet W (l.subpath i k) := fun t => sub (mem_range_self t)
      have e := extend p (l.subpath i k) (by rcases m with rfl|rfl; exact .inl q; exact .inr q)
      rw [trans_assoc,Path.Homotopic.mk_subpath_trans_mk_subpath] at e
      exact e
    filter_upwards [n] with t ht using ⟨step s t hs ht,step t s ht hs⟩
  have eq := isPreconnected_univ.induction₂ (fun s t => P s ↔ P t)
    (fun s _ => (localStep s).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) (mem_univ 0) (mem_univ 1)
  have start : P 0 := by
    unfold P
    rw [Path.subpath_self,mk_refl,trans_refl]
    exact ⟨(Path.refl x).cast rfl l.source,.inl (fun _ => xu),same j⟩
  obtain ⟨a,sa,ra⟩ := eq.mp start
  let b := (Path.refl x).cast rfl l.target
  have e : rel K (mk a) (mk b) := sa.elim (fun h => switch a b h (fun _ => xv))
    (fun h => flipRel (switch b a (fun _ => xu) h))
  have endp := combine ra e
  rw [Path.subpath_zero_one] at endp
  have iden {i k : X} (hi : i = x) (hk : k = x) :
      (((Path.Homotopic.Quotient.refl x).cast rfl hi).trans (mk (l.cast hi hk))).trans
        (mk ((Path.refl x).cast rfl hk)).symm = mk l := by
    subst i; subst k
    change (Path.Homotopic.Quotient.refl x |>.trans (mk l)).trans
      (Path.Homotopic.Quotient.refl x) = _
    rw [refl_trans,trans_refl]
  unfold rel j b at endp
  rw [iden] at endp
  exact endp

def cl (a : Path x x) : FundamentalGroup X x := .of (mk a)
def idx (d : Cut.H x →ₗ[ℤ] ℤ) (g : FundamentalGroup X x) :=
  d (Additive.ofMul (Group.Abelianization.of g))

lemma idx_pow (d : Cut.H x →ₗ[ℤ] ℤ) (g : FundamentalGroup X x) (n : ℤ) :
    idx d (g^n) = n * idx d g := by
  unfold idx
  rw [map_zpow]
  change d (n • Additive.ofMul (Group.Abelianization.of g)) = _
  rw [map_zsmul,smul_eq_mul]

lemma cyclic_formula {U : Set X} (cy : ∀ t : U, IsCyclic (FundamentalGroup _ t))
    {r a : Path x x} (hr : InSet U r) (ha : InSet U a)
    {d : Cut.H x →ₗ[ℤ] ℤ} (hd : idx d (cl r) = 1) :
    cl a = cl r ^ idx d (cl a) := by
  let t : U := ⟨x,r.source ▸ hr 0⟩
  let f := FundamentalGroup.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X)) t
  let := cy t
  obtain ⟨g,hg⟩ := IsCyclic.exists_zpow_surjective (G := FundamentalGroup _ t)
  have aux (l : Path x x) (hl : InSet U l) : ∃ n : ℤ, cl l = f g ^ n := by
    let b : Path t t := ⟨⟨fun s => ⟨l s,hl s⟩,l.continuous.subtype_mk _⟩,
      Subtype.ext l.source,Subtype.ext l.target⟩
    obtain ⟨n,e⟩ := hg (cl b)
    change g ^ n = cl b at e
    exact ⟨n,by rw [← map_zpow,e]; rfl⟩
  obtain ⟨m,hm⟩ := aux r hr
  obtain ⟨n,hn⟩ := aux a ha
  rw [hm,idx_pow] at hd
  rw [hm,hn,idx_pow,← zpow_mul,mul_left_comm m n,hd,mul_one]

def based (a : Path x y) (r : Path y y) := cl ((a.trans r).trans a.symm)
def bridge (a b : Path x y) := cl (a.trans b.symm)
lemma bridge_eq (a b : Path x y) (r : Path y y) :
    bridge a b * based a r = based b r * bridge a b := by
  ext
  change (((mk ((a.trans r).trans a.symm))).trans (mk (a.trans b.symm))) =
    (mk (a.trans b.symm)).trans (mk ((b.trans r).trans b.symm))
  simp only [mk_trans,mk_symm,trans_assoc]
  rw [← trans_assoc (mk a).symm,symm_trans,refl_trans,← trans_assoc (mk b).symm,
    symm_trans,refl_trans]

/-- The two paths to the second rim transport its primitive loop to the same
power of the first rim. The global integer character determines this power. -/
lemma bridge_comm {U V : Set X}
    (cu : ∀ t : U, IsCyclic (FundamentalGroup _ t))
    (cv : ∀ t : V, IsCyclic (FundamentalGroup _ t))
    {r : Path x x} {l : Path y y} {a b : Path x y}
    (ru : InSet U r) (rv : InSet V r) (lu : InSet U l) (lv : InSet V l)
    (au : InSet U a) (bv : InSet V b)
    {d : Cut.H x →ₗ[ℤ] ℤ} (hd : idx d (cl r) = 1)
    {e : Cut.H y →ₗ[ℤ] ℤ} (he : idx e (cl l) = 1) :
    Commute (cl r) (bridge a b) := by
  have m := cyclic_formula cu ru (cat (cat au lu) (b := a.symm) (fun t => au _)) hd
  have n := cyclic_formula cv rv (cat (cat bv lv) (b := b.symm) (fun t => bv _)) hd
  change based a l = cl r ^ idx d (based a l) at m
  change based b l = cl r ^ idx d (based b l) at n
  have h := bridge_eq a b l
  have eq : idx d (based a l) = idx d (based b l) := by
    have H := congrArg Group.Abelianization.of h
    rw [map_mul,map_mul,mul_comm _ (Group.Abelianization.of (bridge a b))] at H
    exact congrArg (fun z => d (Additive.ofMul z)) (mul_left_cancel H)
  have sameb : based a l = based b l := m.trans (by rw [eq,← n])
  rw [← sameb] at h
  have t := cyclic_formula cu lu (cat (cat (a := a.symm) (fun t => au _) ru)
    (b := a) au) he
  let j := FundamentalGroup.fundamentalGroupMulEquivOfPath a.symm
  have e1 : j (cl l) = based a l := by
    ext
    change ((mk a.symm).symm.trans ((mk l).trans (mk a.symm))) =
      mk ((a.trans l).trans a.symm)
    rw [← mk_symm,Path.symm_symm,mk_trans,mk_trans,trans_assoc]
  have e2 : j (based a.symm r) = cl r := by
    ext
    change ((mk a.symm).symm.trans ((mk ((a.symm.trans r).trans a.symm.symm)).trans
      (mk a.symm))) = mk r
    simp only [mk_trans,mk_symm,Path.symm_symm,trans_assoc]
    rw [← trans_assoc (mk a).symm.symm,symm_trans,refl_trans,trans_symm,trans_refl]
  have t : based a.symm r = cl l ^ idx e (cl ((a.symm.trans r).trans a)) := by simpa only [based,Path.symm_symm] using t
  rw [← e2,t,map_zpow,e1]
  exact (show Commute (based a l) (bridge a b) from h.symm).zpow_left _

/-- The rim and one crossing loop generate a commutative subgroup containing
every loop when each point of the overlap can be joined to one of the two rims. -/
lemma all_comm {U V : Set X}
    (cover : ∀ z, U ∈ 𝓝 z ∨ V ∈ 𝓝 z)
    (u : IsPathConnected U) (v : IsPathConnected V)
    (cu : ∀ t : U, IsCyclic (FundamentalGroup _ t))
    (cv : ∀ t : V, IsCyclic (FundamentalGroup _ t))
    {r : Path x x} {l : Path y y} {a b : Path x y}
    (ru : InSet U r) (rv : InSet V r) (lu : InSet U l) (lv : InSet V l)
    (au : InSet U a) (bv : InSet V b)
    {d : Cut.H x →ₗ[ℤ] ℤ} (hd : idx d (cl r) = 1)
    {e : Cut.H y →ₗ[ℤ] ℤ} (he : idx e (cl l) = 1)
    (overlap : ∀ z ∈ U ∩ V, JoinedIn (U ∩ V) x z ∨ JoinedIn (U ∩ V) y z) :
    ∀ i j : FundamentalGroup X x, i*j = j*i := by
  let K := Subgroup.closure ({cl r,bridge a b} : Set (FundamentalGroup X x))
  have kr : cl r ∈ K := Subgroup.subset_closure (by simp)
  have kb : bridge a b ∈ K := Subgroup.subset_closure (by simp)
  have comm := bridge_comm cu cv ru rv lu lv au bv hd he
  have pair : ({cl r,bridge a b} : Set (FundamentalGroup X x)).Pairwise Commute := by
    rintro i (rfl|hi) j (rfl|hj) _
    · exact Commute.refl _
    · rw [mem_singleton_iff] at hj; rw [hj]; exact comm
    · rw [mem_singleton_iff] at hi; rw [hi]; exact comm.symm
    · rw [mem_singleton_iff] at hi hj; rw [hi,hj]
  let : IsMulCommutative K := Subgroup.isMulCommutative_closure pair
  have xu : x ∈ U := r.source ▸ ru 0
  have xv : x ∈ V := r.source ▸ rv 0
  have withinSide {W : Set X} (c : ∀ t : W, IsCyclic (FundamentalGroup _ t)) (rw' : InSet W r)
      {z} (p q : Path x z) (hp : InSet W p) (hq : InSet W q) : rel K (mk p) (mk q) := by
    have h := cyclic_formula c rw' (cat hp (b := q.symm) (fun i => hq _)) hd
    have k : cl (p.trans q.symm) ∈ K := h.symm ▸ K.zpow_mem kr _
    unfold cl at k
    rw [mk_trans,mk_symm] at k
    exact k
  have sw {z} (p q : Path x z) (hp : InSet U p) (hq : InSet V q) : rel K (mk p) (mk q) := by
    rcases overlap z ⟨p.target ▸ hp 1,q.target ▸ hq 1⟩ with ⟨t,h⟩|⟨t,h⟩
    · exact combine (withinSide cu ru p t hp (fun i => (h i).1))
        (withinSide cv rv t q (fun i => (h i).2) hq)
    have k : rel K (mk a) (mk b) := by
      unfold bridge cl at kb
      rw [mk_trans,mk_symm] at kb
      exact kb
    refine combine (withinSide cu ru p (a.trans t) hp (cat au (fun i => (h i).1)))
      (combine ?_ (withinSide cv rv (b.trans t) q (cat bv (fun i => (h i).2)) hq))
    rw [mk_trans,mk_trans]
    exact (extend_rel _ _ _).mpr k
  have all (i : FundamentalGroup X x) : i ∈ K := by
    obtain ⟨p,hp⟩ := mk_surjective i.asHom
    have k := full cover u v xu xv sw p
    rw [hp] at k
    exact k
  intro i j
  exact congrArg Subtype.val (mul_comm' (⟨i,all i⟩ : K) ⟨j,all j⟩)
end Surface.Epstein.Reglue
