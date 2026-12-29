/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinAssembly
public import Foundations.SurfaceTopology.Orientation
@[expose] public section
/-! Local logarithms remove a pair of opposite indices. Link is transitive by a repair supported away from the remaining two endpoints. -/
open Set Function Filter Topology Surface Thurston Metric
open scoped unitInterval ComplexConjugate
noncomputable section
namespace Surface.Epstein.Transport
open Surface.Curves
open Surface.Orientation
variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
local instance : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace Plane S

def δ (x z : S) : ℂ := toC (chartAt Plane x z) - toC (chartAt Plane x x)

def Good (F : S → ℂ) (z : S) := ContinuousAt F z ∧ F z ≠ 0

def Root (x : S) (F : S → ℂ) : Prop :=
  ∃ L : S → ℂ, ∀ᶠ z in 𝓝[≠] x, ContinuousAt L z ∧ F z = δ x z * Complex.exp (L z)

structure Pair (x y : S) (F : S → ℂ) : Prop where
  good : ∀ z, z ≠ x → z ≠ y → Good F z
  left : Root x F
  right : Root y (fun z => (F z)⁻¹)

def Link (U : Set S) (x y : S) : Prop :=
  x = y ∨ ∃ F, Pair x y F ∧ ∀ z ∉ U, F z = 1

variable {x y z : S} {F G : S → ℂ} {U : Set S}
omit [T2Space S] [ChartedSpace Plane S] in
theorem Good.inv (h : Good F x) : Good (fun z => (F z)⁻¹) x :=
  ⟨h.1.inv₀ h.2,inv_ne_zero h.2⟩
omit [T2Space S] [ChartedSpace Plane S] in
theorem Good.mul (h : Good F x) (k : Good G x) : Good (fun z => F z * G z) x :=
  ⟨h.1.mul k.1,mul_ne_zero h.2 k.2⟩

omit [T2Space S] [ChartedSpace Plane S] in
theorem local_log (h : ∀ᶠ t in 𝓝 x, Good G t) :
    ∃ L : S → ℂ, ∀ᶠ t in 𝓝 x, ContinuousAt L t ∧ Complex.exp (L t) = G t := by
  have n := h.self_of_nhds.2
  have hh : ∀ᶠ t in 𝓝 x, G t / G x ∈ Complex.slitPlane :=
    (h.self_of_nhds.1.div_const (G x)).eventually
      (Complex.isOpen_slitPlane.eventually_mem (by change G x / G x ∈ _; rw [div_self n]; exact Complex.one_mem_slitPlane))
  refine ⟨fun t => Complex.log (G t / G x) + Complex.log (G x),?_⟩
  filter_upwards [h,hh] with t ht hs
  exact ⟨((ht.1.div_const _).clog hs).add continuousAt_const,by
    rw [Complex.exp_add,Complex.exp_log (div_ne_zero ht.2 n),Complex.exp_log n,div_mul_cancel₀ _ n]⟩

omit [T2Space S] in
theorem Root.mul (a : Root x F) (b : ∀ᶠ t in 𝓝 x, Good G t) : Root x (fun t => F t * G t) := by
  obtain ⟨L,l⟩ := a
  obtain ⟨K,k⟩ := local_log b
  refine ⟨fun t => L t + K t,?_⟩
  filter_upwards [l,nhdsWithin_le_nhds k] with t h m
  exact ⟨h.1.add m.1,by rw [h.2,Complex.exp_add,m.2,mul_assoc]⟩

omit [T2Space S] in
theorem Root.congr (a : Root x F) (e : F =ᶠ[𝓝 x] G) : Root x G := by
  obtain ⟨L,l⟩ := a
  refine ⟨L,?_⟩
  filter_upwards [l,e.filter_mono nhdsWithin_le_nhds] with t ht he
  rwa [← he]

omit [T2Space S] in
theorem Pair.flip (p : Pair x y F) : Pair y x (fun t => (F t)⁻¹) :=
  ⟨fun t a b => (p.good t b a).inv,p.right,by simp only [inv_inv]; exact p.left⟩

omit [T2Space S] in
theorem delta_ne (x : S) : ∀ᶠ t in 𝓝[≠] x, δ x t ≠ 0 := by
  have m := mem_chart_source Plane x
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds ((chartAt Plane x).open_source.mem_nhds m)] with t n h
  exact fun e => n ((chartAt Plane x).injOn h m (frame.symm.injective (sub_eq_zero.mp e)))

/-- Remove two opposite local indices in a prescribed neighborhood. -/
theorem cancel (a : Root x (fun t => (F t)⁻¹)) (b : Root x G) (op : IsOpen U) (hx : x ∈ U) :
    ∃ H : S → ℂ, (∀ t ∉ U, H t = F t * G t) ∧
      ∀ t, (t ≠ x → Good F t ∧ Good G t) → Good H t := by
  classical
  obtain ⟨A,ha⟩ := a
  obtain ⟨B,hb⟩ := b
  have l : ∀ᶠ t in 𝓝[≠] x, ContinuousAt (fun w => B w - A w) t ∧
      F t * G t = Complex.exp (B t - A t) := by
    filter_upwards [ha,hb,delta_ne x] with t s r n
    refine ⟨r.1.sub s.1,?_⟩
    rw [← inv_inv (F t),s.2,r.2,Complex.exp_sub]
    have h := Complex.exp_ne_zero (A t)
    field_simp
  obtain ⟨V,sub,o,m⟩ := mem_nhds_iff.mp (inter_mem (op.mem_nhds hx) (eventually_nhdsWithin_iff.mp l))
  obtain ⟨K,k,mk,kv⟩ := exists_compact_subset o m
  obtain ⟨ρ,r,_,rv,_⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen k o kv
  let C (t : S) := Complex.exp (-(ρ t:ℂ) * (B t - A t))
  let H (t : S) := if t = x then (1:ℂ) else F t * G t * C t
  refine ⟨H,?_,?_⟩
  · intro t h
    have n : t ≠ x := fun e => h (e.symm ▸ hx)
    have z : ρ t = 0 := image_eq_zero_of_notMem_tsupport (fun j => h (sub (rv j)).1)
    simp [H,n,C,z]
  intro t g
  by_cases e : t = x
  · subst t
    have eq : H =ᶠ[𝓝 x] fun _ => (1:ℂ) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp mk] with w hw
      by_cases a : w = x
      · simp [H,a]
      have h := ((sub (kv hw)).2 a).2
      have one : ρ w = 1 := r hw
      simp only [H,ite_eq_right a,h,C,one,Complex.ofReal_one,neg_one_mul,← Complex.exp_add,
        add_neg_cancel,Complex.exp_zero]
    exact ⟨continuousAt_const.congr eq.symm,by simp [H]⟩
  have cc : ContinuousAt C t := by
    by_cases n : t ∈ tsupport ρ
    · exact ((ρ.continuous.continuousAt.ofReal.neg).mul ((sub (rv n)).2 e).1).cexp
    · apply (continuousAt_const (y:=(1:ℂ))).congr
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp n] with w hw
      change ρ w = 0 at hw
      simp [C,hw]
  have k := ((g e).1.mul (g e).2).mul (G:=C) ⟨cc,Complex.exp_ne_zero _⟩
  refine ⟨k.1.congr ?_,by simpa only [H,ite_eq_right e] using k.2⟩
  filter_upwards [eventually_ne_nhds e] with w hw
  simp [H,hw]

theorem Link.trans (op : IsOpen U) (hy : y ∈ U) (a : Link U x y) (b : Link U y z) : Link U x z := by
  rcases a with rfl|⟨F,p,f⟩
  · exact b
  rcases b with rfl|⟨G,q,g⟩
  · exact Or.inr ⟨F,p,f⟩
  by_cases xy : x = y
  · subst x; exact Or.inr ⟨G,q,g⟩
  by_cases yz : z = y
  · subst z; exact Or.inr ⟨F,p,f⟩
  by_cases xz : x = z
  · exact Or.inl xz
  obtain ⟨V,v,cl,sub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (op.mem_nhds hy) (inter_mem (eventually_ne_nhds (Ne.symm xy)) (eventually_ne_nhds (Ne.symm yz))))
  obtain ⟨H,off,h⟩ := cancel p.right q.left isOpen_interior (mem_interior_iff_mem_nhds.mpr v)
  have xo : x ∉ V := fun m => (sub m).2.1 rfl
  have zo : z ∉ V := fun m => (sub m).2.2 rfl
  refine Or.inr ⟨H,⟨fun t tx tz => h t (fun n => ⟨p.good t tx n,q.good t n tz⟩),?_,?_⟩,?_⟩
  · apply Root.congr (p.left.mul (G:=G) ?_)
    · filter_upwards [cl.isOpen_compl.mem_nhds xo] with t k
      exact (off t (fun m => k (interior_subset m))).symm
    · filter_upwards [eventually_ne_nhds xy,eventually_ne_nhds xz] with t a b using q.good t a b
  · apply Root.congr (q.right.mul (G:=fun t => (F t)⁻¹) ?_)
    · filter_upwards [cl.isOpen_compl.mem_nhds zo] with t k
      rw [off t (fun m => k (interior_subset m)),mul_inv_rev]
    · filter_upwards [eventually_ne_nhds (Ne.symm xz),eventually_ne_nhds yz] with t a b using (p.good t a b).inv
  · intro t n
    rw [off t (fun m => n (sub (interior_subset m)).1),f t n,g t n,one_mul]

theorem close_pair (p : Pair x y F) (op : IsOpen U) (hx : x ∈ U) (hy : y ∈ U)
    (ne : x ≠ y) (l : Link U y x) :
    ∃ H : S → ℂ, Continuous H ∧ (∀ t, H t ≠ 0) ∧ ∀ t ∉ U, H t = F t := by
  rcases l with eq|⟨G,q,g⟩
  · exact (ne eq.symm).elim
  obtain ⟨V,v,cl,sub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (op.mem_nhds hy) (eventually_ne_nhds ne.symm))
  obtain ⟨H,h,k⟩ := cancel p.right q.left isOpen_interior (mem_interior_iff_mem_nhds.mpr v)
  obtain ⟨B,b,cb,sb⟩ := exists_mem_nhds_isClosed_subset
    ((op.inter cl.isOpen_compl).mem_nhds (show x ∈ U ∩ Vᶜ from ⟨hx,fun m => (sub m).2 rfl⟩))
  obtain ⟨J,j,r⟩ := cancel q.right p.left isOpen_interior (mem_interior_iff_mem_nhds.mpr b)
  classical
  let W (t) := if t ∈ V then H t else J t
  have eq (t) (vt : t ∈ V) : W t = H t := by simp [W,vt]
  have good (t) : Good W t := by
    by_cases a : t ∈ V
    · have b := k t (fun n => ⟨p.good t (sub a).2 n,q.good t n (sub a).2⟩)
      have e : H =ᶠ[𝓝 t] W := by
        filter_upwards [cb.isOpen_compl.mem_nhds (show t ∉ B from fun m => (sb m).2 a)] with w m
        by_cases u : w ∈ V
        · exact (eq w u).symm
        · simp only [W,ite_eq_right u,h w (fun e => u (interior_subset e)),
            j w (fun e => m (interior_subset e)),mul_comm]
      exact ⟨b.1.congr e,(eq t a).symm ▸ b.2⟩
    · have b := r t (fun n => ⟨q.good t (fun m => a (m.symm ▸ mem_of_mem_nhds v)) n,
        p.good t n (fun m => a (m.symm ▸ mem_of_mem_nhds v))⟩)
      refine ⟨b.1.congr ?_,by simpa [W,a] using b.2⟩
      filter_upwards [cl.isOpen_compl.mem_nhds a] with w m using (by simp [W,show w ∉ V from m])
  refine ⟨W,continuous_iff_continuousAt.mpr (fun t => (good t).1),fun t => (good t).2,?_⟩
  intro t n
  have a : t ∉ V := fun m => n (sub m).1
  simp [W,a,j t (fun m => n (sb (interior_subset m)).1),g t n]
end Surface.Epstein.Transport
end
