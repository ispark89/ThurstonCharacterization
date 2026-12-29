/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Disk
@[expose] public section

open Filter Topology Set Metric Complex InnerProductSpace Real
noncomputable section
namespace Uniformization.Perron
variable {c x z : ℂ} {R : ℝ} {f : ℂ → ℝ}
open scoped Classical
set_option maxHeartbeats 280000
open scoped ComplexConjugate
variable {D K : Set ℂ} {u h : ℂ → ℝ}

/-- The local submean test only requires arbitrarily small radii. -/
def LocalMean (u : ℂ → ℝ) (D : Set ℂ) : Prop :=
  ∀ x ∈ D, ∀ V ∈ 𝓝 x, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ V ∧ u x ≤ circleAverage u x r

lemma local_of_harmonic (o : IsOpen D) (d : HarmonicOnNhd u D) : LocalMean u D := by
  intro y hy V hv
  obtain ⟨r,p,s⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hv (o.mem_nhds hy))
  exact ⟨r,p,s.trans inter_subset_left,le_of_eq
    (InnerProductSpace.HarmonicOnNhd.circleAverage_eq
      (by rw [abs_of_pos p]; exact d.mono (s.trans inter_subset_right))
      (R := r) |>.symm)⟩

lemma maximum (k : IsCompact K) (o : IsOpen D) (sub : D ⊆ K)
    (cu : ContinuousOn u K) (su : LocalMean u D) (ch : ContinuousOn h K)
    (dh : HarmonicOnNhd h D) (bd : ∀ w ∈ K \ D, u w ≤ h w) (hz : z ∈ K) : u z ≤ h z := by
  by_contra! bad
  obtain ⟨B,b⟩ := k.exists_bound_of_continuousOn (continuousOn_id : ContinuousOn (fun y => y) K)
  let a := (u z - h z) / (B^2+1)
  have ap : 0 < a := div_pos (sub_pos.mpr bad) (by positivity)
  have az : a * B^2 < u z - h z := by
    have e : a * (B^2+1) = u z - h z := div_mul_cancel₀ _ (by positivity)
    linarith
  let c : ℂ := 0
  let V (w : ℂ) := u w - h w + a * ‖w-c‖^2
  have cv : ContinuousOn V K := (cu.sub ch).add (by fun_prop)
  obtain ⟨x,hx,mx⟩ := k.exists_isMaxOn ⟨z,hz⟩ cv
  have ix : x ∈ D := by
    by_contra n
    have t : V z ≤ V x := mx hz
    simp only [V,c,sub_zero] at t
    linarith [bd x ⟨hx,n⟩, mul_nonneg ap.le (sq_nonneg ‖z‖),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (show ‖x‖ ≤ B from b x hx) 2) ap.le]
  obtain ⟨r,pr,s,avg⟩ := su x ix D (o.mem_nhds ix)
  let L (w : ℂ) := ((2*a : ℝ) : ℂ) * conj (x-c) * (w-x)
  let H := h - (fun w => (L w).re) + (fun _ => u x - h x - a*r^2)
  have dL : HarmonicOnNhd (fun w => (L w).re) (closedBall x r) := by
    intro w _
    exact (show AnalyticAt ℂ L w by unfold L; fun_prop).harmonicAt_re
  have dH : HarmonicOnNhd H (closedBall x r) :=
    ((dh.mono s).sub dL).add (fun _ _ => harmonicAt_const _)
  have I := sphere_subset_closedBall.trans s
  have b : u x ≤ H x := by
    apply avg.trans
    have eq : Real.circleAverage H x r = H x :=
      InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by rwa [abs_of_pos pr])
    rw [← eq]
    apply Real.circleAverage_mono
      ((cu.mono (I.trans sub)).circleIntegrable pr.le)
      ((dH.continuousOn.mono sphere_subset_closedBall).circleIntegrable pr.le)
    rw [abs_of_pos pr]
    intro w hw
    have b : V w ≤ V x := mx (sub (I hw))
    have e : ‖w-x‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp hw
    have iden : a * ‖w-c‖^2 = a * ‖x-c‖^2 + (L w).re + a*r^2 := by
      rw [← e]
      simp only [L, Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im,
        ofReal_re, ofReal_im, conj_re, conj_im]
      ring
    simp only [H, Pi.add_apply, Pi.sub_apply]
    unfold V at b
    linarith
  simp [H,L] at b
  linarith [mul_pos ap (sq_pos_of_pos pr)]

lemma replacement (k : IsCompact K) (o : IsOpen D) (sub : D ⊆ K)
    (cu : ContinuousOn u K) (su : LocalMean u D) (rp : 0 < R) (s : closedBall c R ⊆ D) :
    ContinuousOn (disk c R u) K ∧ LocalMean (disk c R u) D ∧ ∀ y, u y ≤ disk c R u y := by
  have d := disk_solution rp (cu.mono (sphere_subset_closedBall.trans (s.trans sub)))
  have C := d.continuousOn
  rw [closure_ball c rp.ne'] at C
  have co : ContinuousOn (disk c R u) K := by
    have t : ContinuousOn (disk c R u) (K ∩ (ball c R)ᶜ) :=
      (cu.mono inter_subset_left).congr (fun _ h => disk_out h.2)
    apply (C.union_of_isClosed t isClosed_closedBall (k.isClosed.inter isOpen_ball.isClosed_compl)).mono
    intro y hy
    by_cases a : y ∈ ball c R
    · exact Or.inl (ball_subset_closedBall a)
    exact Or.inr ⟨hy,a⟩
  have le (y) : u y ≤ disk c R u y := by
    by_cases h : y ∈ ball c R
    · exact maximum (isCompact_closedBall c R) isOpen_ball ball_subset_closedBall
        (cu.mono (s.trans sub)) (fun x hx => su x (s (ball_subset_closedBall hx)))
        C d.harmonicOnNhd (fun _ h => (disk_out h.2).symm.le) (ball_subset_closedBall h)
    exact (disk_out h).symm.le
  refine ⟨co,?_,le⟩
  intro y hy V hv
  by_cases h : y ∈ ball c R
  · exact local_of_harmonic isOpen_ball d.harmonicOnNhd y h V hv
  obtain ⟨r,p,t,a⟩ := su y hy _ (inter_mem hv (o.mem_nhds hy))
  have b := sphere_subset_closedBall.trans (t.trans (inter_subset_right.trans sub))
  refine ⟨r,p,t.trans inter_subset_left,?_⟩
  rw [disk_out h]
  exact a.trans (circleAverage_mono ((cu.mono b).circleIntegrable p.le)
    ((co.mono b).circleIntegrable p.le) (fun w _ => le w))

def minorants (D K : Set ℂ) (f : ℂ → ℝ) : Set (ℂ → ℝ) :=
  {v | ContinuousOn v K ∧ LocalMean v D ∧ ∀ y ∈ K \ D, v y ≤ f y}

lemma join_mean (o : IsOpen D) (sub : D ⊆ K)
    (cu : ContinuousOn u K) (su : LocalMean u D) (ch : ContinuousOn h K)
    (le : ∀ y, u y ≤ h y) (hx : x ∈ D) (eq : h x = u x) :
    ∀ V ∈ 𝓝 x, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ V ∧ h x ≤ circleAverage h x r := by
  intro V hv
  obtain ⟨r,p,t,a⟩ := su x hx _ (inter_mem hv (o.mem_nhds hx))
  have b := sphere_subset_closedBall.trans (t.trans (inter_subset_right.trans sub))
  rw [eq]
  exact ⟨r,p,t.trans inter_subset_left,a.trans (circleAverage_mono ((cu.mono b).circleIntegrable p.le)
    ((ch.mono b).circleIntegrable p.le) (fun w _ => le w))⟩

lemma join_minorants (o : IsOpen D) (sub : D ⊆ K)
    (a : u ∈ minorants D K f) (b : h ∈ minorants D K f) :
    (fun y => max (u y) (h y)) ∈ minorants D K f := by
  have C : ContinuousOn (fun y => max (u y) (h y)) K := by
    exact ContinuousOn.sup a.1 b.1
  refine ⟨C,?_,fun y hy => max_le (a.2.2 y hy) (b.2.2 y hy)⟩
  intro y hy
  rcases le_total (u y) (h y) with t|t
  · exact join_mean (x := y) (u := h) (h := fun t => max (u t) (h t)) o sub b.1 b.2.1 C (fun _ => le_max_right _ _) hy (show max (u y) (h y) = h y from max_eq_right t)
  exact join_mean (x := y) (u := u) (h := fun t => max (u t) (h t)) o sub a.1 a.2.1 C (fun _ => le_max_left _ _) hy (show max (u y) (h y) = u y from max_eq_left t)

lemma perron_interior (k : IsCompact K) (o : IsOpen D) (sub : D ⊆ K)
    (ne : (minorants D K f).Nonempty)
    (b : ∀ y ∈ K, BddAbove ((fun v => v y) '' minorants D K f)) :
    HarmonicOnNhd (envelope (minorants D K f)) D := by
  let S := minorants D K f
  have near (y) {t : ℝ} (tp : 0 < t) : ∃ v ∈ S, envelope S y - t < v y := by
    obtain ⟨_,⟨v,hv,rfl⟩,q⟩ := exists_lt_of_lt_csSup
      (ne.image (fun g => g y)) (sub_lt_self (envelope S y) tp)
    exact ⟨v,hv,q⟩
  have le (v) (hv : v ∈ S) (y) (hy : y ∈ K) : v y ≤ envelope S y :=
    le_csSup (b y hy) (mem_image_of_mem (fun g => g y) hv)
  intro y hy
  obtain ⟨r,rp,s⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hy)
  have lift (v) (hv : v ∈ S) : ∃ g ∈ S, HarmonicOnNhd g (ball y r) ∧ ∀ w, v w ≤ g w := by
    obtain ⟨C,m,t⟩ := replacement k o sub hv.1 hv.2.1 rp s
    refine ⟨_,⟨C,m,?_⟩,disk_harmonic rp (hv.1.mono (sphere_subset_closedBall.trans (s.trans sub))),t⟩
    intro w hw
    rw [disk_out (fun h => hw.2 (s (ball_subset_closedBall h)))]
    exact hv.2.2 w hw
  apply harmonic_of_approx (R := r/2) (by positivity)
  intro ε ep
  have tp : 0 < ε/4 := by positivity
  obtain ⟨v,hv,bv⟩ := near y tp
  obtain ⟨g,hg,dg,vg⟩ := lift v hv
  refine ⟨g,dg.mono (ball_subset_ball (by linarith)),fun w hw =>
    ⟨le g hg w (sub (s (closedBall_subset_closedBall (by linarith : r/2 ≤ r) (ball_subset_closedBall hw)))),?_⟩⟩
  obtain ⟨l,hl,bl⟩ := near w tp
  obtain ⟨j,hj,dj,bj⟩ := lift _ (join_minorants o sub hg hl)
  have q := harnack dg dj rp tp (fun t _ => (le_max_left _ _).trans (bj t))
    (by linarith [vg y, le j hj y (sub hy)]) hw
  have a : l w ≤ j w := (le_max_right _ _).trans (bj w)
  change envelope S w ≤ g w + ε
  linarith

def Regular (D K : Set ℂ) : Prop :=
  ∀ x ∈ K \ D, ∃ b : ℂ → ℝ, HarmonicOnNhd b K ∧ b x = 0 ∧
    ∀ y ∈ K \ D, dist y x ^ 2 ≤ b y

theorem dirichlet (k : IsCompact K) (o : IsOpen D) (sub : D ⊆ K)
    (reg : Regular D K) (hf : ContinuousOn f (K \ D)) :
    ∃ v, ContinuousOn v K ∧ HarmonicOnNhd v D ∧ EqOn v f (K \ D) := by
  have kb := k.diff o
  obtain ⟨M,b⟩ := kb.exists_bound_of_continuousOn hf
  let S := minorants D K f
  have C (a : ℝ) : HarmonicOnNhd (fun _ => a) K := fun _ _ => harmonicAt_const _
  have ne : S.Nonempty := ⟨fun _ => -M,continuousOn_const,
    local_of_harmonic o ((C _).mono sub),fun y hy => (abs_le.mp (b y hy)).1⟩
  have above (y) (hy : y ∈ K) : BddAbove ((fun v => v y) '' S) := by
    refine ⟨M,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact maximum k o sub hv.1 hv.2.1 continuousOn_const ((C M).mono sub)
      (fun w hw => (hv.2.2 w hw).trans (abs_le.mp (b w hw)).2) hy
  let v (y : ℂ) := if y ∈ D then envelope S y else f y
  have e : EqOn v f (K \ D) := by intro w hw; simp [v,hw.2]
  have d : HarmonicOnNhd v D := by
    intro y hy
    apply (harmonicAt_congr_nhds _).mp (perron_interior k o sub ne above y hy)
    filter_upwards [o.mem_nhds hy] with w hw
    simp [v,hw,S]
  refine ⟨v,?_,d,e⟩
  intro y hy
  by_cases t : y ∈ D
  · exact (d.continuousOn.continuousAt (o.mem_nhds t)).continuousWithinAt
  have p : y ∈ K \ D := ⟨hy,t⟩
  obtain ⟨l,hl,z,q⟩ := reg y p
  apply barrier kb sdiff_subset hf p (e p) hl z q
  · intro g hg a w hw
    by_cases h : w ∈ D
    · have m : g ∈ S := ⟨hg.continuousOn,local_of_harmonic o (hg.mono sub),a⟩
      simp only [v,h,↓reduceIte]
      exact le_csSup (above w hw) (mem_image_of_mem (fun j => j w) m)
    rw [e ⟨hw,h⟩]
    exact a w ⟨hw,h⟩
  · intro g hg a w hw
    by_cases h : w ∈ D
    · simp only [v,h,↓reduceIte]
      apply csSup_le (ne.image (fun j => j w))
      rintro _ ⟨j,hj,rfl⟩
      exact maximum k o sub hj.1 hj.2.1 hg.continuousOn (hg.mono sub)
        (fun t ht => (hj.2.2 t ht).trans (a t ht)) hw
    rw [e ⟨hw,h⟩]
    exact a w ⟨hw,h⟩
