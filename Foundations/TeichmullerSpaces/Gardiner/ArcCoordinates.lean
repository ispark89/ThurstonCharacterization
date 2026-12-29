/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.CompactEmbedding
public import Foundations.TeichmullerSpaces.Gardiner.RegularCircle

@[expose] public section
open Set Filter Metric Topology Function Surface Surface.Disk Thurston
open scoped unitInterval Real
noncomputable section
namespace Teichmuller.Gardiner

/-! # Thin coordinates for an open circular edge

Use a short exponential chart and independent positive tangential and
normal scales. The chart includes the full edge, but the closed rectangle
sits inside the prescribed open set around the trimmed edge. -/

namespace ArcCoordinates

def box := {w : ℂ | w.re ∈ Icc (0:ℝ) 1 ∧ |w.im| ≤ 1}
def core := {w : ℂ | w.re ∈ Ioo (0:ℝ) 1 ∧ |w.im| < 1}

theorem core_sub : core ⊆ box := fun _ h => ⟨Ioo_subset_Icc_self h.1,h.2.le⟩

theorem compact_box : IsCompact box := by
  have h : box = Icc (0:ℝ) 1 ×ℂ Icc (-1) 1 := by
    ext w
    simp only [box,mem_ofPred_eq,Complex.mem_reProdIm,abs_le,mem_Icc]
  rw [h]
  exact isCompact_Icc.reProdIm isCompact_Icc

private def stretch (a b : ℝ) : ℂ →L[ℝ] ℂ where
  toFun w := ⟨a * w.re,b * w.im⟩
  map_add' := by intros; apply Complex.ext <;> simp [mul_add]
  map_smul' := by intros; apply Complex.ext <;> simp <;> ring
  cont := Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.mul Complex.continuous_re).prodMk
      (continuous_const.mul Complex.continuous_im))

@[simp] private theorem stretch_re (a b : ℝ) (w : ℂ) : (stretch a b w).re = a*w.re := rfl
@[simp] private theorem stretch_im (a b : ℝ) (w : ℂ) : (stretch a b w).im = b*w.im := rfl

private theorem stretch_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    ChartPositive (stretch a b) w := by
  refine chartPositive_iff.mpr ⟨(stretch a b).contDiff.contDiffAt,?_⟩
  rw [(stretch a b).fderiv,ContinuousLinearMap.det,← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr,stretch,
    mul_pos ha hb]

private def strip := {w : ℂ | w.re ∈ Ioo (-(1/4):ℝ) (5/4)}

private def bend (z : ℂ) (s : ℝ) {n : ℕ} (i : Fin n) (u : ℂ) :=
  z + (s:ℂ) * ((circleGrid n i.val).val * Complex.exp (((2*π/n:ℝ):ℂ) * u * Complex.I))

private theorem bend_arc (z : ℂ) (s : ℝ) {n : ℕ} (i : Fin n) (t : I) :
    bend z s i t.val = rimArc z s i t := by
  change z + _ * ((circleGrid n i.val).val * _) =
    z + _ * (circleGrid n ((i.val:ℝ)+t.val)).val
  rw [circleGrid,circleGrid,Circle.coe_exp,Circle.coe_exp,← Complex.exp_add]
  push_cast
  congr 3
  ring

private theorem bend_inj (z : ℂ) {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 2 < n) (i : Fin n) :
    InjOn (bend z s i) strip := by
  let k : ℝ := 2*π/n
  have np : (3:ℝ) ≤ n := by exact_mod_cast hn
  have kp : 0 < k := div_pos (by positivity) (by linarith)
  have bd (w : ℂ) (hw : w ∈ strip) :
      -π < ((k:ℂ)*w*Complex.I).im ∧ ((k:ℂ)*w*Complex.I).im ≤ π := by
    rw [Complex.mul_I_im,Complex.re_ofReal_mul]
    have ub : k * (5/4) < π := by
      rw [show k = 2*π/n from rfl,div_mul_eq_mul_div,div_lt_iff₀ (by linarith : (0:ℝ) < n)]
      nlinarith [Real.pi_pos]
    exact ⟨by linarith [mul_lt_mul_of_pos_left hw.1 kp],
      (mul_lt_mul_of_pos_left hw.2 kp).le.trans ub.le⟩
  intro x hx y hy eq
  have sn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have kn : (k:ℂ) ≠ 0 := by exact_mod_cast kp.ne'
  have eq' := mul_left_cancel₀ (Circle.coe_ne_zero (circleGrid n i.val))
    (mul_left_cancel₀ sn (add_left_cancel eq))
  have r := Complex.exp_inj_of_neg_pi_lt_of_le_pi (bd x hx).1 (bd x hx).2
    (bd y hy).1 (bd y hy).2 eq'
  exact mul_left_cancel₀ kn (mul_right_cancel₀ Complex.I_ne_zero r)


private theorem trim {e : OpenPartialHomeomorph ℂ ℂ} {f : I → ℂ} (c : Continuous f)
    (h0 : ChartPositive e (f 0)) (h1 : ChartPositive e (f 1)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
      ∀ t : I, t.val ≤ δ ∨ 1-δ ≤ t.val → ChartPositive e (f t) := by
  obtain ⟨u,hu,U⟩ := Metric.eventually_nhds_iff.mp
    ((c.continuousAt (x := 0)).eventually h0.eventually)
  obtain ⟨v,hv,V⟩ := Metric.eventually_nhds_iff.mp
    ((c.continuousAt (x := 1)).eventually h1.eventually)
  obtain ⟨δ,dp,ds⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/2) (lt_min hu hv))
  rw [lt_min_iff,lt_min_iff] at ds
  refine ⟨δ,dp,ds.1,fun t h => ?_⟩
  rcases h with l|r
  · apply U
    change dist t.val (0:ℝ) < u
    rw [Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]
    exact l.trans_lt ds.2.1
  · apply V
    change dist t.val (1:ℝ) < v
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr t.property.2)]
    linarith [ds.2.2]

private def affine (δ b : ℝ) (w : ℂ) := (δ:ℂ) + stretch (1-2*δ) b w

private theorem affine_real (δ b t : ℝ) :
    affine δ b t = ((δ + (1-2*δ)*t : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [affine]

private theorem narrow {z : ℂ} {s : ℝ} {n : ℕ} {i : Fin n} {U : Set ℂ}
    (op : IsOpen U) (inside : ∀ t : I, 0 < t → t < 1 → rimArc z s i t ∈ U)
    {δ : ℝ} (dp : 0 < δ) (ds : δ < 1/2) :
    ∃ b : ℝ, 0 < b ∧ MapsTo (bend z s i ∘ affine δ b) box U := by
  have ev : ∀ᶠ b : ℝ in 𝓝 0, ∀ w ∈ box, bend z s i (affine δ b w) ∈ U := by
    apply compact_box.eventually_forall_of_forall_eventually
    intro w hw
    have c : Continuous (fun p : ℝ × ℂ => affine δ p.1 p.2) := by
      exact continuous_const.add (Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_const.mul (Complex.continuous_re.comp continuous_snd)).prodMk
          (continuous_fst.mul (Complex.continuous_im.comp continuous_snd))))
    have h : Continuous (bend z s i) := by unfold bend; fun_prop
    apply ((h.comp c).continuousAt (x := (0,w))).eventually
    apply op.eventually_mem
    let t := δ + (1-2*δ)*w.re
    have a : 0 < 1-2*δ := by linarith
    have l : 0 < t := add_pos_of_pos_of_nonneg dp (mul_nonneg a.le hw.1.1)
    have r : t < 1 := by
      unfold t
      linarith [mul_le_of_le_one_right a.le hw.1.2]
    let u : I := ⟨t,l.le,r.le⟩
    have eq : affine δ 0 w = (u.val:ℂ) := by
      apply Complex.ext <;> simp [affine,u,t]
    change bend z s i (affine δ 0 w) ∈ U
    rw [eq,bend_arc]
    exact inside u l r
  have right : ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b := self_mem_nhdsWithin
  obtain ⟨b,hb,sub⟩ := (right.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨b,hb,fun _ h => sub _ h⟩


private theorem arc_chart (z : ℂ) {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 2 < n) (i : Fin n)
    {δ b : ℝ} (dp : 0 < δ) (ds : δ < 1/2) (bp : 0 < b) :
    ∃ B : OpenPartialHomeomorph ℂ ℂ, ⇑B = bend z s i ∘ affine δ b ∧
      (∀ x ∈ B.source, ChartPositive B x) ∧ box ⊆ B.source ∧
      ∀ x : ℝ, δ + (1-2*δ)*x ∈ Icc (0:ℝ) 1 → (x:ℂ) ∈ B.source := by
  have a : 0 < 1-2*δ := by linarith
  let V := affine δ b ⁻¹' strip
  have op : IsOpen strip := isOpen_Ioo.preimage Complex.continuous_re
  have vo : IsOpen V := op.preimage (continuous_const.add (stretch (1-2*δ) b).continuous)
  have ai : Injective (affine δ b) := by
    intro x y h
    have j := add_left_cancel h
    apply Complex.ext
    · exact mul_left_cancel₀ a.ne' (congrArg Complex.re j)
    · exact mul_left_cancel₀ bp.ne' (congrArg Complex.im j)
  have pos (w : ℂ) (hw : w ∈ V) : ChartPositive (bend z s i ∘ affine δ b) w := by
    have pb : ChartPositive (bend z s i) (affine δ b w) :=
      ChartPositive.of_analytic (by unfold bend; fun_prop) (op.mem_nhds hw) (bend_inj z hs hn i)
    have p : ChartPositive (fun u : ℂ => (δ:ℂ) + u) (stretch (1-2*δ) b w) :=
      ChartPositive.of_analytic (by fun_prop) univ_mem (fun _ _ _ _ h => add_left_cancel h)
    exact pb.comp (p.comp (stretch_pos a bp w))
  obtain ⟨B,hB,S⟩ := embedding_of_positive _ vo
    ((bend_inj z hs hn i).comp ai.injOn (mapsTo_preimage _ _)) pos
  have mem (w : ℂ) (hw : δ + (1-2*δ)*w.re ∈ Icc (0:ℝ) 1) : w ∈ B.source := by
    rw [S]
    change (affine δ b w).re ∈ Ioo _ _
    rw [affine,Complex.add_re,Complex.ofReal_re,stretch_re]
    exact ⟨by linarith [hw.1],by linarith [hw.2]⟩
  refine ⟨B,hB,fun x hx => by rw [hB]; exact pos x (S ▸ hx),fun w hw => mem w ?_,
    fun x hx => mem _ hx⟩
  exact ⟨add_nonneg dp.le (mul_nonneg a.le hw.1.1),
    by linarith [mul_le_of_le_one_right a.le hw.1.2]⟩


theorem exists_coordinates (e : OpenPartialHomeomorph ℂ ℂ)
    (z : ℂ) {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 2 < n) (i : Fin n)
    (h0 : ChartPositive e (rimArc z s i 0)) (h1 : ChartPositive e (rimArc z s i 1))
    {U : Set ℂ} (op : IsOpen U) (inside : ∀ t : I, 0 < t → t < 1 → rimArc z s i t ∈ U) :
    ∃ B : OpenPartialHomeomorph ℂ ℂ, box ⊆ B.source ∧ MapsTo B box U ∧
      (∀ x ∈ B.source, ChartPositive B x) ∧ ChartPositive e (B 0) ∧ ChartPositive e (B 1) ∧
      ∀ t : I, ∃ x : ℝ, (x:ℂ) ∈ B.source ∧ B x = rimArc z s i t ∧
        (x ∈ Icc (0:ℝ) 1 ∨ ChartPositive e (B x)) := by
  obtain ⟨δ,dp,ds,good⟩ := trim (rimArc_continuous z s i) h0 h1
  obtain ⟨b,bp,sub⟩ := narrow op inside dp ds
  obtain ⟨B,hB,p,src,axis⟩ := arc_chart z hs hn i dp ds bp
  have pt (x : ℝ) (t : I) (eq : δ+(1-2*δ)*x = t.val) : B x = rimArc z s i t := by
    rw [hB,comp_apply,affine_real,eq,bend_arc]
  refine ⟨B,src,by rw [hB]; exact sub,p,?_,?_,?_⟩
  · let t : I := ⟨δ,dp.le,by linarith⟩
    rw [← Complex.ofReal_zero,pt 0 t (by change _ = δ; ring)]
    exact good _ (Or.inl le_rfl)
  · let t : I := ⟨1-δ,by linarith,by linarith⟩
    rw [← Complex.ofReal_one,pt 1 t (by change _ = 1-δ; ring)]
    exact good _ (Or.inr le_rfl)
  · intro t
    let x := (t.val-δ)/(1-2*δ)
    have a : 0 < 1-2*δ := by linarith
    have eq : δ + (1-2*δ)*x = t.val := by
      unfold x
      rw [mul_div_cancel₀ _ a.ne',add_sub_cancel]
    refine ⟨x,axis x (by rw [eq]; exact t.property),pt x t eq,?_⟩
    by_cases h : t.val ≤ δ ∨ 1-δ ≤ t.val
    · exact Or.inr (by rw [pt _ _ eq]; exact good t h)
    · push Not at h
      exact Or.inl ⟨div_nonneg (sub_nonneg.mpr h.1.le) a.le,
        (div_le_iff₀ a).mpr (by linarith [h.2])⟩

end ArcCoordinates
end Teichmuller.Gardiner
end
