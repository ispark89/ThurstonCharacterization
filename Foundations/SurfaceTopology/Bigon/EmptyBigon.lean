/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.DiskNeighborhood
public import Foundations.SurfaceTopology.Bigon.BigonRemoval
public import Foundations.SurfaceTopology.Curves.ArcParameters
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section
open HyperbolicSurface.Representatives Surface.Disk Surface.Curves
/-! # Empty bigons in topological surfaces

The two crossing charts are used only at the corners. The rest of
the disk is enlarged using supported inward moves off the exterior
curve pieces. A boundary detour is pushed to the interior of the
resulting disk, avoiding the fixed curve.
-/
open Set Function Topology Surface Thurston Thurston.Sphere Metric
open scoped unitInterval
noncomputable section
namespace Surface.Bigon

/-- Concatenation of embedded paths meeting only at their joint endpoint. -/
theorem path_chain_injective {S : Type} [TopologicalSpace S] {x y z : S} {a : Path x y} {b : Path y z}
    (ia : Injective a) (ib : Injective b)
    (meet : ∀ w ∈ range a, w ∈ range b → w = y) : Injective (a.trans b) := by
  intro t s eq
  rw [Path.trans_apply,Path.trans_apply] at eq
  split_ifs at eq with h k j
  · have e := congrArg Subtype.val (ia eq)
    dsimp at e
    exact Subtype.ext (by linarith)
  · exfalso
    have m := ib ((meet _ ⟨_,eq⟩ (mem_range_self _)).trans b.source.symm)
    have e := congrArg Subtype.val m
    change 2 * s.val - 1 = 0 at e
    linarith
  · exfalso
    have m := ib ((meet _ ⟨_,eq.symm⟩ (mem_range_self _)).trans b.source.symm)
    have e := congrArg Subtype.val m
    change 2 * t.val - 1 = 0 at e
    linarith
  · have e := congrArg Subtype.val (ib eq)
    dsimp at e
    exact Subtype.ext (by linarith)

/-- Push an embedded boundary arc slightly into the disk while avoiding
a prescribed closed set disjoint from the arc. -/
theorem boundary_arc_detour {x y : UnitDisk} (a : Path x y) (ia : Injective a)
    (edge : ∀ t, ‖(a t).val‖ = 1) {K : Set UnitDisk} (kc : IsClosed K)
    (sep : Disjoint (range a) K) :
    ∃ b : Path x y, Injective b ∧
      (∀ t : I, 0 < t.val → t.val < 1 → ‖(b t).val‖ < 1) ∧ Disjoint (range b) K := by
  obtain ⟨ε,ep,away⟩ := Metric.exists_pos_forall_lt_edist (isCompact_range a.continuous) kc sep
  let d := min (ε : ℝ) (1/2)
  have dp : 0 < d := lt_min (by exact_mod_cast ep) (by norm_num)
  have d1 : d ≤ 1/2 := min_le_right _ _
  have de : d ≤ ε := min_le_left _ _
  let k (t : I) := 1-d*t.val*(1-t.val)
  have kpos (t : I) : 0 < k t := by
    dsimp [k]
    nlinarith [t.property.1,t.property.2,mul_nonneg dp.le (mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)),
      mul_le_mul_of_nonneg_left t.property.2 dp.le,
      mul_le_mul_of_nonneg_left (show 1-t.val ≤ 1 by linarith [t.property.1]) (mul_nonneg dp.le t.property.1)]
  have kle (t : I) : k t ≤ 1 := by dsimp [k]; nlinarith [mul_nonneg (mul_nonneg dp.le t.property.1) (sub_nonneg.mpr t.property.2)]
  let F (t : I) : UnitDisk := ⟨k t • (a t).val,by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (kpos t).le,edge,mul_one]
    exact kle t⟩
  have normF (t : I) : ‖(F t).val‖ = k t := by
    change ‖k t • (a t).val‖ = k t
    rw [norm_smul,Real.norm_of_nonneg (kpos t).le,edge,mul_one]
  let b : Path x y := ⟨⟨F,by
    apply Continuous.subtype_mk
    exact (show Continuous k by unfold k; fun_prop).smul (continuous_subtypeVal.comp a.continuous)⟩,
    Subtype.ext (by change k 0 • (a 0).val = x.val; simp [k,a.source]),
    Subtype.ext (by change k 1 • (a 1).val = y.val; simp [k,a.target])⟩
  refine ⟨b,?_,?_,?_⟩
  · intro s t eq
    have hk : k s = k t := by rw [← normF s,← normF t]; exact congrArg (fun z : UnitDisk => ‖z.val‖) eq
    apply ia
    apply Subtype.ext
    have e := congrArg Subtype.val eq
    change k s • (a s).val = k t • (a t).val at e
    rw [← hk] at e
    exact (smul_right_injective ℂ (kpos s).ne') e
  · intro t ht hu
    change ‖(F t).val‖ < 1
    rw [normF]
    dsimp [k]
    exact sub_lt_self _ (mul_pos (mul_pos dp ht) (sub_pos.mpr hu))
  · apply disjoint_left.mpr
    rintro z ⟨t,rfl⟩ hz
    have far := away (a t) (mem_range_self t) (b t) hz
    have near : dist (a t) (b t) ≤ d := by
      rw [Subtype.dist_eq,dist_eq_norm]
      change ‖(a t).val - k t • (a t).val‖ ≤ d
      rw [show (a t).val - k t • (a t).val = (1-k t) • (a t).val by module,
        norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (kle t)),edge,mul_one]
      dsimp [k]
      nlinarith [mul_le_mul_of_nonneg_left t.property.2 dp.le,
        mul_le_mul_of_nonneg_left (show 1-t.val ≤ 1 by linarith [t.property.1]) (mul_nonneg dp.le t.property.1)]
    have near' : edist (a t) (b t) ≤ (ε : ENNReal) := by
      rw [edist_dist]
      exact (ENNReal.ofReal_le_ofReal (near.trans de)).trans_eq ENNReal.ofReal_coe_nnreal
    exact far.not_ge near'

/-- The ordinary local quadrant model at a transverse corner of an
empty bigon. The coordinate axes are its two curves, and the bigon
occupies the positive quadrant. This is local data at a single point,
not a neighborhood of the whole bigon. -/
structure BigonCorner {S : Type} [TopologicalSpace S] (B C D : Set S) (x : S) where
  chart : OpenPartialHomeomorph S ℂ
  W : Set S
  openW : IsOpen W
  xW : x ∈ W
  source : W ⊆ chart.source
  center : chart x = 0
  region : ∀ y ∈ W, y ∈ B ↔ 0 ≤ (chart y).re ∧ 0 ≤ (chart y).im
  first : ∀ y ∈ W, y ∈ C ↔ (chart y).im = 0
  second : ∀ y ∈ W, y ∈ D ↔ (chart y).re = 0

/-- A diagonal inward move in the local quadrant. Its effect on the
two axes is given by elementary affine formulas. -/
theorem quadrant_bump {r : ℝ} (rp : 0 < r) :
    ∃ h : ℂ ≃ₜ ℂ, ∀ z, h z = z + (Tent.tent r 0 z / 4) • ((1:ℂ) + Complex.I) := by
  let d : Fin 1 → ℂ := fun _ => r • ((1/4:ℝ) • ((1:ℂ)+Complex.I))
  have size : Tent.size d < r := by
    have bd : ‖(1:ℂ)+Complex.I‖ ≤ 2 := by
      exact (norm_add_le _ _).trans_eq (by simp; norm_num)
    simp only [Tent.size,Fin.sum_univ_one,d,norm_smul,Real.norm_of_nonneg rp.le,
      Real.norm_eq_abs]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left bd rp.le]
  obtain ⟨h,he⟩ := Tent.invertible (fun _ : Fin 1 => 0) size
  refine ⟨h,fun z => ?_⟩
  rw [he,Tent.plane,Fin.sum_univ_one]
  dsimp only [d]
  rw [inv_smul_smul₀ rp.ne']
  module

/-- The coordinate shift at a corner. The initially exterior part of
the moving curve admitted by the shift is one closed tail, minus the
old corner. At its new endpoint the image lies on the fixed edge.
The fixed curve enters through the other edge. -/
structure CornerPush {S : Type} [TopologicalSpace S] (B C D O : Set S) (x : S) where
  h : S ≃ₜ S
  l : S
  tail : Path l x
  inj : Injective tail
  tailC : range tail ⊆ C
  tailO : range tail ⊆ O
  tailMeet : range tail ∩ B = {x}
  maps : MapsTo h B B
  off : ∀ y ∉ O, h y = y
  cornerInside : h x ∈ interior B
  inC : ∀ y ∈ C \ B, h y ∈ B ↔ y ∈ range tail
  interiorC : ∀ y ∈ C \ B, h y ∈ interior B ↔ y ∈ range tail ∧ y ≠ l
  endImage : h l ∈ D ∩ frontier B
  fixedEdge : ∀ y ∈ D \ B, h y ∈ frontier B → h y ∉ D

theorem BigonCorner.push {S : Type} [TopologicalSpace S] [T2Space S]
    {B C D O : Set S} {x : S} (c : BigonCorner B C D x)
    (oo : IsOpen O) (xo : x ∈ O) (bc : IsClosed B)
    (bd : D ∩ B ⊆ frontier B) : Nonempty (CornerPush B C D O x) := by
  let φ := c.chart
  let W := c.W ∩ O
  have wo : IsOpen W := c.openW.inter oo
  have xw : x ∈ W := ⟨c.xW,xo⟩
  have xs : x ∈ φ.source := c.source c.xW
  have pt : (0:ℂ) ∈ φ.target := c.center ▸ φ.map_source xs
  have px : φ.symm 0 = x := c.center ▸ φ.left_inv xs
  obtain ⟨ρ,hρ,near⟩ := Metric.mem_nhds_iff.mp
    ((φ.isOpen_inter_preimage_symm wo).mem_nhds ⟨pt,by rw [mem_preimage,px]; exact xw⟩)
  let r := ρ/2
  have rp : 0 < r := by dsimp [r]; positivity
  have rr : r < ρ := by dsimp [r]; linarith
  have sc (z : ℂ) (hz : z ∈ closedBall 0 r) : z ∈ φ.target ∧ φ.symm z ∈ W :=
    near (closedBall_subset_ball rr hz)
  obtain ⟨h,hf⟩ := quadrant_bump rp
  let a (z : ℂ) := Tent.tent r 0 z / 4
  have re (z : ℂ) : (h z).re = z.re + a z := by rw [hf]; simp [a]
  have im (z : ℂ) : (h z).im = z.im + a z := by rw [hf]; simp [a]
  have fix (z : ℂ) (hz : z ∉ ball 0 r) : h z = z := by
    rw [hf,Tent.tent,max_eq_right (sub_nonpos.mpr (not_lt.mp hz))]
    simp
  have ap (z : ℂ) (hz : z ∈ ball 0 r) : 0 < a z := by
    dsimp [a,Tent.tent]
    have m := mem_ball.mp hz
    rw [max_eq_left (sub_nonneg.mpr m.le)]
    linarith
  have pres (z : ℂ) (hz : z ∈ closedBall 0 r) : h z ∈ closedBall 0 r := by
    by_contra n
    have eq : h z = z := h.injective (fix (h z) (fun m => n (ball_subset_closedBall m)))
    exact n (eq.symm ▸ hz)
  obtain ⟨u,on',off'⟩ := lift_ball_homeomorphism φ (fun z hz => (sc z hz).1) h fix
  let V := φ.symm '' ball 0 r
  have vo : V ⊆ O := fun y hy => by
    obtain ⟨z,hz,rfl⟩ := hy
    exact (sc z (ball_subset_closedBall hz)).2.2
  let G := {z : ℂ | 0 < z.re ∧ 0 < z.im}
  have go : IsOpen G := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have inner (z : ℂ) (hz : z ∈ closedBall 0 r) (zg : z ∈ G) : φ.symm z ∈ interior B := by
    let U := φ.symm '' (ball 0 ρ ∩ G)
    have uo : IsOpen U := φ.symm.isOpen_image_of_subset_source (isOpen_ball.inter go)
      (fun w hw => (near hw.1).1)
    have ub : U ⊆ B := by
      rintro _ ⟨w,hw,rfl⟩
      have m := near hw.1
      apply (c.region _ m.2.1).mpr
      rw [φ.right_inv m.1]
      exact ⟨hw.2.1.le,hw.2.2.le⟩
    exact interior_maximal ub uo ⟨z,⟨closedBall_subset_ball rr hz,zg⟩,rfl⟩
  have bm (z : ℂ) (hz : z ∈ closedBall 0 r) : φ.symm z ∈ B ↔ 0 ≤ z.re ∧ 0 ≤ z.im := by
    rw [c.region _ (sc z hz).2.1,φ.right_inv (sc z hz).1]
  have cm (z : ℂ) (hz : z ∈ closedBall 0 r) : φ.symm z ∈ C ↔ z.im = 0 := by
    rw [c.first _ (sc z hz).2.1,φ.right_inv (sc z hz).1]
  have dm (z : ℂ) (hz : z ∈ closedBall 0 r) : φ.symm z ∈ D ↔ z.re = 0 := by
    rw [c.second _ (sc z hz).2.1,φ.right_inv (sc z hz).1]
  have enters (z : ℂ) (hz : z ∈ ball 0 r) (zb : φ.symm z ∈ B) : u (φ.symm z) ∈ interior B := by
    rw [on' z (ball_subset_closedBall hz)]
    apply inner _ (pres z (ball_subset_closedBall hz))
    have t := (bm z (ball_subset_closedBall hz)).mp zb
    change 0 < (h z).re ∧ 0 < (h z).im
    rw [re,im]
    exact ⟨add_pos_of_nonneg_of_pos t.1 (ap z hz),add_pos_of_nonneg_of_pos t.2 (ap z hz)⟩
  let m (t : I) : ℂ := ((-r/5 * (1-t.val) : ℝ) : ℂ)
  have mr (t : I) : m t ∈ ball 0 r := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos]
    · nlinarith [t.property.1,t.property.2,mul_nonneg rp.le t.property.1]
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr t.property.2)
  let l := φ.symm (-r/5 : ℝ)
  let t : Path l x := ⟨⟨fun t => φ.symm (m t),by
    apply continuousOn_univ.mp
    exact φ.continuousOn_symm.comp (show Continuous m by unfold m; fun_prop).continuousOn
      (fun t _ => (sc (m t) (ball_subset_closedBall (mr t))).1)⟩,
    by simp [m,l],by simpa [m] using px⟩
  have ti : Injective t := by
    intro a b eq
    have e := φ.symm.injOn (sc _ (ball_subset_closedBall (mr a))).1
      (sc _ (ball_subset_closedBall (mr b))).1 eq
    have er := congrArg Complex.re e
    change -r/5*(1-a.val) = -r/5*(1-b.val) at er
    exact Subtype.ext (by nlinarith [rp])
  have tc : range t ⊆ C := by
    rintro _ ⟨s,rfl⟩
    exact (cm _ (ball_subset_closedBall (mr s))).mpr (by simp [m])
  have to' : range t ⊆ O := by
    rintro _ ⟨s,rfl⟩
    exact (sc _ (ball_subset_closedBall (mr s))).2.2
  have meet : range t ∩ B = {x} := by
    ext y; constructor
    · rintro ⟨⟨s,rfl⟩,hy⟩
      have e := ((bm _ (ball_subset_closedBall (mr s))).mp hy).1
      change 0 ≤ -r/5*(1-s.val) at e
      have es : s = 1 := Subtype.ext (by
        change s.val = 1
        have q := nonpos_of_mul_nonneg_right e (show -r/5 < 0 by linarith)
        linarith [s.property.2])
      rw [es,t.target]
      exact mem_singleton _
    · rintro rfl
      exact ⟨⟨1,t.target⟩,(c.region _ c.xW).mpr (by rw [c.center]; simp)⟩
  have realneg (z : ℂ) (hz : z ∈ ball 0 r) (hc : φ.symm z ∈ C \ B) :
      z.im = 0 ∧ z.re < 0 := by
    have zi := (cm z (ball_subset_closedBall hz)).mp hc.1
    exact ⟨zi,lt_of_not_ge (fun n => hc.2 ((bm z (ball_subset_closedBall hz)).mpr ⟨n,zi.ge⟩))⟩
  have realformula (z : ℂ) (hz : z ∈ ball 0 r) (zi : z.im = 0) (zr : z.re < 0) :
      (h z).re = (5*z.re+r)/4 := by
    have eq : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [zi])
    have normz : ‖z‖ = -z.re := by
      calc
        ‖z‖ = ‖(z.re : ℂ)‖ := congrArg norm eq
        _ = -z.re := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_neg zr]
    rw [re]
    dsimp [a,Tent.tent]
    rw [dist_zero_right,normz,max_eq_left]
    · ring
    · linarith [show -z.re < r by simpa only [mem_ball,dist_zero_right,normz] using hz]
  have trace (z : ℂ) (hz : z ∈ ball 0 r) (zi : z.im = 0) (zr : z.re < 0) :
      φ.symm z ∈ range t ↔ -(r/5) ≤ z.re := by
    constructor
    · rintro ⟨s,hs⟩
      have eq := φ.symm.injOn (sc _ (ball_subset_closedBall (mr s))).1
        (sc _ (ball_subset_closedBall hz)).1 hs
      have e := congrArg Complex.re eq
      change -r/5*(1-s.val) = z.re at e
      nlinarith [mul_nonneg rp.le s.property.1]
    · intro zr'
      have low : -1 ≤ 5*z.re/r := (le_div_iff₀ rp).mpr (by linarith)
      have high : 5*z.re/r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) rp.le
      let s : I := ⟨1+5*z.re/r,by constructor <;> linarith⟩
      refine ⟨s,congrArg φ.symm ?_⟩
      apply Complex.ext
      · change -r/5*(1-s.val) = z.re
        dsimp [s]; field_simp; ring
      · simp [m,zi]
  have lcoord : φ.symm (-r/5 : ℝ) = l := rfl
  have zL : ((-r/5 : ℝ) : ℂ) ∈ ball 0 r := by simpa [m] using mr 0
  have li : u l ∈ D ∩ frontier B := by
    change u (φ.symm ((-r/5 : ℝ) : ℂ)) ∈ _
    rw [on' _ (ball_subset_closedBall zL)]
    have e := realformula _ zL (by simp) (by simp; linarith)
    have re0 : (h ((-r/5 : ℝ) : ℂ)).re = 0 := by rw [e]; simp; ring
    have im0 : 0 < (h ((-r/5 : ℝ) : ℂ)).im := by rw [im,Complex.ofReal_im,zero_add]; exact ap _ zL
    have dz := (dm _ (pres _ (ball_subset_closedBall zL))).mpr re0
    exact ⟨dz,bd ⟨dz,(bm _ (pres _ (ball_subset_closedBall zL))).mpr ⟨re0.ge,im0.le⟩⟩⟩
  refine ⟨⟨u,l,t,ti,tc,to',meet,?_,?_,?_,?_,?_,li,?_⟩⟩
  · intro y hy
    by_cases m : y ∈ V
    · obtain ⟨z,hz,rfl⟩ := m
      exact interior_subset (enters z hz hy)
    · rwa [off' y m]
  · intro y hy
    exact off' y (fun m => hy (vo m))
  · rw [← px]
    exact enters _ (mem_ball_self rp) ((bm _ (mem_closedBall_self rp.le)).mpr (by simp))
  · intro y hy
    by_cases hV : y ∈ V
    · obtain ⟨z,hz,rfl⟩ := hV
      obtain ⟨zi,zr⟩ := realneg z hz hy
      rw [on' _ (ball_subset_closedBall hz),bm _ (pres _ (ball_subset_closedBall hz)),
        realformula z hz zi zr,im,zi,zero_add,trace z hz zi zr]
      have ha := ap z hz
      constructor
      · intro m; linarith [m.1]
      · intro m; exact ⟨by linarith,ha.le⟩
    · rw [off' y hV]
      exact iff_of_false hy.2 (fun q => hV (by obtain ⟨s,rfl⟩ := q; exact ⟨m s,mr s,rfl⟩))
  · intro y hy
    by_cases hV : y ∈ V
    · obtain ⟨z,hz,rfl⟩ := hV
      obtain ⟨zi,zr⟩ := realneg z hz hy
      constructor
      · intro m
        have b := (bm _ (pres _ (ball_subset_closedBall hz))).mp (by rw [← on' _ (ball_subset_closedBall hz)]; exact interior_subset m)
        rw [realformula z hz zi zr] at b
        refine ⟨(trace z hz zi zr).mpr (by linarith [b.1]),?_⟩
        intro e
        exact li.2.2 (e ▸ m)
      · rintro ⟨m,ne⟩
        have le := (trace z hz zi zr).mp m
        have lt : -(r/5) < z.re := lt_of_le_of_ne le (fun eq => ne (congrArg φ.symm (Complex.ext (by simp; linarith) (by simp [zi]))))
        rw [on' _ (ball_subset_closedBall hz)]
        apply inner _ (pres _ (ball_subset_closedBall hz))
        change 0 < (h z).re ∧ 0 < (h z).im
        rw [realformula z hz zi zr,im,zi,zero_add]
        exact ⟨by linarith,ap z hz⟩
    · rw [off' y hV]
      exact iff_of_false (fun m => hy.2 (interior_subset m))
        (fun hmem => hV (by obtain ⟨s,rfl⟩ := hmem.1; exact ⟨m s,mr s,rfl⟩))
  · intro y hy yf
    have yb : u y ∈ B := by rw [← bc.closure_eq]; exact yf.1
    have m : y ∈ V := by by_contra n; exact hy.2 (off' y n ▸ yb)
    obtain ⟨z,hz,rfl⟩ := m
    have zr := (dm z (ball_subset_closedBall hz)).mp hy.1
    rw [on' _ (ball_subset_closedBall hz),dm _ (pres _ (ball_subset_closedBall hz)),re,zr,zero_add]
    exact (ap z hz).ne'

/-- A disk containing a proper portion of the moving curve admits
a supported bigon move whenever a boundary route joins its endpoints
without meeting the fixed curve. The fixed curve need not be a single
crosscut of the disk. -/
theorem remove_via_boundary_route {S : Type} [TopologicalSpace S] [T2Space S]
    {A P C D : Set S} (R : DiskRegion A) (av : Disjoint A P) (dc : IsClosed D)
    {x y : S} (a b : Path x y) (ia : Injective a) (ib : Injective b)
    (ca : C ∩ A = range a)
    (proper : ∀ z ∈ range a, z ≠ x → z ≠ y → z ∈ interior A)
    (bound : range b ⊆ frontier A) (miss : Disjoint (range b) D) :
    ∃ u : S ≃ₜ S, SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap u.toContinuousMap P ∧
      (∀ z ∉ A, u z = z) ∧ (u '' C) ∩ D = (C ∩ D) \ A := by
  have ac : IsCompact A := isCompact_iff_compactSpace.mpr R.e.compactSpace
  have fA : frontier A ⊆ A := fun z hz => by rw [← ac.isClosed.closure_eq]; exact hz.1
  have aA (t : I) : a t ∈ A := (ca.symm.subset (mem_range_self t)).2
  have bA (t : I) : b t ∈ A := fA (bound (mem_range_self t))
  let X := R.e.symm ⟨x,a.source ▸ aA 0⟩
  let Y := R.e.symm ⟨y,a.target ▸ aA 1⟩
  let aa : Path X Y := ⟨⟨fun t => R.e.symm ⟨a t,aA t⟩,
    R.e.symm.continuous.comp (a.continuous.subtype_mk _)⟩,
    congrArg R.e.symm (Subtype.ext a.source),congrArg R.e.symm (Subtype.ext a.target)⟩
  let bb : Path X Y := ⟨⟨fun t => R.e.symm ⟨b t,bA t⟩,
    R.e.symm.continuous.comp (b.continuous.subtype_mk _)⟩,
    congrArg R.e.symm (Subtype.ext b.source),congrArg R.e.symm (Subtype.ext b.target)⟩
  have eva (t : I) : (R.e (aa t)).val = a t := congrArg Subtype.val (R.e.apply_symm_apply _)
  have evb (t : I) : (R.e (bb t)).val = b t := congrArg Subtype.val (R.e.apply_symm_apply _)
  have ja : Injective aa := fun t s e => ia ((eva t).symm.trans ((congrArg (fun z => (R.e z).val) e).trans (eva s)))
  have jb : Injective bb := fun t s e => ib ((evb t).symm.trans ((congrArg (fun z => (R.e z).val) e).trans (evb s)))
  have edge (z : UnitDisk) (hz : (R.e z).val ∈ frontier A) : ‖z.val‖ = 1 := by
    have le : ‖z.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using z.property
    exact le_antisymm le (le_of_not_gt (fun h => hz.2 ((R.interior_eq z).mpr h)))
  have bEdge (t : I) : ‖(bb t).val‖ = 1 := edge _ ((evb t).symm ▸ bound (mem_range_self t))
  have hx : ‖X.val‖ = 1 := by rw [← bb.source]; exact bEdge 0
  have hy : ‖Y.val‖ = 1 := by rw [← bb.target]; exact bEdge 1
  have ai (t : I) (ht : 0 < t.val) (hu : t.val < 1) : ‖(aa t).val‖ < 1 := by
    apply (R.interior_eq _).mp
    rw [eva]
    exact proper _ (mem_range_self t)
      (fun eq => ht.ne' (congrArg Subtype.val (ia (eq.trans a.source.symm))))
      (fun eq => hu.ne (congrArg Subtype.val (ia (eq.trans a.target.symm))))
  let K := (fun z : UnitDisk => (R.e z).val) ⁻¹' D
  have kc : IsClosed K := dc.preimage (continuous_subtypeVal.comp R.e.continuous)
  have sep : Disjoint (range bb) K := by
    apply disjoint_left.mpr
    rintro _ ⟨t,rfl⟩ m
    exact disjoint_left.mp miss (mem_range_self t) (evb t ▸ m)
  obtain ⟨d,jd,di,away⟩ := boundary_arc_detour bb jb bEdge kc sep
  obtain ⟨u,iso,mov,off,_⟩ := Surface.Bigon.surface_disk_arc_exchange R.e av edge aa d ja jd hx hy ai di
  refine ⟨u,iso,off,?_⟩
  ext z
  constructor
  · rintro ⟨⟨s,sc,rfl⟩,sd⟩
    by_cases sa : s ∈ A
    · obtain ⟨t,ht⟩ := ca.subset ⟨sc,sa⟩
      have eq : u s = (R.e (d t)).val := by rw [← ht,← eva,mov]
      have m : d t ∈ K := by change (R.e (d t)).val ∈ D; rw [← eq]; exact sd
      exact (disjoint_left.mp away (mem_range_self t) m).elim
    · rw [off s sa] at sd ⊢
      exact ⟨⟨sc,sd⟩,sa⟩
  · rintro ⟨⟨zc,zd⟩,za⟩
    exact ⟨⟨z,zc,off z za⟩,zd⟩

/-- Empty bigon data: a closed disk region bounded by subarcs of
two closed curves, with transverse quadrant corners. The exterior
curve pieces may accumulate on the disk only at its two corners.
This last property is automatic for subarcs of embedded circles. -/
structure EmptyBigon {S : Type} [TopologicalSpace S] (P C D B : Set S) (x y : S) where
  region : DiskRegion B
  a : Path x y
  b : Path x y
  ia : Injective a
  ib : Injective b
  first : C ∩ B = range a
  second : D ∩ B = range b
  edge : frontier B = range a ∪ range b
  meet : range a ∩ range b = {x,y}
  clear : Disjoint B P
  left : BigonCorner B C D x
  right : BigonCorner B C D y
  exterior : B ∩ closure ((C ∪ D) \ B) ⊆ {x,y}

/-- Construct the disk neighborhood from the empty bigon, extending
the moving edge to a proper crosscut and supplying a boundary detour
disjoint from the fixed curve. Exactly the two original intersections
lie in the enlarged disk. -/
theorem EmptyBigon.neighborhood {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {P C D B : Set S} {x y : S}
    (E : EmptyBigon P C D B x y) (pc : IsClosed P) :
    ∃ (A : Set S) (_ : DiskRegion A) (l r : S) (a b : Path l r),
      B ⊆ interior A ∧ Disjoint A P ∧ Injective a ∧ Injective b ∧
      C ∩ A = range a ∧ (∀ z ∈ range a, z ≠ l → z ≠ r → z ∈ interior A) ∧
      range b ⊆ frontier A ∧ Disjoint (range b) D ∧ (C ∩ D) ∩ A = {x,y} := by
  have bc : IsCompact B := isCompact_iff_compactSpace.mpr E.region.e.compactSpace
  have xb : x ∈ B := (E.first.symm.subset ⟨0,E.a.source⟩).2
  have yb : y ∈ B := (E.first.symm.subset ⟨1,E.a.target⟩).2
  have ne : x ≠ y := fun e => zero_ne_one (E.ia (E.a.source.trans (e.trans E.a.target.symm)))
  have db : D ∩ B ⊆ frontier B := by rw [E.second,E.edge]; exact subset_union_right
  have old : (C ∩ D) ∩ B = {x,y} := by
    rw [show (C ∩ D) ∩ B = (C ∩ B) ∩ (D ∩ B) by ext z; simp only [mem_inter_iff]; tauto,E.first,E.second,E.meet]
  have nohit (c : S) (co : BigonCorner B C D c) (z : S) (zw : z ∈ co.W)
      (hit : z ∈ C ∩ D) : z = c := by
    apply co.chart.injOn (co.source zw) (co.source co.xW)
    rw [co.center]
    exact Complex.ext ((co.second z zw).mp hit.2) ((co.first z zw).mp hit.1)
  have away : Disjoint B (closure ((C ∩ D) \ B)) := by
    apply disjoint_left.mpr
    intro z zb hz
    have sub : closure ((C ∩ D) \ B) ⊆ closure ((C ∪ D) \ B) :=
      closure_mono (fun _ m => ⟨Or.inl m.1.1,m.2⟩)
    have hit := E.exterior ⟨zb,sub hz⟩
    change z = x ∨ z = y at hit
    rcases hit with hx|hy
    · subst z
      obtain ⟨w,ww,wh⟩ := mem_closure_iff.mp hz _ E.left.openW E.left.xW
      exact wh.2 (nohit x E.left w ww wh.1 ▸ xb)
    · subst z
      obtain ⟨w,ww,wh⟩ := mem_closure_iff.mp hz _ E.right.openW E.right.xW
      exact wh.2 (nohit y E.right w ww wh.1 ▸ yb)
  let O := (P ∪ closure ((C ∩ D) \ B))ᶜ
  have oo : IsOpen O := (pc.union isClosed_closure).isOpen_compl
  have bo : B ⊆ O := fun z hz m => m.elim (disjoint_left.mp E.clear hz) (disjoint_left.mp away hz)
  obtain ⟨U,V,uo,vo,xu,yv,dis⟩ := t2_separation ne
  let L := U ∩ O
  let H := V ∩ O
  have ld : Disjoint L H := dis.mono inter_subset_left inter_subset_left
  obtain ⟨p⟩ := E.left.push (uo.inter oo) (show x ∈ L from ⟨xu,bo xb⟩) bc.isClosed db
  obtain ⟨q⟩ := E.right.push (vo.inter oo) (show y ∈ H from ⟨yv,bo yb⟩) bc.isClosed db
  let h₀ := p.h.trans q.h
  have pL : MapsTo p.h L L := by
    intro z hz
    by_contra n
    have eq : p.h z = z := p.h.injective (p.off _ n)
    exact n (eq.symm ▸ hz)
  have onL (z) (hz : z ∈ L) : h₀ z = p.h z := q.off _ (disjoint_left.mp ld (pL hz))
  have onH (z) (hz : z ∈ H) : h₀ z = q.h z := by
    change q.h (p.h z) = _
    rw [p.off z (disjoint_right.mp ld hz)]
  have off (z) (hz : z ∉ L) (hz' : z ∉ H) : h₀ z = z := by
    change q.h (p.h z) = z
    rw [p.off z hz,q.off z hz']
  have hB : MapsTo h₀ B B := q.maps.comp p.maps
  have hO (z) (hz : z ∉ O) : h₀ z = z := off z (fun m => hz m.2) (fun m => hz m.2)
  have safe (z) (zf : z ∈ frontier B) (m : z ∈ closure ((C ∪ D) \ B)) : h₀ z ∈ interior B := by
    have zB : z ∈ B := by rw [← bc.isClosed.closure_eq]; exact zf.1
    rcases E.exterior ⟨zB,m⟩ with rfl|rfl
    · rw [onL _ ⟨xu,bo xb⟩]; exact p.cornerInside
    · rw [onH _ ⟨yv,bo yb⟩]; exact q.cornerInside
  obtain ⟨h,A,hA,⟨R⟩,BA,AO,trace,traceI,hEq⟩ :=
    disk_neighborhood_protected E.region oo bo h₀ hB hO safe
  have noP : Disjoint A P := disjoint_left.mpr (fun z za zp => AO za (Or.inl zp))
  have oldA : (C ∩ D) ∩ A = {x,y} := by
    refine Subset.antisymm ?_ (fun z hz => ⟨(old.symm.subset hz).1,interior_subset (BA (old.symm.subset hz).2)⟩)
    intro z hz
    by_cases zb : z ∈ B
    · exact old.subset ⟨hz.1,zb⟩
    · exact (AO hz.2 (Or.inr (subset_closure ⟨hz.1,zb⟩))).elim
  have lp : p.l ∉ B := fun m => zero_ne_one (p.inj (p.tail.source.trans
    ((p.tailMeet.subset ⟨⟨0,p.tail.source⟩,m⟩).trans p.tail.target.symm)))
  have lq : q.l ∉ B := fun m => zero_ne_one (q.inj (q.tail.source.trans
    ((q.tailMeet.subset ⟨⟨0,q.tail.source⟩,m⟩).trans q.tail.target.symm)))
  have lpL : p.l ∈ L := p.tailO ⟨0,p.tail.source⟩
  have lqH : q.l ∈ H := q.tailO ⟨0,q.tail.source⟩
  have ln : p.l ≠ q.l := fun e => disjoint_left.mp ld lpL (e.symm ▸ lqH)
  have hleft : h p.l = p.h p.l := (hEq _ ⟨Or.inl (p.tailC ⟨0,p.tail.source⟩),lp⟩).trans (onL _ lpL)
  have hright : h q.l = q.h q.l := (hEq _ ⟨Or.inl (q.tailC ⟨0,q.tail.source⟩),lq⟩).trans (onH _ lqH)
  have clTrace : C ∩ A = (range p.tail ∪ range E.a) ∪ range q.tail := by
    ext z; constructor
    · rintro ⟨zc,za⟩
      by_cases zb : z ∈ B
      · exact Or.inl (Or.inr (E.first.subset ⟨zc,zb⟩))
      have m := (trace z (Or.inl zc)).mp za
      by_cases zl : z ∈ L
      · exact Or.inl (Or.inl ((p.inC z ⟨zc,zb⟩).mp (onL _ zl ▸ m)))
      · by_cases zh : z ∈ H
        · exact Or.inr ((q.inC z ⟨zc,zb⟩).mp (onH _ zh ▸ m))
        · exact (zb (off z zl zh ▸ m)).elim
    · rintro ((zp|za)|zq)
      · refine ⟨p.tailC zp,?_⟩
        by_cases zb : z ∈ B
        · exact interior_subset (BA zb)
        · exact (trace z (Or.inl (p.tailC zp))).mpr ((onL _ (p.tailO zp)).symm ▸ (p.inC z ⟨p.tailC zp,zb⟩).mpr zp)
      · exact ⟨(E.first.symm.subset za).1,interior_subset (BA (E.first.symm.subset za).2)⟩
      · refine ⟨q.tailC zq,?_⟩
        by_cases zb : z ∈ B
        · exact interior_subset (BA zb)
        · exact (trace z (Or.inl (q.tailC zq))).mpr ((onH _ (q.tailO zq)).symm ▸ (q.inC z ⟨q.tailC zq,zb⟩).mpr zq)
  let a := (p.tail.trans E.a).trans q.tail.symm
  have ar : range a = (range p.tail ∪ range E.a) ∪ range q.tail := by
    rw [show a = (p.tail.trans E.a).trans q.tail.symm from rfl,Path.trans_range,Path.trans_range,Path.symm_range]
  have ai : Injective a := by
    apply path_chain_injective
    · apply path_chain_injective p.inj E.ia
      intro z zp za
      exact p.tailMeet.subset ⟨zp,(E.first.symm.subset za).2⟩
    · exact q.inj.comp unitInterval.symm_involutive.injective
    · intro z z1 z2
      rw [Path.trans_range] at z1
      rw [Path.symm_range] at z2
      rcases z1 with zp|za
      · exact (disjoint_left.mp ld (p.tailO zp) (q.tailO z2)).elim
      · exact q.tailMeet.subset ⟨z2,(E.first.symm.subset za).2⟩
  have proper (z) (za : z ∈ range a) (zp : z ≠ p.l) (zq : z ≠ q.l) : z ∈ interior A := by
    by_cases zb : z ∈ B
    · exact BA zb
    rw [ar] at za
    rcases za with (zl|za)|zr
    · apply (traceI z ⟨Or.inl (p.tailC zl),zb⟩).mpr
      exact (onL _ (p.tailO zl)).symm ▸ (p.interiorC z ⟨p.tailC zl,zb⟩).mpr ⟨zl,zp⟩
    · exact (zb (E.first.symm.subset za).2).elim
    · apply (traceI z ⟨Or.inl (q.tailC zr),zb⟩).mpr
      exact (onH _ (q.tailO zr)).symm ▸ (q.interiorC z ⟨q.tailC zr,zb⟩).mpr ⟨zr,zq⟩
  have fbB : frontier B ⊆ B := fun z hz => by rw [← bc.isClosed.closure_eq]; exact hz.1
  have b1 : h p.l ∈ range E.b := E.second.subset ⟨hleft.symm ▸ p.endImage.1,hleft.symm ▸ fbB p.endImage.2⟩
  have b2 : h q.l ∈ range E.b := E.second.subset ⟨hright.symm ▸ q.endImage.1,hright.symm ▸ fbB q.endImage.2⟩
  obtain ⟨s,hs⟩ := b1
  obtain ⟨t,ht⟩ := b2
  have st : s ≠ t := fun e => ln (h.injective (hs.symm.trans (e ▸ ht)))
  let k (u : I) : I := ⟨(1-u.val)*s.val + u.val*t.val,by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr u.property.2) s.property.1) (mul_nonneg u.property.1 t.property.1)
    · nlinarith [mul_le_mul_of_nonneg_left s.property.2 (sub_nonneg.mpr u.property.2),mul_le_mul_of_nonneg_left t.property.2 u.property.1]⟩
  have ki : Injective k := by
    intro a b eq
    have e := congrArg Subtype.val eq
    change (1-a.val)*s.val+a.val*t.val = (1-b.val)*s.val+b.val*t.val at e
    have nz : t.val - s.val ≠ 0 := sub_ne_zero.mpr (fun m => st (Subtype.ext m.symm))
    apply Subtype.ext
    apply mul_right_cancel₀ nz
    linarith
  let b : Path p.l q.l := ⟨⟨fun u => h.symm (E.b (k u)),h.symm.continuous.comp
      (E.b.continuous.comp (by unfold k; fun_prop))⟩,
    by change h.symm (E.b (k 0)) = p.l
       rw [show k 0 = s by apply Subtype.ext; simp [k],hs,h.symm_apply_apply],
    by change h.symm (E.b (k 1)) = q.l
       rw [show k 1 = t by apply Subtype.ext; simp [k],ht,h.symm_apply_apply]⟩
  have bf : range b ⊆ frontier A := by
    rintro _ ⟨u,rfl⟩
    rw [hA,← h.preimage_frontier]
    change h (h.symm (E.b (k u))) ∈ frontier B
    rw [h.apply_symm_apply,E.edge]
    exact Or.inr (mem_range_self _)
  have miss : Disjoint (range b) D := by
    apply disjoint_left.mpr
    intro z hz zd
    have zf := bf hz
    have zb : z ∉ B := fun m => zf.2 (BA m)
    have hf : h z ∈ frontier B := by rwa [hA,← h.preimage_frontier] at zf
    have e := hEq z ⟨Or.inr zd,zb⟩
    rw [e] at hf
    have hd : h z ∈ D := by
      obtain ⟨u,rfl⟩ := hz
      change h (h.symm (E.b (k u))) ∈ D
      rw [h.apply_symm_apply]
      exact (E.second.symm.subset (mem_range_self _)).1
    by_cases zl : z ∈ L
    · rw [e,onL _ zl] at hd
      rw [onL _ zl] at hf
      exact p.fixedEdge z ⟨zd,zb⟩ hf hd
    · by_cases zh : z ∈ H
      · rw [e,onH _ zh] at hd
        rw [onH _ zh] at hf
        exact q.fixedEdge z ⟨zd,zb⟩ hf hd
      · rw [off _ zl zh] at hf
        exact zb (by rw [← bc.isClosed.closure_eq]; exact hf.1)
  refine ⟨A,R,p.l,q.l,a,b,BA,noP,ai,h.symm.injective.comp (E.ib.comp ki),?_,proper,bf,miss,oldA⟩
  rw [ar,clTrace]

/-- A transverse empty bigon on any topological surface can be removed
by a relative ambient isotopy deleting exactly its two intersections. -/
theorem EmptyBigon.remove {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {P C D B : Set S} {x y : S}
    (E : EmptyBigon P C D B x y) (pc : IsClosed P) (dc : IsClosed D) :
    ∃ C', CurveIsotopic P C C' ∧ C' ∩ D = (C ∩ D) \ {x,y} := by
  obtain ⟨A,R,l,r,a,b,BA,av,ia,ib,ca,proper,bound,miss,old⟩ := E.neighborhood pc
  obtain ⟨u,iso,off,eq⟩ := remove_via_boundary_route R av dc a b ia ib ca proper bound miss
  refine ⟨u '' C,⟨u,iso,rfl⟩,?_⟩
  rw [eq,← old]
  ext z; simp only [mem_inter_iff,mem_sdiff]; tauto

/-- The exterior of an embedded arc on a Jordan circle can only
accumulate on that arc at its endpoints. Transport the already
formalized circle statement along a homeomorphism of the circle,
not a homeomorphism of the ambient surface. -/
theorem circle_arc_exterior {S : Type} [TopologicalSpace S] [T2Space S]
    {C : Set S} (hc : Nonempty (C ≃ₜ Circle)) {x y : S}
    (a : Path x y) (ia : Injective a) (sub : range a ⊆ C) :
    closure (C \ range a) ∩ range a ⊆ {x,y} := by
  let : CompactSpace C := hc.some.symm.compactSpace
  let aC (t : I) : C := ⟨a t,sub (mem_range_self t)⟩
  have ca : Continuous aC := a.continuous.subtype_mk _
  let j (z : C) : Y := OnePoint.some (hc.some z).val
  have cj : Continuous j := OnePoint.continuous_coe.comp (continuous_subtypeVal.comp hc.some.continuous)
  have ji : Injective j := OnePoint.coe_injective.comp (Subtype.val_injective.comp hc.some.injective)
  have je := cj.isClosedEmbedding ji
  let A := range aC
  have ae : Subtype.val '' A = range a := by
    ext z; constructor
    · rintro ⟨w,⟨t,rfl⟩,rfl⟩; exact mem_range_self _
    · rintro ⟨t,rfl⟩; exact ⟨aC t,mem_range_self _,rfl⟩
  have e1 : Subtype.val '' Aᶜ = C \ range a := by
    rw [← ae]; ext z
    constructor
    · rintro ⟨w,hw,rfl⟩; exact ⟨w.property,fun ⟨v,hv,eq⟩ => hw (Subtype.ext eq ▸ hv)⟩
    · rintro ⟨zc,za⟩; exact ⟨⟨z,zc⟩,fun m => za (mem_image_of_mem _ m),rfl⟩
  have e2 : j '' Aᶜ = range j \ range (j ∘ aC) := by
    rw [range_comp]
    ext z; constructor
    · rintro ⟨w,hw,rfl⟩; exact ⟨mem_range_self _,fun ⟨v,hv,eq⟩ => hw (ji eq ▸ hv)⟩
    · rintro ⟨⟨w,rfl⟩,wa⟩; exact ⟨w,fun m => wa (mem_image_of_mem _ m),rfl⟩
  have jc : Nonempty (↥(range j) ≃ₜ Circle) := ⟨je.isEmbedding.toHomeomorph.symm.trans hc.some⟩
  obtain ⟨_,cl⟩ := jordan_arc_complement jc (cj.comp ca)
    (ji.comp (fun t s eq => ia (congrArg Subtype.val eq))) (range_comp_subset_range _ _)
  have cv := (continuous_subtypeVal : Continuous (Subtype.val : C → S)).isClosedEmbedding Subtype.val_injective
  rintro z ⟨zc,⟨t,rfl⟩⟩
  have az : aC t ∈ closure Aᶜ := by
    rw [← e1,cv.closure_image_eq] at zc
    obtain ⟨w,hw,eq⟩ := zc
    exact (Subtype.ext eq : w = aC t) ▸ hw
  have m : j (aC t) ∈ closure (range j \ range (j ∘ aC)) := by
    rw [← e2,je.closure_image_eq]
    exact mem_image_of_mem _ az
  rw [cl] at m
  have ends : j (aC t) ∈ ({j (aC 0),j (aC 1)} : Set Y) := by
    by_contra n
    exact m.2 ⟨⟨t,rfl⟩,n⟩
  rcases ends with h|h
  · exact Or.inl ((congrArg Subtype.val (ji h)).trans a.source)
  · exact Or.inr ((congrArg Subtype.val (ji h)).trans a.target)

/-- Exterior accumulation in an empty bigon is automatic for two
embedded circles. -/
theorem empty_bigon_exterior {S : Type} [TopologicalSpace S] [T2Space S]
    {B C D : Set S} (hc : Nonempty (C ≃ₜ Circle)) (hd : Nonempty (D ≃ₜ Circle))
    {x y : S} (a b : Path x y) (ia : Injective a) (ib : Injective b)
    (ca : C ∩ B = range a) (db : D ∩ B = range b) :
    B ∩ closure ((C ∪ D) \ B) ⊆ {x,y} := by
  have cC : IsClosed C := isCompact_iff_compactSpace.mpr hc.some.symm.compactSpace |>.isClosed
  have dC : IsClosed D := isCompact_iff_compactSpace.mpr hd.some.symm.compactSpace |>.isClosed
  have ce : C \ B = C \ range a := by rw [← ca]; ext z; simp only [mem_sdiff,mem_inter_iff]; tauto
  have de : D \ B = D \ range b := by rw [← db]; ext z; simp only [mem_sdiff,mem_inter_iff]; tauto
  have split : (C ∪ D) \ B = (C \ B) ∪ (D \ B) := by ext z; simp only [mem_union,mem_sdiff]; tauto
  rw [split,closure_union,ce,de]
  intro z hz
  rcases hz.2 with h|h
  · have zc := closure_minimal sdiff_subset cC h
    exact circle_arc_exterior hc a ia (ca.symm.subset.trans inter_subset_left) ⟨h,ca.subset ⟨zc,hz.1⟩⟩
  · have zd := closure_minimal sdiff_subset dC h
    exact circle_arc_exterior hd b ib (db.symm.subset.trans inter_subset_left) ⟨h,db.subset ⟨zd,hz.1⟩⟩

/-- A transverse empty bigon between embedded circle curves. No
global position, collar, or rectangular-neighborhood hypothesis
is needed. The corner models express the usual local quadrant
condition in the definition of a transverse bigon. -/
theorem finite_type_empty_bigon_removal {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {P C D B : Set S} {x y : S}
    (R : DiskRegion B) (hc : Nonempty (C ≃ₜ Circle)) (hd : Nonempty (D ≃ₜ Circle))
    (a b : Path x y) (ia : Injective a) (ib : Injective b)
    (ca : C ∩ B = range a) (db : D ∩ B = range b)
    (edge : frontier B = range a ∪ range b) (meet : range a ∩ range b = {x,y})
    (clear : Disjoint B P) (left : BigonCorner B C D x) (right : BigonCorner B C D y)
    (pc : IsClosed P) :
    ∃ C', CurveIsotopic P C C' ∧ C' ∩ D = (C ∩ D) \ {x,y} := by
  let E : EmptyBigon P C D B x y := ⟨R,a,b,ia,ib,ca,db,edge,meet,clear,left,right,
    empty_bigon_exterior hc hd a b ia ib ca db⟩
  exact E.remove pc ((isCompact_iff_compactSpace.mpr hd.some.symm.compactSpace).isClosed)

/-- The supported move preserves topological transversality at every
surviving intersection and removes exactly the two corners. -/
theorem EmptyBigon.remove_crossing {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {P C D B : Set S} {x y : S}
    (E : EmptyBigon P C D B x y) (pc : IsClosed P) (dc : IsClosed D)
    (reg : CrossesLocally C D) :
    ∃ C', CurveIsotopic P C C' ∧ CrossesLocally C' D ∧
      C' ∩ D = (C ∩ D) \ {x,y} := by
  obtain ⟨A,R,l,r,a,b,BA,av,ia,ib,ca,proper,bound,miss,old⟩ := E.neighborhood pc
  obtain ⟨u,iso,off,eq⟩ := remove_via_boundary_route R av dc a b ia ib ca proper bound miss
  refine ⟨u '' C,⟨u,iso,rfl⟩,?_,?_⟩
  · intro z hz
    rw [eq] at hz
    have cl : IsClosed A := (isCompact_iff_compactSpace.mpr R.e.compactSpace).isClosed
    obtain ⟨e,src,center,hc,hd⟩ := reg z hz.1
    refine ⟨e,src,center,?_,hd⟩
    filter_upwards [cl.isOpen_compl.mem_nhds hz.2,hc] with y hy hcy
    exact (show y ∈ u '' C ↔ y ∈ C by
      conv_lhs => rhs; rw [← off y hy]
      exact u.injective.mem_set_image).trans hcy
  · rw [eq,← old]
    ext z; simp only [mem_inter_iff,mem_sdiff]; tauto

/-- Numerical form: exactly two intersections disappear. -/
theorem EmptyBigon.decrease {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {P C D B : Set S} {x y : S}
    (E : EmptyBigon P C D B x y) (pc : IsClosed P) (dc : IsClosed D)
    (reg : CrossesLocally C D) (fin : (C ∩ D).Finite) :
    ∃ C', CurveIsotopic P C C' ∧ CrossesLocally C' D ∧
      (C' ∩ D).Finite ∧ (C' ∩ D).ncard + 2 = (C ∩ D).ncard := by
  obtain ⟨C',iso,cr,eq⟩ := E.remove_crossing pc dc reg
  have ne : x ≠ y := fun e => zero_ne_one (E.ia (E.a.source.trans (e.trans E.a.target.symm)))
  have sub : ({x,y} : Set S) ⊆ C ∩ D := by
    intro z hz
    have m := E.meet.symm.subset hz
    exact ⟨(E.first.symm.subset m.1).1,(E.second.symm.subset m.2).1⟩
  refine ⟨C',iso,cr,eq.symm ▸ fin.sdiff,?_⟩
  rw [eq,← ncard_pair ne]
  exact ncard_sdiff_add_ncard_of_subset sub fin

end Surface.Bigon
end
