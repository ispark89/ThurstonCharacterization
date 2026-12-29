/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinMotion
public import Foundations.SurfaceTopology.Epstein.EpsteinSupport
public import Foundations.SurfaceTopology.Bigon.BigonCells
/-!
# Two test points on opposite sides of a collar

The interpolation from -1 to the angular coordinate and back has two
zeros. A contraction contained in their complement would supply a
logarithm of the identity on the circle.
-/
@[expose] public section
open Surface.Bigon
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.Cut
open Surface.Curves
open Surface.Orientation
variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S] (D : Cut S)

def slope (s : I) : ℝ := 2*(BigonModel.tent s).val-1/2
def test (z : Circle) (s : I) : ℂ := (slope s:ℂ)*(z:ℂ) - (1-(slope s:ℂ))

theorem test_zero {z : Circle} {s : I} (h : test z s = 0) :
    z = 1 ∧ (s = BigonModel.west ∨ s = BigonModel.east) := by
  have k := sub_eq_zero.mp h
  have n := congrArg norm k
  rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at n
  have a : slope s = 1/2 := by
    rcases abs_eq_abs.mp n with e|e <;> linarith
  have m : BigonModel.tent s = BigonModel.mid := Subtype.ext
    (show (BigonModel.tent s).val = 1/2 from by unfold slope at a; linarith)
  refine ⟨?_,(BigonModel.tent_meets s).mp m⟩
  apply Subtype.ext
  change (z:ℂ) = 1
  rw [a] at k
  push_cast at k
  linear_combination 2 * k

theorem two_zeros :
    ∃ F : C(S,ℂ), (∀ z : Circle, F (D.b (z,mid)) = z.val) ∧
      ∀ y, F y = 0 → y = D.b (1,BigonModel.west) ∨ y = D.b (1,BigonModel.east) := by
  let π : C(D.extSet ⊕ (Circle × I),S) :=
    ⟨Sum.elim Subtype.val D.b,continuous_subtypeVal.sumElim D.b.continuous⟩
  have onto : Surjective π := by
    intro x
    by_cases h : x ∈ range D.b
    · obtain ⟨y,rfl⟩ := h; exact ⟨Sum.inr y,rfl⟩
    · exact ⟨Sum.inl ⟨x,Or.inl (Or.inl h)⟩,rfl⟩
  have qm : IsQuotientMap π :=
    (D.closed_ext.isClosedMap_subtypeVal.sumElim D.b.continuous.isClosedMap).isQuotientMap
      π.continuous onto
  have ct : Continuous (fun p : Circle × I => test p.1 p.2) := by
    unfold test slope
    have c := BigonModel.continuous_tent
    fun_prop
  let g : C(D.extSet ⊕ (Circle × I),ℂ) :=
    ⟨Sum.elim (fun _ => -1) (fun p => test p.1 p.2),continuous_const.sumElim ct⟩
  have agree (x : D.extSet) (z : Circle) (t : I) (e : x.val = D.b (z,t)) :
      (-1:ℂ) = test z t := by
    rcases (D.at_end z t).mp (e ▸ x.property) with rfl|rfl <;>
      norm_num [test,slope,BigonModel.tent,min_def]
  have fac : FactorsThrough g π := by
    rintro (x|⟨z,t⟩) (y|⟨a,b⟩) e
    · rfl
    · exact agree _ _ _ e
    · exact (agree _ _ _ e.symm).symm
    · exact congrArg (fun p : Circle × I => test p.1 p.2) (D.inj e)
  let F := qm.lift g fac
  have val (p) : F (π p) = g p := congrArg (fun k => k p) (qm.lift_comp g fac)
  refine ⟨F,fun z => ?_,fun y => ?_⟩
  · change F (π (Sum.inr (z,mid))) = _
    rw [val]
    change test z mid = _
    norm_num [test,slope,BigonModel.tent,mid,min_def]
  · obtain ⟨p,rfl⟩ := onto y
    rw [val]
    rcases p with x|⟨z,t⟩
    · exact fun h => (neg_ne_zero.mpr (one_ne_zero : (1:ℂ) ≠ 0) h).elim
    · intro h
      obtain ⟨rfl,rfl|rfl⟩ := test_zero (z:=z) (s:=t) h
      · exact Or.inl rfl
      · exact Or.inr rfl

theorem no_circle_log (v : Circle → ℂ) (cv : Continuous v)
    (ex : ∀ z, Complex.exp (v z) = z.val) : False := by
  let z := fun t : ℝ => Circle.exp t
  have h (t : ℝ) : Complex.exp (v (z t)) = Complex.exp ((t:ℂ)*Complex.I) :=
    (ex _).trans (Circle.coe_exp t)
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h 0)
  have eq : v ∘ z = fun t : ℝ => (t:ℂ)*Complex.I + n*period := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq (cv.comp Circle.exp.continuous)
      ((Complex.continuous_ofReal.mul continuous_const).add continuous_const) ?_ (0:ℝ) hn
    exact funext fun t => Subtype.ext ((h t).trans (exp_shift _ _).symm)
  have a := congrFun eq (0 + 2*Real.pi)
  have b := congrFun eq 0
  have ez : z (0 + 2*Real.pi) = z 0 := Circle.periodic_exp 0
  simp only [comp_apply] at b
  simp only [comp_apply,ez,b] at a
  have ne : (2:ℂ)*Real.pi*Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero
  exact ne (by simpa using (add_right_cancel a).symm)

omit [ChartedSpace Plane S] in
theorem core_param : Nonempty (Circle ≃ₜ D.level mid) := by
  have c : Continuous (fun z : Circle => D.b (z,mid)) :=
    D.b.continuous.comp (continuous_id.prodMk continuous_const)
  exact ⟨(c.isClosedEmbedding (fun _ _ e => congrArg Prod.fst (D.inj e))).isEmbedding.toHomeomorph⟩

omit [ChartedSpace Plane S] in
/-- Every continuous complex extension of the angular coordinate
vanishes in the compact image of any contraction. -/
theorem zero_on_contraction [SimplyConnectedSpace S] :
    ∃ K : Set S, IsCompact K ∧ D.level mid ⊆ K ∧
      ∀ F : C(S,ℂ), (∀ z : Circle, F (D.b (z,mid)) = z.val) → ∃ x ∈ K, F x = 0 := by
  let e := D.core_param.some
  have hf := walk_simple e
  obtain ⟨K,k,v,hv,proj,x,n⟩ := compact_filling hf (simple_null hf)
  have rg : Subtype.val '' range v = D.level mid := by rw [← range_comp,proj,walk_range]
  have sub : D.level mid ⊆ K := by rw [← rg]; exact image_subset_iff.mpr (fun z _ => z.property)
  refine ⟨K,k,sub,fun F val => ?_⟩
  by_contra! no
  have free : Free ∅ v (fun _ => x) := free_iff.mpr (Or.inl n)
  obtain ⟨L,hL⟩ := free.small_log hv (F ∘ Subtype.val)
    (F.continuous.comp continuous_subtypeVal).continuousOn (fun y _ => no y y.property)
    (F x) (no x x.property) (by simp [no x x.property])
  let a (z : Circle) : K := ⟨D.b (z,mid),sub ⟨z,rfl⟩⟩
  have m (z) : a z ∈ range v := by
    rw [← (Subtype.val_injective.mem_set_image (a:=a z)),rg]
    exact ⟨z,rfl⟩
  let b (z : Circle) : range v := ⟨a z,m z⟩
  have cb : Continuous b :=
    ((D.b.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk
      (fun z => (a z).property)).subtype_mk _
  exact no_circle_log (L ∘ b) (L.continuous.comp cb) (fun z => (hL (b z)).trans (val z))

/-- Move both zeros to arbitrarily specified points on the two sides.
A compact contraction cannot miss a point on each side. -/
theorem compact_alternative [SimplyConnectedSpace S] {A B : Set S}
    (oa : IsOpen A) (ob : IsOpen B) (ca : IsConnected A) (cb : IsConnected B)
    (dis : Disjoint A B) (parts : A ∪ B = (D.level mid)ᶜ)
    (a : D.b (1,BigonModel.west) ∈ A) (b : D.b (1,BigonModel.east) ∈ B) :
    IsCompact (closure A) ∨ IsCompact (closure B) := by
  obtain ⟨K,k,_,zero⟩ := D.zero_on_contraction
  by_cases l : A ⊆ K
  · exact Or.inl (k.of_isClosed_subset isClosed_closure (closure_minimal l k.isClosed))
  by_cases r : B ⊆ K
  · exact Or.inr (k.of_isClosed_subset isClosed_closure (closure_minimal r k.isClosed))
  obtain ⟨x,hx,nx⟩ := not_subset.mp l
  obtain ⟨y,hy,ny⟩ := not_subset.mp r
  obtain ⟨u,ux,uf⟩ := move_on oa ca.isPreconnected Subset.rfl hx a
  obtain ⟨v,vy,vf⟩ := move_on ob cb.isPreconnected Subset.rfl hy b
  obtain ⟨F,val,hz⟩ := D.two_zeros
  let G : C(S,ℂ) := ⟨F ∘ v ∘ u,F.continuous.comp (v.continuous.comp u.continuous)⟩
  have core (z) : G (D.b (z,mid)) = z.val := by
    have m : D.b (z,mid) ∉ A ∪ B := by rw [parts]; exact fun h => h ⟨z,rfl⟩
    change F (v (u (D.b (z,mid)))) = _
    rw [uf _ (fun h => m (Or.inl h)),vf _ (fun h => m (Or.inr h)),val]
  obtain ⟨p,hp,e⟩ := zero G core
  exfalso
  rcases hz _ e with eq|eq
  · have same : v (u x) = D.b (1,BigonModel.west) := by
      rw [ux,vf _ (disjoint_left.mp dis a)]
    exact nx ((u.injective (v.injective (eq.trans same.symm))) ▸ hp)
  · have same : v (u y) = D.b (1,BigonModel.east) := by
      rw [uf _ (disjoint_right.mp dis hy),vy]
    exact ny ((u.injective (v.injective (eq.trans same.symm))) ▸ hp)
end Surface.Epstein.Cut
end
