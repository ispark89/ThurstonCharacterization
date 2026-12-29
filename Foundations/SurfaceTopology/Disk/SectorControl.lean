/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.FixedControl
@[expose] public section
open Set Function Metric Topology Filter Surface
open scoped unitInterval
noncomputable section
namespace Surface.Disk
variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace Plane S] {P : Set S}

def sector (a : Circle × I → S) (p : Circle × I) (r : ℝ) :=
  a '' closedBall p r

omit [CompactSpace S] [ChartedSpace Plane S] in
theorem sector_tests (a : Circle × I → S) (ca : Continuous a)
    {J : Type} [Finite J] (D U : J → Set S) (dc : ∀ j, IsCompact (D j))
    (uo : ∀ j, IsOpen (U j)) (du : ∀ j, D j ⊆ U j) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ F : Finset (Circle × I),
      (∀ z, ∃ p ∈ F, dist z p < r) ∧
      ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ j x, x ∈ D j → ∀ p ∈ F, g x ∈ sector a p (2*r) → sector a p (2*r) ⊆ U j := by
  classical
  let W (z : Circle × I) := ⋂ j, a ⁻¹' (if a z ∈ D j then U j else (D j)ᶜ)
  have wo (z) : IsOpen (W z) := by
    apply isOpen_iInter_of_finite
    intro j
    apply IsOpen.preimage ca
    split_ifs
    · exact uo j
    · exact (dc j).isClosed.isOpen_compl
  have wc : univ ⊆ ⋃ z, W z := by
    intro z _
    refine mem_iUnion.mpr ⟨z,mem_iInter.mpr fun j => ?_⟩
    simp only [mem_preimage]
    split_ifs with h
    · exact du j h
    · exact h
  obtain ⟨d,dp,dd⟩ := lebesgue_number_lemma_of_metric isCompact_univ wo wc
  let r := min d 1 / 3
  have rp : 0 < r := by unfold r; positivity
  have rd : 2*r < d := by unfold r; linarith [min_le_left d 1]
  obtain ⟨F,cover⟩ := isCompact_univ.elim_finite_subcover
    (fun p : Circle × I => ball p r) (fun _ => isOpen_ball)
    (fun z _ => mem_iUnion.mpr ⟨z,mem_ball_self rp⟩)
  refine ⟨r,rp,by unfold r; linarith [min_le_right d 1],F,
    fun z => by obtain ⟨p,hp,h⟩ := mem_iUnion₂.mp (cover (mem_univ z)); exact ⟨p,hp,h⟩,?_⟩
  have ev : ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ j, ∀ p : F, sector a p.val (2*r) ⊆ U j ∨
        MapsTo g (D j) (sector a p.val (2*r))ᶜ := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro p
    obtain ⟨z,hz⟩ := dd p.val (mem_univ _)
    have sub : sector a p.val (2*r) ⊆ (if a z ∈ D j then U j else (D j)ᶜ) := by
      rintro _ ⟨y,hy,rfl⟩
      exact mem_iInter.mp (hz (closedBall_subset_ball rd hy)) j
    split_ifs at sub with h
    · exact Eventually.of_forall fun _ => Or.inl sub
    have cl : IsClosed (sector a p.val (2*r)) :=
      (isClosed_closedBall.isCompact.image ca).isClosed
    exact (ContinuousMap.eventually_mapsTo (f := (Homeomorph.refl S).toContinuousMap)
      (dc j) cl.isOpen_compl (fun _ hx hy => sub hy hx)).mono fun _ e => Or.inr e
  filter_upwards [ev] with g hg j x hx p hp h
  exact (hg j ⟨p,hp⟩).resolve_right fun m => m hx h

/-- A common collar must include the moving boundary as well as the fixed one. -/
def CollarControl (O B : IsotopyCell S) (a : Circle × I → S) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
    ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ h : S ≃ₜ S, h.toContinuousMap = g →
      ∃ (inc : MapsTo h B.A O.A) (f : UnitDisk ≃ₜ UnitDisk),
        (∀ z : UnitDisk, ‖z.val‖ = 1 → f z = z) ∧
        (∀ x (hx : x ∈ B.A), (O.e (f (O.e.symm ⟨h x,inc hx⟩))).val = x) ∧
        ∀ x, x ∉ B.A → ∀ hx : h x ∈ interior O.A,
          ∃ z w, a z = h x ∧ a w = (O.e (f (O.e.symm ⟨h x,interior_subset hx⟩))).val ∧
            dist z.1 w.1 ≤ r ∧ dist z.2 w.2 ≤ r

omit [CompactSpace S] [ChartedSpace Plane S] in
theorem smallCorrection_of_collar (O B : IsotopyCell S)
    (cin : (O.e diskCenter).val ∈ B.A)
    (marks : ∀ z : O.A, z.val ∈ P → O.e.symm z = diskCenter)
    (a : Circle × I → S) (ca : Continuous a) (ctrl : CollarControl O B a) :
    SmallCorrection P O.A B.A := by
  apply smallCorrection_of_annular_tests O B cin marks
  intro J inst D U dc uo du
  obtain ⟨r,rp,rl,F,cover,ev⟩ := sector_tests a ca D U dc uo du
  filter_upwards [ev,ctrl r rp rl] with g ge gc h he
  subst g
  obtain ⟨inc,f,ff,fc,move⟩ := gc h rfl
  refine ⟨inc,f,ff,fc,?_⟩
  intro j x xd xb xo
  obtain ⟨z,w,ez,ew,ang,rad⟩ := move x xb xo
  obtain ⟨p,hp,near⟩ := cover z
  have d : dist w z ≤ r := by rw [dist_comm,Prod.dist_eq]; exact max_le ang rad
  exact ge j x xd p hp ⟨z,mem_closedBall.mpr (by linarith),ez⟩
    ⟨w,mem_closedBall.mpr (by linarith [dist_triangle w z p]),ew⟩
theorem identity_isotopy_neighborhood_of_collar_control {ι : Type} [Finite ι]
    (D : ι → IsotopyCell S)
    (cover : ∀ x : S, ∃ i, x ∈ (D i).A)
    (overlap : ∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A)
    (cellmark : ∀ i (z : (D i).A), z.val ∈ P →
      z.val ∈ frontier (D i).A ∨ (D i).e.symm z = diskCenter)
    (fin : P.Finite)
    (K : IncidentSkeleton (⋃ i, frontier (D i).A))
    (markV : P ∩ (⋃ i, frontier (D i).A) ⊆ K.V)
    (strip : K.HasEdgeStrips)
    (ctrl : ∀ O B : IsotopyCell S, B.A ⊆ interior O.A →
      (O.e diskCenter).val ∈ interior B.A →
      ∃ a : Circle × I → S, Continuous a ∧ CollarControl O B a) :
    Surface.Isotopy.IdentityIsotopyNeighborhood S P := by
  apply identity_isotopy_neighborhood_of_single_disk_control D cover overlap cellmark fin K markV strip
  intro O B bs cin marks
  obtain ⟨a,ca,c⟩ := ctrl O B bs cin
  exact smallCorrection_of_collar O B (interior_subset cin) marks a ca c

omit [T2Space S] [CompactSpace S] [ChartedSpace Plane S] in
theorem last_radial_contact {A : Set S} (cl : IsClosed A)
    (a : Circle × I → S) (ca : Continuous a)
    (low : ∀ z, a (z,0) ∈ A) (high : ∀ z, a (z,1) ∉ A) :
    ∃ t : Circle → I, ∀ z, t z < 1 ∧ a (z,t z) ∈ frontier A ∧
      ∀ u, t z < u → a (z,u) ∉ A := by
  suffices ∀ z, ∃ t : I, t < 1 ∧ a (z,t) ∈ frontier A ∧
      ∀ u, t < u → a (z,u) ∉ A from Classical.axiomOfChoice this
  intro z
  let b : I → S := fun u => a (z,u)
  have cb : Continuous b := ca.comp (continuous_const.prodMk continuous_id)
  obtain ⟨t,ht,mt⟩ := (cl.preimage cb).isCompact.exists_isGreatest ⟨0,low z⟩
  have lt : t < 1 := lt_of_le_of_ne (unitInterval.le_one t)
    (fun e => high z (show b 1 ∈ A from e ▸ (show b t ∈ A from ht)))
  have out : ∀ u, t < u → b u ∉ A := fun _ l m => l.not_ge (mt m)
  refine ⟨t,lt,cb.frontier_preimage_subset A ?_,out⟩
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure ht,closure_mono (s := Ioi t) (fun u hu => out u hu) ?_⟩
  rw [closure_Ioi' (show (Ioi t).Nonempty from ⟨1,lt⟩)]
  exact le_rfl
end Surface.Disk
end
