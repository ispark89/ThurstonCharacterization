/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.DiskEuler

/-!
# Counting angles in a rectangular dissection

A subdivided point of a rectangle side has angle two in units of a right
angle. The identity for the sum of the angles therefore still holds when
adjacent rectangles have extra vertices on their common sides. Euler's bound
forces at least four units of positive turning along the boundary.
-/

@[expose] public section
open Function Finset
noncomputable section
namespace RiemannSurface.Flat.Mesh.DiskCells

variable {Y V E F : Type} [TopologicalSpace Y] (M : DiskCells Y V E F)

/-- Number of sides after subdividing the boundary of a face. -/
def sideCount (f : F) : ℕ := @Fintype.card (M.corner f) (M.finite f)

variable [Fintype F]

/-- Faces containing a given edge as one of their sides. -/
def incidentFaces (e : E) : Finset F := by
  classical
  exact univ.filter (fun f => e ∈ Set.range (M.side f))

@[simp] theorem mem_incidentFaces {e : E} {f : F} :
    f ∈ M.incidentFaces e ↔ ∃ i, M.side f i = e := by
  classical
  simp [incidentFaces,Set.mem_range]

variable [Fintype E]

/-- Edges occurring on at most one face. By `allEdges`, each occurs on
exactly one face. -/
def exposedEdges : Finset E :=
  univ.filter (fun e => (M.incidentFaces e).card ≤ 1)

@[simp] theorem mem_exposedEdges {e : E} :
    e ∈ M.exposedEdges ↔ (M.incidentFaces e).card ≤ 1 := by
  simp [exposedEdges]

/-- Counting the finite set of all face-side incidences in both orders. -/
theorem sum_incidentFaces :
    ∑ e, (M.incidentFaces e).card = ∑ f, M.sideCount f := by
  classical
  simp only [incidentFaces,Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  let _ := M.finite f
  let _ : DecidablePred (fun e => e ∈ Set.range (M.side f)) := fun _ => Classical.propDecidable _
  have edges : univ.filter (fun e => e ∈ Set.range (M.side f)) = univ.image (M.side f) := by
    ext e
    simp [Set.mem_range]
  refine Eq.trans (Finset.card_filter (fun e => e ∈ Set.range (M.side f)) univ).symm ?_
  rw [edges,Finset.card_image_of_injective _ (M.side_inj f)]
  exact Finset.card_univ

variable [Fintype V]

/-- The boundary contribution to the edge count. This only uses an upper
bound on the valence of each edge and enough one-sided edges. -/
theorem edge_count (bd : V → Bool)
    (valence : ∀ e, (M.incidentFaces e).card ≤ 2)
    (enough : (univ.filter fun v => bd v).card ≤ M.exposedEdges.card) :
    (∑ f, M.sideCount f) + (univ.filter fun v => bd v).card ≤ 2 * Fintype.card E := by
  rw [← M.sum_incidentFaces]
  refine le_trans (Nat.add_le_add_left enough _) ?_
  rw [exposedEdges,Finset.card_filter,← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _ : E, 2 := by
      refine Finset.sum_le_sum fun e _ => ?_
      have := valence e
      split <;> omega
    _ = _ := by simp [Nat.mul_comm]

/-- In applications a boundary edge can be chosen for each boundary vertex,
for instance by taking the next edge in cyclic order. -/
theorem enough_exposed_of_injection (bd : V → Bool) (next : V → E)
    (inj : Set.InjOn next {v | bd v = true})
    (one : ∀ v, bd v = true → (M.incidentFaces (next v)).card ≤ 1) :
    (univ.filter fun v => bd v).card ≤ M.exposedEdges.card := by
  classical
  let B := univ.filter fun v => bd v
  have sub : B.image next ⊆ M.exposedEdges := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    exact M.mem_exposedEdges.mpr (one v (Finset.mem_filter.mp hv).2)
  have eq : (B.image next).card = B.card :=
    Finset.card_image_iff.mpr (inj.mono (fun _ h => (Finset.mem_filter.mp h).2))
  exact eq.symm.le.trans (Finset.card_le_card sub)

/-- Local alternative to choosing an orientation of the boundary. Two distinct
one-sided edges at every boundary vertex suffice by double counting endpoints. -/
theorem enough_exposed_of_two (bd : V → Bool)
    (two : ∀ v, bd v = true → ∃ e e', e ≠ e' ∧
      e ∈ M.exposedEdges ∧ e' ∈ M.exposedEdges ∧
      (M.src e = v ∨ M.dst e = v) ∧ (M.src e' = v ∨ M.dst e' = v)) :
    (univ.filter fun v => bd v).card ≤ M.exposedEdges.card := by
  classical
  let B := univ.filter fun v => bd v
  let adj (v : V) (e : E) := M.src e = v ∨ M.dst e = v
  have lo (v : V) (hv : v ∈ B) : 2 ≤ (M.exposedEdges.filter (adj v)).card := by
    obtain ⟨e,e',ne,he,he',ev,ev'⟩ := two v (mem_filter.mp hv).2
    rw [← Finset.card_pair ne]
    refine card_le_card (fun d hd => ?_)
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact mem_filter.mpr ⟨he,ev⟩
    · exact mem_filter.mpr ⟨he',ev'⟩
  have hi (e : E) : (B.filter fun v => adj v e).card ≤ 2 := by
    have ne : M.src e ≠ M.dst e := by
      intro h
      exact zero_ne_one (M.edge_inj e ((M.left e).trans
        ((congrArg M.vertex h).trans (M.right e).symm)))
    rw [← Finset.card_pair ne]
    refine card_le_card (fun v hv => ?_)
    have a := (mem_filter.mp hv).2
    simpa only [mem_insert,mem_singleton,eq_comm (a := v)] using a
  have h : (∑ _v ∈ B, 2) ≤ ∑ _e ∈ M.exposedEdges, 2 := by
    refine (Finset.sum_le_sum lo).trans (le_trans ?_
      (Finset.sum_le_sum (fun e (_ : e ∈ M.exposedEdges) => hi e)))
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  simp only [Finset.sum_const,smul_eq_mul] at h
  change B.card ≤ _
  omega

omit [Fintype E] [Fintype F] in
/-- At a face the nonzero angles are counted by its sides, provided their
support agrees with the marked points on its boundary. -/
theorem incidence_of_support (C : V → F → ℕ) (inj : Injective M.vertex)
    (support : ∀ v f, C v f ≠ 0 ↔ M.vertex v ∈ Set.range (M.point f)) (f : F) :
    (univ.filter fun v => C v f ≠ 0).card = M.sideCount f := by
  classical
  let _ := M.finite f
  have inV (i : M.corner f) : ∃ v, M.vertex v = M.point f i := by
    obtain ⟨j,hj⟩ := M.vertices f i
    rcases hj with rfl|rfl
    · exact ⟨_,(M.left _).symm.trans (M.first f j)⟩
    · exact ⟨_,(M.right _).symm.trans (M.last f j)⟩
  choose k hk using inV
  have ik : Injective k := by
    intro i j eq
    exact M.point_inj f ((hk i).symm.trans ((congrArg M.vertex eq).trans (hk j)))
  have seteq : univ.filter (fun v => C v f ≠ 0) = univ.image k := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and,support]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,inj ((hk i).trans hi)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,(hk i).symm⟩
  rw [seteq,Finset.card_image_of_injective _ ik]
  exact Finset.card_univ

omit [Fintype E] in
/-- Counting right angles and straight angles in units of π/2. Here 0 means
absence, 1 an original corner and 2 a point inserted on a side. -/
theorem sum_rectangular_angles (C : V → F → ℕ)
    (small : ∀ v f, C v f ≤ 2)
    (corners : (∑ f, (univ.filter fun v => C v f = 1).card) = 4 * Fintype.card F)
    (incidence : ∀ f, (univ.filter fun v => C v f ≠ 0).card = M.sideCount f) :
    (∑ v, ∑ f, C v f) + 4 * Fintype.card F = 2 * ∑ f, M.sideCount f := by
  rw [Finset.sum_comm,← corners,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [← incidence f,Finset.card_filter,Finset.card_filter,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have := small v f
  split_ifs <;> omega

omit [Fintype E] in
/-- The boundary vertices in `tips` may have only a single incident quadrant.
At other boundary vertices there are at least two, and in the interior at least
four. Negative curvature at interior cone points is allowed. -/
theorem vertex_angle_bound (C : V → F → ℕ) (bd : V → Bool) (tips : Finset V)
    (inside : ∀ v, bd v = false → 4 ≤ ∑ f, C v f)
    (straight : ∀ v, bd v = true → v ∉ tips → 2 ≤ ∑ f, C v f)
    (tip : ∀ v, bd v = true → v ∈ tips → 1 ≤ ∑ f, C v f) :
    4 * Fintype.card V ≤
      (∑ v, ∑ f, C v f) + 2 * (univ.filter fun v => bd v).card + tips.card := by
  classical
  have h (v : V) : 4 ≤ (∑ f, C v f) + 2 * (if bd v then 1 else 0) +
      (if v ∈ tips then 1 else 0) := by
    cases hv : bd v
    · have := inside v hv
      simp only [Bool.false_eq_true,ite_false]
      omega
    · simp only [ite_true]
      split
      · have := tip v hv ‹_›
        omega
      · have := straight v hv ‹_›
        omega
  have sum := Finset.sum_le_sum (s := univ) (fun v _ => h v)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_boole,Finset.sum_boole] at sum
  simpa [Nat.mul_comm] using sum

variable [Nonempty V] [CompactSpace Y] [T2Space Y]
  [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]

/-- Euler's bound and the two angle counts force at least four boundary
exceptions in any such rectangular dissection. -/
theorem four_tips (C : V → F → ℕ) (bd : V → Bool) (tips : Finset V)
    (small : ∀ v f, C v f ≤ 2)
    (corners : (∑ f, (univ.filter fun v => C v f = 1).card) = 4 * Fintype.card F)
    (incidence : ∀ f, (univ.filter fun v => C v f ≠ 0).card = M.sideCount f)
    (inside : ∀ v, bd v = false → 4 ≤ ∑ f, C v f)
    (straight : ∀ v, bd v = true → v ∉ tips → 2 ≤ ∑ f, C v f)
    (tip : ∀ v, bd v = true → v ∈ tips → 1 ≤ ∑ f, C v f)
    (count : (∑ f, M.sideCount f) + (univ.filter fun v => bd v).card ≤ 2 * Fintype.card E) :
    4 ≤ tips.card := by
  have eul := M.euler
  have faces := M.sum_rectangular_angles C small corners incidence
  have verts := vertex_angle_bound C bd tips inside straight tip
  omega

/-- Exclusion of a rectangle-tiled bigon, using the actual incidence of
edges in the disk dissection. No Euler or total edge count hypothesis. -/
theorem no_bigon (C : V → F → ℕ) (bd : V → Bool) (tips : Finset V)
    (small : ∀ v f, C v f ≤ 2)
    (corners : (∑ f, (univ.filter fun v => C v f = 1).card) = 4 * Fintype.card F)
    (incidence : ∀ f, (univ.filter fun v => C v f ≠ 0).card = M.sideCount f)
    (inside : ∀ v, bd v = false → 4 ≤ ∑ f, C v f)
    (straight : ∀ v, bd v = true → v ∉ tips → 2 ≤ ∑ f, C v f)
    (tip : ∀ v, bd v = true → v ∈ tips → 1 ≤ ∑ f, C v f)
    (few : tips.card ≤ 2)
    (valence : ∀ e, (M.incidentFaces e).card ≤ 2)
    (enough : (univ.filter fun v => bd v).card ≤ M.exposedEdges.card) : False := by
  have four := M.four_tips C bd tips small corners incidence inside straight tip
    (M.edge_count bd valence enough)
  omega


/-- Local form using the four corners of each face, membership in a subdivided
face boundary, and two distinct exposed edges at every boundary vertex. -/
theorem no_bigon_of_local (C : V → F → ℕ) (bd : V → Bool) (tips : Finset V)
    (inj : Injective M.vertex) (small : ∀ v f, C v f ≤ 2)
    (four : ∀ f, (univ.filter fun v => C v f = 1).card = 4)
    (support : ∀ v f, C v f ≠ 0 ↔ M.vertex v ∈ Set.range (M.point f))
    (inside : ∀ v, bd v = false → 4 ≤ ∑ f, C v f)
    (straight : ∀ v, bd v = true → v ∉ tips → 2 ≤ ∑ f, C v f)
    (tip : ∀ v, bd v = true → v ∈ tips → 1 ≤ ∑ f, C v f)
    (few : tips.card ≤ 2)
    (valence : ∀ e, (M.incidentFaces e).card ≤ 2)
    (two : ∀ v, bd v = true → ∃ e e', e ≠ e' ∧
      e ∈ M.exposedEdges ∧ e' ∈ M.exposedEdges ∧
      (M.src e = v ∨ M.dst e = v) ∧ (M.src e' = v ∨ M.dst e' = v)) : False := by
  exact M.no_bigon C bd tips small (by simp [four,Nat.mul_comm])
    (M.incidence_of_support C inj support) inside straight tip few valence
    (M.enough_exposed_of_two bd two)

end RiemannSurface.Flat.Mesh.DiskCells
