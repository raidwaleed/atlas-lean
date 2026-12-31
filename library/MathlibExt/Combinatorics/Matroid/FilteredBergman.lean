/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Quotient.Basic
public import MathlibExt.Combinatorics.Matroid.ChowRing
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Tauto

/-!
# Order filters of matroid flats and a single flip

For a loopless matroid on a finite nonempty ground type, the filter specifies which
flags and closures may index cones. We store a cone by its full preimage in real
coordinate space, allowing any multiple of the all-ones vector. This representation
retains the zero cone when neither points nor flats are chosen.

The order-theoretic definitions need no finiteness or looplessness. The full-filter
specialization below uses only this construction, not an identification with a
separately defined fan.
-/

open Set

noncomputable section

namespace MathlibExt.Combinatorics.Matroid

variable {E : Type*} {M : _root_.Matroid E} {P Q C : Set (Set E)} {I Z : Set E}

/-- An order filter consists of nonempty proper flats and contains every larger
proper flat. No closure under intersection or nonemptiness of the filter is required.

Source: ATLAS, *Bergman fan of an order filter*, order-filter condition. -/
@[expose] public def filterOfFlats (M : _root_.Matroid E) (P : Set (Set E)) : Prop :=
  (∀ F ∈ P, M.IsFlat F ∧ F.Nonempty ∧ F ≠ M.E) ∧
    ∀ F ∈ P, ∀ G, M.IsFlat G → G ≠ M.E → F ⊆ G → G ∈ P

/-- The full filter is the set of underlying sets of the Chow ring's proper flats. -/
@[expose] public def fullFilter (M : _root_.Matroid E) : Set (Set E) :=
  Set.range (fun F : Chow.ProperFlat M => F.val)

/-- A legal index for the filter `P` is a flag `C` in `P` together with a strict
subset `I` of its intersection in the ground set. For an empty flag the intersection
is the entire ground `M.E`. The closure of `I` must be neither the ground nor a
member of `P`. Independence of `I` is not required.

Source: ATLAS, *Bergman fan of an order filter*, cone indices. -/
@[expose] public def coneIndex (M : _root_.Matroid E) (P : Set (Set E))
    (I : Set E) (C : Set (Set E)) : Prop :=
  C ⊆ P ∧ C.Pairwise (fun F G => F ⊆ G ∨ G ⊆ F) ∧
    I ⊂ M.E ∩ ⋂₀ C ∧ M.closure I ∉ insert M.E P

/-- A matroidal flip from the filter `P` to `Q` at the specified center `Z`.
The center is a missing nonempty proper flat, every strictly larger proper flat
is already present, and `Q` adjoins just `Z`. The change of fans uses these
filters on the same matroid.

Source: ATLAS, *Matroidal flip at a maximal missing flat*. -/
@[expose] public def filterFlip (M : _root_.Matroid E) (P Q : Set (Set E)) (Z : Set E) : Prop :=
  filterOfFlats M P ∧ M.IsFlat Z ∧ Z.Nonempty ∧ Z ≠ M.E ∧ Z ∉ P ∧
    (∀ Y, M.IsFlat Y → Y ≠ M.E → Z ⊂ Y → Y ∈ P) ∧ Q = insert Z P

/-- Membership of the full filter is exactly the predicate defining `Chow.ProperFlat`. -/
public theorem mem_fullFilter : Z ∈ fullFilter M ↔ M.IsFlat Z ∧ Z.Nonempty ∧ Z ≠ M.E :=
  Set.ext_iff.mp (Subtype.range_val_subtype (p := fun F => M.IsFlat F ∧ F.Nonempty ∧ F ≠ M.E)) Z

/-- The empty family is an order filter for any matroid. -/
public theorem filterOfFlats.empty (M : _root_.Matroid E) : filterOfFlats M ∅ := by
  simp [filterOfFlats]

/-- All the nonempty proper flats form an order filter for any matroid. -/
public theorem filterOfFlats.full (M : _root_.Matroid E) : filterOfFlats M (fullFilter M) := by
  refine ⟨fun _ h => mem_fullFilter.mp h, ?_⟩
  intro F hF G hg hne hsub
  exact mem_fullFilter.mpr ⟨hg, (mem_fullFilter.mp hF).2.1.mono hsub, hne⟩

/-- The empty flag allows precisely the strict subsets of the ground whose closure
is not the ground or a selected flat. This holds even for a non-spanning ground type. -/
public theorem coneIndex_empty_iff :
    coneIndex M P I ∅ ↔ I ⊂ M.E ∧ M.closure I ≠ M.E ∧ M.closure I ∉ P := by
  simp [coneIndex, Set.Pairwise]

/-- The insertion rule is equivalent to maximality in the complement of `P`
inside the full filter, with the target filter specified by equality. -/
public theorem filterFlip_iff_maximal :
    filterFlip M P Q Z ↔ filterOfFlats M P ∧
      Maximal (fun F => F ∈ fullFilter M \ P) Z ∧ Q = insert Z P := by
  rw [maximal_iff_forall_gt]
  constructor
  · rintro ⟨hP, hz, hn, hp, hm, hmax, hQ⟩
    refine ⟨hP, ⟨⟨mem_fullFilter.mpr ⟨hz, hn, hp⟩, hm⟩, ?_⟩, hQ⟩
    intro Y hZY hY
    obtain ⟨hy, _, he⟩ := mem_fullFilter.mp hY.1
    exact hY.2 (hmax Y hy he hZY)
  · rintro ⟨hP, ⟨⟨hz, hm⟩, hmax⟩, hQ⟩
    obtain ⟨hf, hn, hp⟩ := mem_fullFilter.mp hz
    refine ⟨hP, hf, hn, hp, hm, ?_, hQ⟩
    intro Y hy he hs
    by_contra h
    exact hmax hs ⟨mem_fullFilter.mpr ⟨hy, hn.mono hs.1, he⟩, h⟩

/-- Adjoining the specified maximal missing flat preserves upward closure. -/
public theorem filterFlip.target (h : filterFlip M P Q Z) : filterOfFlats M Q := by
  obtain ⟨hP, hz, hn, hp, _, hmax, rfl⟩ := h
  constructor
  · rintro F (rfl | hF)
    · exact ⟨hz, hn, hp⟩
    · exact hP.1 F hF
  · rintro F (rfl | hF) G hg he hs
    · rcases hs.eq_or_ssubset with rfl | hlt
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (hmax G hg he hlt)
    · exact mem_insert_of_mem _ (hP.2 F hF G hg he hs)

/-- For a missing proper flat `Z` of an order filter, adjoining `Z` alone is a
flip exactly when the enlarged family is still an order filter. -/
public theorem filterFlip_insert_iff (hP : filterOfFlats M P) (hz : Z ∈ fullFilter M)
    (hm : Z ∉ P) : filterFlip M P (insert Z P) Z ↔ filterOfFlats M (insert Z P) := by
  refine ⟨filterFlip.target, fun hQ => ?_⟩
  obtain ⟨hf, hn, hp⟩ := mem_fullFilter.mp hz
  refine ⟨hP, hf, hn, hp, hm, ?_, rfl⟩
  intro Y hy he hs
  have hy' := hQ.2 Z (mem_insert _ _) Y hy he hs.1
  exact (mem_insert_iff.mp hy').resolve_left (ssubset_iff_subset_ne.mp hs).2.symm

/-- A flip changes membership of exactly one set, its center. -/
public theorem filterFlip.difference (h : filterFlip M P Q Z) : Q \ P = {Z} := by
  obtain ⟨_, _, _, _, hm, _, rfl⟩ := h
  exact Set.insert_sdiff_eq_singleton hm

/-- For a given order filter and a specified maximal missing proper flat, there is
exactly one target filter of a flip at that center. -/
public theorem filterOfFlats.existsUnique_flip (hP : filterOfFlats M P)
    (hz : Maximal (fun F => F ∈ fullFilter M \ P) Z) :
    ∃! Q, filterFlip M P Q Z := by
  exact ⟨insert Z P, filterFlip_iff_maximal.mpr ⟨hP, hz, rfl⟩,
    fun _ h => (filterFlip_iff_maximal.mp h).2.2⟩

/-- On a finite ground type, every non-full order filter admits a choice of
center and a flip at it. The center need not be unique. -/
public theorem filterOfFlats.exists_flip [Finite E] (hP : filterOfFlats M P)
    (h : P ≠ fullFilter M) : ∃ Z Q, filterFlip M P Q Z := by
  have hs : P ⊆ fullFilter M := fun _ hF => mem_fullFilter.mpr (hP.1 _ hF)
  have hn : (fullFilter M \ P).Nonempty :=
    Set.not_subset.mp (fun h' => h (Subset.antisymm hs h'))
  obtain ⟨Z, hz⟩ := (fullFilter M \ P).toFinite.exists_maximal hn
  exact ⟨Z, (hP.existsUnique_flip hz).exists⟩

/-- For a flag omitting the flip center, a legal index survives the flip exactly
when its point set does not close to the center. -/
public theorem filterFlip.old_flag (h : filterFlip M P Q Z) (hz : Z ∉ C) :
    coneIndex M Q I C ↔ coneIndex M P I C ∧ M.closure I ≠ Z := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  have he : C ⊆ insert Z P ↔ C ⊆ P := by
    refine ⟨fun hC F hF => ?_, fun hC => hC.trans (subset_insert _ _)⟩
    exact (mem_insert_iff.mp (hC hF)).resolve_left (fun h => hz (h ▸ hF))
  simp only [coneIndex, he, mem_insert_iff, not_or]
  tauto

/-- For a flip centered at `Z` and a flag `C` omitting `Z`, inserting the center
into the flag gives a legal target index precisely for a surviving old index with
`I` strictly inside `Z` and every old flag member strictly above `Z`. -/
public theorem filterFlip.new_flag (h : filterFlip M P Q Z) (hz : Z ∉ C) :
    coneIndex M Q I (insert Z C) ↔ coneIndex M P I C ∧ M.closure I ≠ Z ∧
      I ⊂ Z ∧ ∀ F ∈ C, Z ⊂ F := by
  have hold := h.old_flag (I := I) hz
  obtain ⟨hP, hf, _, hp, hm, _, rfl⟩ := h
  have hinter (hC : ∀ F ∈ C, Z ⊂ F) : M.E ∩ ⋂₀ insert Z C = Z := by
    rw [sInter_insert, inter_eq_left.mpr (subset_sInter fun F hF => (hC F hF).1),
      inter_eq_right.mpr hf.subset_ground]
  constructor
  · rintro ⟨hc, hchain, hs, hx⟩
    have hsub : C ⊆ insert Z P := (subset_insert _ _).trans hc
    obtain ⟨hpair, hcomp⟩ := pairwise_insert_of_notMem hz |>.mp hchain
    have hC (F) (hF : F ∈ C) : Z ⊂ F := by
      have hFP := (mem_insert_iff.mp (hsub hF)).resolve_left (ne_of_mem_of_not_mem hF hz)
      have hn : ¬ F ⊆ Z := fun hFZ => hm (hP.2 F hFP Z hf hp hFZ)
      exact ⟨(hcomp F hF).1.resolve_right hn, hn⟩
    have hs' : I ⊂ M.E ∩ ⋂₀ C := Set.ssubset_of_ssubset_of_subset hs
      (fun _ h => ⟨h.1, mem_sInter.mpr fun F hF =>
        mem_sInter.mp h.2 F (mem_insert_of_mem _ hF)⟩)
    obtain ⟨hi, hn⟩ := hold.mp ⟨hsub, hpair, hs', hx⟩
    exact ⟨hi, hn, by rwa [hinter hC] at hs, hC⟩
  · rintro ⟨hi, hn, hs, hC⟩
    obtain ⟨hc, hpair, _, hx⟩ := hold.mpr ⟨hi, hn⟩
    refine ⟨insert_subset (mem_insert _ _) hc, pairwise_insert.mpr ⟨hpair, ?_⟩,
      by rwa [hinter hC], hx⟩
    intro F hF _
    exact ⟨Or.inl (hC F hF).1, Or.inr (hC F hF).1⟩

variable [Fintype E]

open Classical in
/-- The saturated representative of a cone indexed by `I,C` on a finite ground
type. A representative has an arbitrary constant part and nonnegative coefficients
on the indicated point vectors and flat indicators. Values of the coefficients
outside `I` and `C` are immaterial. The formula itself needs no legality assumption.

Source: ATLAS, *Bergman fan of an order filter*, generators modulo constants. -/
@[expose] public def filterCone (I : Set E) (C : Set (Set E)) : Set (E → ℝ) :=
  {x | ∃ (a : E → ℝ) (b : Set E → ℝ) (c : ℝ), (∀ i ∈ I, 0 ≤ a i) ∧ (∀ F ∈ C, 0 ≤ b F) ∧
    ∀ i, x i = c + I.indicator a i + ∑ F : Set E, if F ∈ C ∧ i ∈ F then b F else 0}

/-- The cone family of the filter `P` on a finite ground type, represented by
saturated preimages. For the Bergman fan take `M` loopless with nonempty ground
`M.E = univ` and `filterOfFlats M P`. A cone belongs when *some* legal index
generates it. The construction need not distinguish different indices.

Source: ATLAS, *Bergman fan of an order filter*, closure exclusion and cone family. -/
@[expose] public def filteredFan (M : _root_.Matroid E) (P : Set (Set E)) :
    Set (Set (E → ℝ)) :=
  {s | ∃ I C, coneIndex M P I C ∧ s = filterCone I C}

/-- At a flip with specified center, every target cone has a presentation from
an old legal index whose point set does not close to the center. Either the flag
is unchanged, or the center is inserted below all its members with the point set
strictly inside it. This describes the two families without assuming that distinct
indices give distinct cones. -/
public theorem filterFlip.mem_target_fan (h : filterFlip M P Q Z) {s : Set (E → ℝ)} :
    s ∈ filteredFan M Q ↔ ∃ I C, coneIndex M P I C ∧ M.closure I ≠ Z ∧
      (s = filterCone I C ∨ I ⊂ Z ∧ (∀ F ∈ C, Z ⊂ F) ∧ s = filterCone I (insert Z C)) := by
  constructor
  · rintro ⟨I, C, hi, rfl⟩
    by_cases hz : Z ∈ C
    · have he : insert Z (C \ {Z}) = C := by rw [insert_sdiff_singleton, insert_eq_of_mem hz]
      have hn : Z ∉ C \ {Z} := by simp
      have hi' : coneIndex M Q I (insert Z (C \ {Z})) := by rwa [he]
      obtain ⟨hc, hx, hs, hF⟩ := (h.new_flag hn).mp hi'
      exact ⟨I, C \ {Z}, hc, hx, Or.inr ⟨hs, hF, by rw [he]⟩⟩
    · obtain ⟨hc, hx⟩ := (h.old_flag hz).mp hi
      exact ⟨I, C, hc, hx, Or.inl rfl⟩
  · rintro ⟨I, C, hi, hx, hs⟩
    have hz : Z ∉ C := fun hZ => h.2.2.2.2.1 (hi.1 hZ)
    rcases hs with he | ⟨hs, hF, he⟩
    · exact ⟨I, C, (h.old_flag hz).mpr ⟨hi, hx⟩, he⟩
    · exact ⟨I, insert Z C, (h.new_flag hz).mpr ⟨hi, hx, hs, hF⟩, he⟩

/-- Adding a constant function does not change membership in a filter cone, for
any index on a finite ground type. -/
public theorem filterCone_add_const_iff (x : E → ℝ) (c : ℝ) :
    (fun i => x i + c) ∈ filterCone I C ↔ x ∈ filterCone I C := by
  constructor
  · rintro ⟨a, b, d, ha, hb, h⟩
    refine ⟨a, b, d - c, ha, hb, fun i => ?_⟩
    have he := h i
    exact (eq_sub_of_add_eq he).trans (by abel)
  · rintro ⟨a, b, d, ha, hb, h⟩
    refine ⟨a, b, d + c, ha, hb, fun i => ?_⟩
    simp only [h i]
    abel

/-- With no generators the saturated cone consists exactly of the constant functions,
so its quotient consists of zero, not the empty set. -/
public theorem filterCone_empty :
    filterCone (∅ : Set E) ∅ = Set.range (fun c : ℝ => fun _ : E => c) := by
  ext x
  constructor
  · rintro ⟨a, b, c, _, _, he⟩
    exact ⟨c, funext fun i => by simpa using (he i).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨0, 0, c, by simp⟩

-- The full filter leaves no nonempty point set: its closure would be either
-- a nonempty proper flat or the ground. For the converse a finite nonempty flag
-- has a least member, which is nonempty by the filter condition.
omit [Fintype E] in
/-- For a loopless matroid whose finite nonempty ground is the entire type, a full
filter index consists precisely of a flag of nonempty proper flats and `I = ∅`.
The empty flag is included. -/
public theorem coneIndex_full_iff [Finite E] [Nonempty E] [M.Loopless] (hE : M.E = univ) :
    coneIndex M (fullFilter M) I C ↔ C ⊆ fullFilter M ∧
      C.Pairwise (fun F G => F ⊆ G ∨ G ⊆ F) ∧ I = ∅ := by
  constructor
  · rintro ⟨hc, hchain, hs, hx⟩
    refine ⟨hc, hchain, ?_⟩
    by_contra hne
    have hi := (nonempty_iff_ne_empty.mpr hne).mono
      (M.subset_closure I (hs.1.trans inter_subset_left))
    have hflat := M.isFlat_closure I
    exact hx (mem_insert_of_mem _ (mem_fullFilter.mpr
      ⟨hflat, hi, fun h => hx (mem_insert_iff.mpr (Or.inl h))⟩))
  · rintro ⟨hc, hchain, rfl⟩
    refine ⟨hc, hchain, empty_ssubset.mpr ?_, ?_⟩
    · rw [hE, univ_inter]
      rcases C.eq_empty_or_nonempty with he | hn
      · rw [he, sInter_empty]
        exact univ_nonempty
      obtain ⟨F, hmin⟩ := C.toFinite.exists_minimal hn
      refine (mem_fullFilter.mp (hc hmin.1)).2.1.mono (subset_sInter fun G hG => ?_)
      by_cases he : F = G
      · exact he.subset
      exact (hchain hmin.1 hG he).elim id (hmin.le_of_le hG)
    · rw [M.closure_empty, M.loops_eq_empty, mem_insert_iff, mem_fullFilter]
      rintro (he | ⟨_, hn, _⟩)
      · exact univ_nonempty.ne_empty (hE.symm.trans he.symm)
      · exact not_nonempty_empty hn

/-- Specializing the filtered formula to all nonempty proper flats of a loopless
matroid on a finite nonempty ground type gives exactly the cones generated by flag
indicators alone, including the empty flag. -/
public theorem filteredFan_full [Nonempty E] [M.Loopless] (hE : M.E = univ) :
    filteredFan M (fullFilter M) =
      {s | ∃ C ⊆ fullFilter M, C.Pairwise (fun F G => F ⊆ G ∨ G ⊆ F) ∧ s = filterCone ∅ C} := by
  ext s
  simp only [filteredFan, mem_ofPred_eq, coneIndex_full_iff hE]
  constructor
  · rintro ⟨I, C, ⟨hc, hchain, rfl⟩, he⟩
    exact ⟨C, hc, hchain, he⟩
  · rintro ⟨C, hc, hchain, he⟩
    exact ⟨∅, C, ⟨hc, hchain, rfl⟩, he⟩

-- A sum of point and flat classes agrees with the class of `x` precisely when
-- the coordinate discrepancy is a single constant. Coefficients in this lemma
-- are nonnegative everywhere, not just on the two indexing sets.
open Classical in
private theorem projected_sum (I : Set E) (C : Set (Set E)) (x : E → ℝ)
    (a : E → Nonneg ℝ) (b : Set E → Nonneg ℝ) :
    let π := (Submodule.span ℝ {(1 : E → ℝ)}).mkQ
    (∑ k ∈ I.toFinset, a k • π (({k} : Set E).indicator 1)) +
        (∑ F ∈ C.toFinset, b F • π (F.indicator 1)) = π x ↔
      ∃ c : ℝ, ∀ i, x i = c + I.indicator (fun k => (a k : ℝ)) i +
        ∑ F : Set E, if F ∈ C ∧ i ∈ F then (b F : ℝ) else 0 := by
  have hI (i : E) :
      (∑ k ∈ I.toFinset, (a k : ℝ) • ({k} : Set E).indicator (1 : E → ℝ)) i =
        I.indicator (fun k => (a k : ℝ)) i := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_apply,
      mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      mem_toFinset]
  have hC (i : E) : (∑ F ∈ C.toFinset, (b F : ℝ) • F.indicator (1 : E → ℝ)) i =
      ∑ F : Set E, if F ∈ C ∧ i ∈ F then (b F : ℝ) else 0 := by
    have he : C.toFinset = Finset.univ.filter (fun F => F ∈ C) := by ext; simp
    rw [he, Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun F _ => ?_
    simp [Set.indicator_apply, mul_ite, ite_and]
  dsimp only
  simp only [← Nonneg.coe_smul, ← map_smul, ← map_sum, ← map_add]
  rw [eq_comm, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    Submodule.mem_span_singleton]
  refine exists_congr fun c => ?_
  rw [eq_sub_iff_add_eq, eq_comm, funext_iff]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, hI, hC, add_assoc]

/-- On a finite ground type, write `π` for the quotient by the span of the all-ones
vector. For every point set `I` and flag family `C`, the cone is the full preimage
of the nonnegative span of the classes of the point vectors and the flat indicators.
Its image is exactly that span. The span includes zero even for two empty index sets.
No matroid hypotheses are needed for this coordinate calculation. -/
public theorem filterCone_quotient (I : Set E) (C : Set (Set E)) :
    let π := (Submodule.span ℝ {(1 : E → ℝ)}).mkQ
    let K := PointedCone.hull ℝ (((fun i => π (({i} : Set E).indicator 1)) '' I) ∪
      ((fun F : Set E => π (F.indicator 1)) '' C))
    filterCone I C = π ⁻¹' (K : Set _) ∧ π '' filterCone I C = (K : Set _) := by
  classical
  intro π K
  suffices he : filterCone I C = π ⁻¹' (K : Set _) from
    ⟨he, by rw [he, Set.image_preimage_eq _ (Submodule.mkQ_surjective _)]⟩
  ext x
  change x ∈ filterCone I C ↔ π x ∈ K
  unfold K PointedCone.hull
  rw [Submodule.span_union, Submodule.mem_sup]
  conv_rhs =>
    rw [← Set.coe_toFinset I, ← Set.coe_toFinset C]
    simp only [Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨a, b, c, ha, hb, hx⟩
    let u : E → Nonneg ℝ := fun i => ⟨max (a i) 0, le_max_right _ _⟩
    let v : Set E → Nonneg ℝ := fun F => ⟨max (b F) 0, le_max_right _ _⟩
    refine ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, (projected_sum I C x u v).mpr ⟨c, ?_⟩⟩
    have hu : I.indicator (fun k => (u k : ℝ)) = I.indicator a :=
      Set.indicator_congr (fun k hk => max_eq_left (ha k hk))
    intro i
    rw [hx, hu]
    congr 1
    refine Finset.sum_congr rfl fun F _ => ?_
    split
    · exact (max_eq_left (hb F ‹F ∈ C ∧ i ∈ F›.1)).symm
    · rfl
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, he⟩
    obtain ⟨c, hc⟩ := (projected_sum I C x a b).mp he
    exact ⟨fun i => (a i : ℝ), fun F => (b F : ℝ), c,
      fun i _ => (a i).2, fun F _ => (b F).2, hc⟩

end MathlibExt.Combinatorics.Matroid

end
