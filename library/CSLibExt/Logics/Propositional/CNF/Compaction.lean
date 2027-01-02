/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

/-
Modified for Atlas by Meta Platforms, Inc.: ported exact last-occurrence variable compaction and
support model counts to the canonical CSLib CNF representation.
-/
module

public import MathlibExt.Data.Fintype.PrescribedFunctions
public import Mathlib.SetTheory.Cardinal.Finite
public import CSLibExt.Logics.Propositional.CNF.Restriction

/-! # Exact variable compaction for conjunctive normal form

This file renames the variables occurring in a canonical CNF to a dense initial range. The
renaming follows the source algorithm exactly: variables are deduplicated in last-occurrence
order, then replaced by their `List.idxOf` positions.
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL

namespace CNF

/-- The number of Boolean assignments to the variables occurring in a formula that satisfy it. -/
def modelCount (formula : CNF) : Nat :=
  letI (assignment : {x // x ∈ formula.vars} → Bool) : Decidable
      (formula.Satisfies fun x => if h : x ∈ formula.vars then assignment ⟨x, h⟩ else false) := by
    unfold Satisfies CNFClause.Satisfies CNFLiteral.Satisfies
    infer_instance
  (Finset.univ.filter fun assignment : {x // x ∈ formula.vars} → Bool =>
    formula.Satisfies fun x => if h : x ∈ formula.vars then assignment ⟨x, h⟩ else false).card

@[simp]
theorem modelCount_nil : modelCount [] = 1 := by
  classical
  simp [modelCount]

/-- Rename every occurring variable by its position in the last-occurrence list. -/
def compact (formula : CNF) : CNF :=
  let names := (formula.flatMap fun clause => clause.map Prod.fst).dedup
  formula.map fun clause => clause.map fun literal => (names.idxOf literal.1, literal.2)

/-- Compaction preserves the number of clauses. -/
@[simp]
theorem length_compact (formula : CNF) : formula.compact.length = formula.length := by
  simp [compact]

/-- Compaction preserves every clause length, in the original clause order. -/
theorem clauseLengths_compact (formula : CNF) :
    formula.compact.map List.length = formula.map List.length := by
  simp [compact]

/-- Compaction preserves every upper bound on clause length. -/
theorem boundedClauseLength_compact_iff (formula : CNF) (k : Nat) :
    (∀ clause ∈ formula.compact, clause.length ≤ k) ↔
      ∀ clause ∈ formula, clause.length ≤ k := by
  simp [compact]

/-- A name occurs in the deduplicated list of literal names of a formula exactly when it is one
of the formula's variables. -/
private theorem mem_dedup_names_iff (formula : CNF) (x : Nat) :
    x ∈ (formula.flatMap fun clause => clause.map Prod.fst).dedup ↔ x ∈ formula.vars := by
  simp [CNF.mem_vars]

/-- Compaction preserves the absence of duplicate clauses. -/
theorem nodup_compact_iff (formula : CNF) :
    formula.compact.Nodup ↔ formula.Nodup := by
  let L := (formula.flatMap fun clause => clause.map Prod.fst).dedup
  let rename := fun literal : Nat × Bool => (L.idxOf literal.1, literal.2)
  have mapBack {clause : CNFClause} (hclause : clause ∈ formula) :
      (clause.map rename).map (fun literal => (L.getD literal.1 0, literal.2)) = clause := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id clause]
    refine List.map_congr_left fun literal hliteral => ?_
    have hx : literal.1 ∈ L := (mem_dedup_names_iff formula _).mpr
      (CNF.mem_vars.mpr ⟨clause, hclause, literal.2, hliteral⟩)
    simp [rename, List.getElem?_idxOf hx]
  refine ⟨.of_map _, fun hnodup => hnodup.map_on fun clause hclause other hother heq => ?_⟩
  rw [← mapBack hclause, ← mapBack hother, heq]

/-- The deduplicated list of literal names of a formula has one entry per variable of the
formula. -/
private theorem length_dedup_names (formula : CNF) :
    (formula.flatMap fun clause => clause.map Prod.fst).dedup.length = formula.vars.card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  congr 1
  ext x
  exact List.mem_toFinset.trans (mem_dedup_names_iff formula x)

/-- The variables of a compacted formula are exactly its dense initial range. -/
theorem vars_compact (formula : CNF) :
    formula.compact.vars = Finset.range formula.vars.card := by
  let L := (formula.flatMap fun clause => clause.map Prod.fst).dedup
  have himage : formula.compact.vars = formula.vars.image (L.idxOf ·) := by
    ext j
    simp only [CNF.mem_vars, compact, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨clause, hclause, rfl⟩, b, hj⟩
      obtain ⟨literal, hliteral, heq⟩ := List.mem_map.mp hj
      exact ⟨_, ⟨clause, hclause, _, hliteral⟩, congrArg Prod.fst heq⟩
    · rintro ⟨x, ⟨clause, hclause, b, hx⟩, rfl⟩
      exact ⟨_, ⟨clause, hclause, rfl⟩, b, List.mem_map_of_mem hx⟩
  rw [himage, ← length_dedup_names]
  ext j
  simp only [Finset.mem_image, Finset.mem_range, ← mem_dedup_names_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact List.idxOf_lt_length_iff.mpr hx
  · exact fun hj => ⟨L[j], List.getElem_mem hj, (List.nodup_dedup _).idxOf_getElem j hj⟩

/-- Satisfaction after compaction is satisfaction before compaction with names translated by
their exact last-occurrence positions. -/
theorem satisfies_compact_iff (formula : CNF) (assignment : Nat → Bool) :
    formula.compact.Satisfies assignment ↔
      formula.Satisfies fun x =>
        assignment ((formula.flatMap fun C => C.map Prod.fst).dedup.idxOf x) := by
  simp [compact, CNF.satisfies_def, CNFClause.satisfies_def]

/-- Exact variable compaction preserves the number of assignments to the occurring variables. -/
theorem modelCount_compact (formula : CNF) :
    formula.compact.modelCount = formula.modelCount := by
  classical
  let L := (formula.flatMap fun clause => clause.map Prod.fst).dedup
  let rename (x : {x // x ∈ formula.vars}) : {x // x ∈ formula.compact.vars} := ⟨L.idxOf x.1, by
    rw [vars_compact, Finset.mem_range, ← length_dedup_names]
    exact List.idxOf_lt_length_iff.mpr ((mem_dedup_names_iff formula _).mpr x.2)⟩
  have hinj : Function.Injective rename := fun x y hxy => Subtype.ext <|
    (List.idxOf_inj ((mem_dedup_names_iff formula _).mpr x.2)).mp (congrArg Subtype.val hxy)
  let supportEquiv := Equiv.ofBijective rename
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [vars_compact]⟩)
  rw [modelCount, modelCount, ← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr
    ((supportEquiv.arrowCongr (Equiv.refl Bool)).symm.subtypeEquiv fun a => ?_)
  rw [satisfies_compact_iff]
  refine ⟨CNF.satisfies_congr fun x hx => ?_, CNF.satisfies_congr fun x hx => ?_⟩ <;>
    simp [hx, supportEquiv, rename, L, (rename ⟨x, hx⟩).2]

/-- If every occurring name is below `N`, the count over all `Fin N` assignments is the support
count times one Boolean choice for each unused ambient variable. -/
theorem card_satisfying_fin (formula : CNF) (N : Nat)
    (hvars : ∀ x ∈ formula.vars, x < N) :
    Nat.card {assignment : Fin N → Bool //
      formula.Satisfies fun x => if h : x < N then assignment ⟨x, h⟩ else false} =
      2 ^ (N - formula.vars.card) * formula.modelCount := by
  classical
  let occurs : Fin N → Prop := fun i => i.1 ∈ formula.vars
  let supportEquiv : {x // x ∈ formula.vars} ≃ {i : Fin N // occurs i} :=
    { toFun := fun x => ⟨⟨x.1, hvars x.1 x.2⟩, x.2⟩
      invFun := fun i => ⟨i.1.1, i.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
  let firstEquiv : ({i : Fin N // occurs i} → Bool) ≃
      ({x // x ∈ formula.vars} → Bool) :=
    (Equiv.arrowCongr supportEquiv (Equiv.refl Bool)).symm
  let split : (Fin N → Bool) ≃
      ({x // x ∈ formula.vars} → Bool) × ({i : Fin N // ¬occurs i} → Bool) :=
    (Equiv.piEquivPiSubtypeProd occurs fun _ => Bool).trans
      (Equiv.prodCongr firstEquiv (Equiv.refl _))
  have hpredicate (assignment : Fin N → Bool) :
      formula.Satisfies (fun x => if h : x < N then assignment ⟨x, h⟩ else false) ↔
        formula.Satisfies (fun x => if h : x ∈ formula.vars then
          (split assignment).1 ⟨x, h⟩ else false) := by
    constructor
    · apply CNF.satisfies_congr
      intro x hx
      simp only [hvars x hx, hx, dite_true]
      rfl
    · apply CNF.satisfies_congr
      intro x hx
      simp only [hx, hvars x hx, dite_true]
      rfl
  rw [modelCount, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have e :
      {assignment : Fin N → Bool //
        formula.Satisfies fun x => if h : x < N then assignment ⟨x, h⟩ else false} ≃
      {assignment : {x // x ∈ formula.vars} → Bool //
        formula.Satisfies fun x => if h : x ∈ formula.vars then assignment ⟨x, h⟩ else false} ×
        ({i : Fin N // ¬occurs i} → Bool) :=
    (split.subtypeEquiv hpredicate).trans Equiv.prodSubtypeFstEquivSubtypeProd
  have hfree : Nat.card {i : Fin N // ¬occurs i} = N - formula.vars.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin]
    congr 2
    calc
      Fintype.card {i : Fin N // occurs i} = Fintype.card {x // x ∈ formula.vars} :=
        Fintype.card_congr supportEquiv.symm
      _ = formula.vars.card := Fintype.card_coe _
  have hfreeAssignments : Nat.card ({i : Fin N // ¬occurs i} → Bool) =
      2 ^ (N - formula.vars.card) := by
    have hfreeFintype : Fintype.card {i : Fin N // ¬occurs i} =
        N - formula.vars.card := by
      simpa [Nat.card_eq_fintype_card] using hfree
    rw [Nat.card_eq_fintype_card]
    convert Fintype.card_filter_univ_eqOn
      (∅ : Finset {i : Fin N // ¬occurs i}) (fun _ => false) using 1 <;>
      simp [hfreeFintype]
  rw [Nat.card_congr e, Nat.card_prod, hfreeAssignments, mul_comm]

end CNF

end Cslib.Logic.LegacyPL
