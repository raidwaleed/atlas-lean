/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.HyperLTL

/-!
# Tests for HyperLTL
-/

namespace Cslib.HyperLTL.Tests

universe u v w

variable {Atom : Type u} {Var : Type v} {State : Type w}

/-! ### Observational determinism -/

-- The formula `⋀_{a ∈ L} (a_π ↔ a_π')`, for the trace variables `π = 0` and `π' = 1`.
private def agree : List Atom → LTL.Formula (Atom × ℕ)
  | [] => .top
  | a :: L => .and (.iff (.atom (a, 0)) (.atom (a, 1))) (agree L)

private theorem ltlVars_agree (L : List Atom) : ltlVars (agree L) ⊆ {0, 1} := by
  induction L with
  | nil => simp [agree, ltlVars]
  | cons a L ih =>
    simp only [agree, LTL.Formula.iff, LTL.Formula.imp, LTL.Formula.or, ltlVars]
    grind

-- `∀π. ∀π'. π[0] =_{L_in} π'[0] → π =_{L_out} π'`, where `π =_L π'` is `G ⋀_{a ∈ L} (a_π ↔ a_π')`.
private def observationalDeterminism (Lin Lout : List Atom) : Sentence Atom ℕ :=
  ⟨.all 0 (.all 1 (.ltl (.imp (agree Lin) (.always (agree Lout))))), by
    have hin := ltlVars_agree Lin
    have hout := ltlVars_agree Lout
    simp only [Formula.free, LTL.Formula.imp, LTL.Formula.or, LTL.Formula.always,
      LTL.Formula.eventually, ltlVars]
    grind⟩

private theorem satisfiesLTL_agree {Γ : Assignment Atom ℕ} {t t' : ωSequence (Set Atom)}
    (h : Γ 0 = some t) (h' : Γ 1 = some t') (L : List Atom) :
    Γ.SatisfiesLTL (agree L) ↔ ∀ a ∈ L, a ∈ t 0 ↔ a ∈ t' 0 := by
  induction L with
  | nil => simp [agree, Assignment.SatisfiesLTL]
  | cons a L ih =>
    simp only [agree, LTL.Formula.iff, LTL.Formula.imp, LTL.Formula.or, Assignment.SatisfiesLTL, h,
      h', ih, List.forall_mem_cons, Option.mem_some_iff, exists_eq_left']
    tauto

-- The formula denotes observational determinism: any two traces of the set that agree on the
-- propositions `Lin` at time zero agree on the propositions `Lout` at all times.
example (Lin Lout : List Atom) (T : ωLanguage (Set Atom)) :
    T ∈ (observationalDeterminism Lin Lout).hyperproperty ↔ ∀ t ∈ T, ∀ t' ∈ T,
      (∀ a ∈ Lin, a ∈ t 0 ↔ a ∈ t' 0) → ∀ i, ∀ a ∈ Lout, a ∈ t i ↔ a ∈ t' i := by
  refine forall₂_congr fun t _ => forall₂_congr fun t' _ => ?_
  rw [Satisfies]
  set Γ : Assignment Atom ℕ := Function.update (Function.update _ 0 (some t)) 1 (some t')
  have h : Γ 0 = some t := by simp [Γ]
  have h' : Γ 1 = some t' := by simp [Γ]
  have hsuffix (i : ℕ) : (Γ.suffix i).SatisfiesLTL (agree Lout) ↔
      ∀ a ∈ Lout, a ∈ t.drop i 0 ↔ a ∈ t'.drop i 0 :=
    satisfiesLTL_agree (by simp [Assignment.suffix, h]) (by simp [Assignment.suffix, h']) Lout
  simp only [LTL.Formula.imp, LTL.Formula.or, LTL.Formula.always, LTL.Formula.eventually,
    Assignment.SatisfiesLTL, satisfiesLTL_agree h h', hsuffix, ωSequence.get_drop]
  grind

/-! ### Quantifiers -/

-- Over the empty set of traces, a universal formula holds and an existential one fails.
example [DecidableEq Var] (Γ : Assignment Atom Var) (π : Var) (ψ : Formula Atom Var) :
    Satisfies ⊥ Γ (.all π ψ) ∧ ¬ Satisfies ⊥ Γ (.ex π ψ) :=
  ⟨fun _ ht => (ωLanguage.notMem_bot _ ht).elim, fun ⟨_, ht, _⟩ => ωLanguage.notMem_bot _ ht⟩

-- An inner quantifier over the same variable replaces the outer choice.
example (a : Atom) (T : ωLanguage (Set Atom)) :
    Satisfies T (fun _ => none) (.all 0 (.ex 0 (.ltl (.atom (a, 0))))) ↔
      ∀ _t ∈ T, ∃ t ∈ T, a ∈ t 0 := by
  simp [Satisfies, Assignment.SatisfiesLTL]

example (a : Atom) : (Formula.ltl (.atom (a, 0))).free = {0} ∧
    (Formula.ex 1 (.ltl (.atom (a, 0)))).free = {0} ∧
    (Formula.ex 0 (.ltl (.atom (a, 0)))).free = ∅ := by
  simp [Formula.free, ltlVars]

/-! ### Assignments -/

-- The temporal operators advance all assigned traces together.
example (a b : Atom) (t t' : ωSequence (Set Atom)) :
    Assignment.SatisfiesLTL (fun π : Bool => some (if π then t else t'))
        (.next (.next (.and (.atom (a, true)) (.atom (b, false))))) ↔ a ∈ t 2 ∧ b ∈ t' 2 := by
  simp [Assignment.SatisfiesLTL, Assignment.suffix]

private theorem satisfiesLTL_congr {φ : LTL.Formula (Atom × Var)} {Γ Γ' : Assignment Atom Var}
    (h : ∀ π ∈ ltlVars φ, Γ π = Γ' π) : Γ.SatisfiesLTL φ ↔ Γ'.SatisfiesLTL φ := by
  induction φ generalizing Γ Γ' with
  | atom p =>
    change (∃ t ∈ Γ p.2, p.1 ∈ t 0) ↔ ∃ t ∈ Γ' p.2, p.1 ∈ t 0
    rw [h p.2 rfl]
  | top => rfl
  | not φ ih => exact not_congr (ih h)
  | and φ ψ ihφ ihψ =>
    exact and_congr (ihφ fun π hπ => h π (.inl hπ)) (ihψ fun π hπ => h π (.inr hπ))
  | next φ ih => exact ih fun π hπ => congrArg (Option.map _) (h π hπ)
  | «until» φ ψ ihφ ihψ =>
    exact exists_congr fun i => and_congr
      (ihψ fun π hπ => congrArg (Option.map _) (h π (.inr hπ)))
      (forall₂_congr fun j _ => ihφ fun π hπ => congrArg (Option.map _) (h π (.inl hπ)))

private theorem satisfies_congr [DecidableEq Var] {T : ωLanguage (Set Atom)}
    {ψ : Formula Atom Var} {Γ Γ' : Assignment Atom Var} (h : ∀ π ∈ ψ.free, Γ π = Γ' π) :
    Satisfies T Γ ψ ↔ Satisfies T Γ' ψ := by
  have hupdate {ψ : Formula Atom Var} {π : Var} {Γ Γ' : Assignment Atom Var}
      (h : ∀ π' ∈ ψ.free \ {π}, Γ π' = Γ' π') (t : ωSequence (Set Atom)) :
      ∀ π' ∈ ψ.free, Function.update Γ π (some t) π' = Function.update Γ' π (some t) π' := by
    intro π' hπ'
    by_cases hπ : π' = π
    · subst hπ
      simp
    · simp [hπ, h π' ⟨hπ', hπ⟩]
  induction ψ generalizing Γ Γ' with
  | ltl φ => exact satisfiesLTL_congr h
  | ex π ψ ih => exact exists_congr fun t => and_congr_right fun _ => ih (hupdate h t)
  | all π ψ ih => exact forall₂_congr fun t _ => ih (hupdate h t)

-- The truth of a closed formula does not depend on the assignment. In particular, the convention
-- for variables without a trace does not matter.
example [DecidableEq Var] (T : ωLanguage (Set Atom)) (ψ : Sentence Atom Var)
    (Γ : Assignment Atom Var) : Satisfies T Γ ψ.1 ↔ T ∈ ψ.hyperproperty :=
  satisfies_congr (by simp [ψ.2])

/-! ### Kripke structures -/

-- The states are `false`, the initial one, and `true`, the labelled one. Every state is its own
-- successor, and `true` is also a successor of `false`.
private def rising : RootedKripkeStructure Bool Unit where
  lts := ⟨fun s _ s' => s ≤ s'⟩
  initial := {false}
  label s _ := s = true
  root := false
  initial_eq := rfl
  serial s := ⟨(), s, le_rfl⟩

-- Some trace has the label at time one, but not every trace does.
example : rising.Satisfies (⟨.ex 0 (.ltl (.next (.atom ((), 0)))), by
    simp [Formula.free, ltlVars]⟩ : Sentence Unit ℕ) := by
  refine ⟨⟨fun i => {_a | 0 < i}⟩, ⟨fun i => decide (0 < i), rfl, fun i => ⟨(), ?_⟩, ?_⟩, ?_⟩
  · change decide (0 < i) ≤ decide (0 < i + 1)
    simp [Bool.le_true]
  · simp [rising]
  · simp [Satisfies, Assignment.SatisfiesLTL, Assignment.suffix]

example : ¬ rising.Satisfies (⟨.all 0 (.ltl (.next (.atom ((), 0)))), by
    simp [Formula.free, ltlVars]⟩ : Sentence Unit ℕ) := by
  intro h
  have := h ⟨fun _ => ∅⟩ ⟨fun _ => false, rfl, fun _ => ⟨(), le_rfl⟩, by simp [rising]⟩
  simp [Satisfies, Assignment.SatisfiesLTL, Assignment.suffix] at this

-- For finitely many states, the traces are those of the finite structures of the calculus `H_μ`.
example (K : HMuWanted.FiniteModel State Atom) (t : ℕ → Set Atom) :
    (⟨t⟩ : ωSequence (Set Atom)) ∈ RootedKripkeStructure.traces
        ⟨K.kripke, K.initialState, K.initial_eq, K.kripke.serial_iff.2 K.serial⟩ ↔
      t ∈ HMuWanted.modelTraces K :=
  exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => funext_iff.symm

end Cslib.HyperLTL.Tests
