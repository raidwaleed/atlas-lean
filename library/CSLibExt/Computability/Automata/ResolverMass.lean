/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Automata.NA.Total
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Memoryless stochastic resolvers

Use the transition relation and finite-word language of `NA.FinAcc`. A resolver assigns
one stochastic matrix to each letter. The matrices are indexed by the original states,
with zeros on absent transitions. No history or additional state is supplied to the resolver.
-/

@[expose] public section

open Cslib.Automata Cslib.Automata.Acceptor Matrix

namespace ResolverMass

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : NA.FinAcc Q α)

/-- **Memoryless stochastic resolver.** On a finite-state nondeterministic automaton `A`,
assign a real probability to each transition. For each state and letter, these probabilities
are nonnegative and sum to one over the successors. Extending by zero to missing edges gives
a row-stochastic transition matrix for each letter. Legal edges may have zero probability.

Source: [S. Paul, D. Purser, S. Schewe, Q. Tang, P. Totzke and D.-D. Yen, *Resolving
Nondeterminism by Chance* (CONCUR 2025, paper 32, §2 of arXiv:2504.10234v2)][paul2025resolving]
(not read; unverified). -/
structure Resolver where
  /-- The one-step transition matrix for each input letter. -/
  trans : α → Matrix Q Q ℝ
  /-- Every row is a probability distribution on the states. -/
  stochastic : ∀ a, trans a ∈ rowStochastic ℝ Q
  /-- Only transitions of the given automaton can carry mass. -/
  supported : ∀ a p q, ¬A.Tr p a q → trans a p q = 0

open Classical in
/-- The probability of accepting `w` from state `q` under a resolver of `A`: sum row `q`
of the ordered product of the letter matrices over the original accepting states. The
empty word uses the identity matrix. -/
noncomputable def Resolver.acceptProb {A : NA.FinAcc Q α} (R : Resolver A) (q : Q)
    (w : List α) : ℝ :=
  ∑ r ∈ A.accept.toFinset, (w.map R.trans).prod q r

/-- **Resolvability at a threshold.** A complete nondeterministic automaton with a single
initial state is $t$-resolvable, for $0<t≤1$, if one memoryless stochastic resolver accepts
every word of the original language from that state with probability at least $t$.

Source: [S. Paul, D. Purser, S. Schewe, Q. Tang, P. Totzke and D.-D. Yen, *Resolving
Nondeterminism by Chance* (CONCUR 2025, paper 32, §2 of arXiv:2504.10234v2)][paul2025resolving]
(not read; unverified). -/
def Resolvable (t : ℝ) : Prop :=
  A.Total ∧ t ∈ Set.Ioc (0 : ℝ) 1 ∧ ∃ q, A.start = {q} ∧
    ∃ R : Resolver A, ∀ w ∈ language A, t ≤ R.acceptProb q w

/-- A finite-state automaton is binary if each state has one or two successors on each
letter. This convention is defined here. -/
def Binary : Prop :=
  ∀ p a, (A.image p a).ncard = 1 ∨ (A.image p a).ncard = 2

open Classical in
/-- The uniform resolver of a complete finite-state automaton assigns equal probabilities
to all successors on each letter and zero to nonsuccessors. This convention is defined here. -/
noncomputable def uniform (h : A.Total) : Resolver A where
  trans a := Matrix.of fun p q =>
    if q ∈ A.image p a then ((A.image p a).ncard : ℝ)⁻¹ else 0
  stochastic a := by
    refine mem_rowStochastic_iff_sum.mpr ⟨fun p q => ?_, fun p => ?_⟩
    · simp only [Matrix.of_apply]
      split <;> positivity
    · have hpos : 0 < (A.image p a).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr (h.total p a)
      have he : Finset.univ.filter (fun q => q ∈ A.image p a) = (A.image p a).toFinset := by
        ext
        simp
      simp only [Matrix.of_apply]
      rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card',
        mul_inv_cancel₀ (by exact_mod_cast hpos.ne')]
  supported a p q hq := ite_eq_right (show q ∉ A.image p a from hq)

private lemma entry_zero {A : NA.FinAcc Q α} (R : Resolver A) (w : List α) (p q : Q)
    (h : ¬A.MTr p w q) : (w.map R.trans).prod p q = 0 := by
  induction w generalizing p with
  | nil =>
    have hne : p ≠ q := by rintro rfl; exact h .refl
    simp [hne]
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases e : A.Tr p a s
    · rw [ih s (fun hsq => h (.stepL e hsq)), mul_zero]
    · rw [R.supported a p s e, zero_mul]

/-- **Completion, uniform weights and support.** For a finite-state nondeterministic
automaton with initial state `q`, adding a rejecting sink makes it complete and preserves
its language and unique start up to the inclusion `some`. If the original automaton is
complete, the uniform weight on an allowed transition is the reciprocal of the number
of successors and hence is $1$ or $1/2$ in the binary case.

Every resolver gives transition and acceptance probabilities in $[0,1]$. A positive
entry of its word matrix requires an original path between the same states. Consequently
words outside the original language have acceptance probability zero. Derived here using
CSLib's rejecting-sink construction. -/
theorem uniform_resolver_and_support (q : Q) (hq : A.start = {q}) :
    (let B := NA.FinAcc.mk A.totalize (some '' A.accept)
     B.Total ∧ B.start = {some q} ∧ none ∉ B.accept ∧ language B = language A) ∧
    (∀ (h : A.Total) (p : Q) (a : α) (r : Q), A.Tr p a r →
      (uniform A h).trans a p r = ((A.image p a).ncard : ℝ)⁻¹ ∧
      (Binary A → (uniform A h).trans a p r = 1 ∨ (uniform A h).trans a p r = 1 / 2)) ∧
    ∀ R : Resolver A, (∀ a p r, R.trans a p r ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ w, R.acceptProb q w ∈ Set.Icc (0 : ℝ) 1 ∧
        (∀ p r, 0 < (w.map R.trans).prod p r → A.MTr p w r) ∧
        (w ∉ language A → R.acceptProb q w = 0) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro B
    refine ⟨?_, ?_, ?_, NA.FinAcc.totalize_language_eq⟩
    · change A.toLTS.totalize.Total
      infer_instance
    · change some '' A.start = _
      rw [hq, Set.image_singleton]
    · rintro ⟨_, _, h⟩
      cases h
  · intro h p a r hr
    have hw : (uniform A h).trans a p r = ((A.image p a).ncard : ℝ)⁻¹ :=
      ite_eq_left (show r ∈ A.image p a from hr)
    refine ⟨hw, fun hb => ?_⟩
    rcases hb p a with hcard | hcard <;> norm_num [hw, hcard]
  · intro R
    refine ⟨fun a _ _ => ⟨nonneg_of_mem_rowStochastic (R.stochastic a),
      le_one_of_mem_rowStochastic (R.stochastic a)⟩, fun w => ?_⟩
    have hw : (w.map R.trans).prod ∈ rowStochastic ℝ Q := by
      apply list_prod_mem
      intro M hM
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hM
      exact R.stochastic a
    refine ⟨⟨Finset.sum_nonneg fun _ _ => nonneg_of_mem_rowStochastic hw, ?_⟩, ?_, ?_⟩
    · unfold Resolver.acceptProb
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => nonneg_of_mem_rowStochastic hw)).trans_eq (sum_row_of_mem_rowStochastic hw q)
    · intro p r hpos
      exact of_not_not fun hn => hpos.ne' (entry_zero R w p r hn)
    · intro hreject
      refine Finset.sum_eq_zero fun r hr => entry_zero R w q r fun hrun => hreject ?_
      exact ⟨q, hq.symm ▸ Set.mem_singleton q, r, Set.mem_toFinset.mp hr, hrun⟩

end ResolverMass
