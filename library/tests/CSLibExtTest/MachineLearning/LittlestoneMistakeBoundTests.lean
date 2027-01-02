/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LittlestoneMistakeBound
import CSLibExt.MachineLearning.LittlestoneUnion
import Mathlib.Tactic

/-!
# Tests for the Littlestone dimension as the optimal mistake bound

* Version spaces: the empty one has dimension `-1`, below the dimension `0` of a single hypothesis,
  although `littlestoneDimension` is `0` for both; an infinite dimension stays infinite.
* The Standard Optimal Algorithm predicts the only consistent label whatever the rule for ties,
  prefers the label with the larger dimension to the one that the rule names, and follows the rule
  on a tie.
* The bounds: for every `k`, every learner errs in each of `k` rounds on some threshold on `[0, 1]`,
  so the optimal mistake bound is infinite; on a finite class `H` the algorithm makes `m` mistakes
  with `2 ^ m ≤ |H|`; the optimal mistake bound written out for realizable sequences.
* The VC dimension: all functions on `n` points have Littlestone dimension `n`, and CSLib's `vcDim`
  is at most the Littlestone dimension.
* An infinite Littlestone dimension does not give every learner an infinite sequence labelled by one
  hypothesis on which it makes infinitely many mistakes: on the thresholds on `ℕ` some learner makes
  finitely many mistakes on each such sequence.
-/

namespace CSLibExtTest.MachineLearning.LittlestoneMistakeBound

open Cslib.MachineLearning Cslib.MachineLearning.PACLearning Cslib.MachineLearning.Littlestone
  CSLibExt.MachineLearning.ThresholdsLittlestone
open scoped unitInterval

variable {X : Type*}

/-! ### Version spaces -/

private theorem littlestoneDimension_singleton (f : X → Bool) :
    littlestoneDimension ({f} : ConceptClass X Bool) = 0 := by
  simpa using littlestoneDimension_le_log_ncard (Set.finite_singleton f)

private theorem versionSpaceDimension_empty :
    versionSpaceDimension (∅ : ConceptClass X Bool) = ((-1 : ℤ) : WithTop ℤ) := by
  simp [versionSpaceDimension]

private theorem versionSpaceDimension_singleton (f : X → Bool) :
    versionSpaceDimension ({f} : ConceptClass X Bool) = ((0 : ℤ) : WithTop ℤ) := by
  simp [versionSpaceDimension, littlestoneDimension_singleton]

private theorem empty_lt_singleton (f : X → Bool) :
    versionSpaceDimension (∅ : ConceptClass X Bool) < versionSpaceDimension {f} := by
  rw [versionSpaceDimension_empty, versionSpaceDimension_singleton, WithTop.coe_lt_coe]
  norm_num

private theorem thresholds_unitInterval_nonempty :
    (thresholds (fun x : I => (x : ℝ)) (Set.Icc 0 1)).Nonempty :=
  ⟨_, 0, ⟨le_rfl, zero_le_one⟩, fun _ => rfl⟩

-- An infinite dimension stays infinite.
example : versionSpaceDimension (thresholds (fun x : I => (x : ℝ)) (Set.Icc 0 1)) = ⊤ := by
  simp [versionSpaceDimension, thresholds_unitInterval_nonempty.ne_empty,
    littlestoneDimension_thresholds_unitInterval]

/-! ### The Standard Optimal Algorithm -/

-- With one hypothesis, the algorithm predicts its label on every history that it labels, whatever
-- the rule for ties.
example (f : X → Bool) (tie : List (X × Bool) → X → Bool) (S : List (X × Bool))
    (hS : ∀ e ∈ S, f e.1 = e.2) (x : X) : standardOptimalAlgorithm {f} tie S x = f x := by
  have hV (r : Bool) : {h ∈ versionSpace {f} S | h x = r} = if f x = r then {f} else ∅ := by
    ext g
    split_ifs with h
    · exact ⟨fun hg => hg.1.1, by rintro rfl; exact ⟨⟨rfl, hS⟩, h⟩⟩
    · exact ⟨by rintro ⟨⟨rfl, -⟩, hg⟩; exact absurd hg h, fun hg => hg.elim⟩
  have hlt := empty_lt_singleton f
  cases hf : f x <;> simp [standardOptimalAlgorithm, hV, hf, hlt, hlt.not_gt]

-- On one point both labels leave one hypothesis: a tie, and the rule for ties decides.
example (tie : List (Unit × Bool) → Unit → Bool) :
    standardOptimalAlgorithm Set.univ tie [] () = tie [] () := by
  have hV (r : Bool) : {h ∈ versionSpace (Set.univ : ConceptClass Unit Bool) [] | h () = r} =
      {fun _ => r} := by
    ext g
    simpa [versionSpace] using ⟨fun h => funext fun _ => h, fun h => congrFun h ()⟩
  simp only [standardOptimalAlgorithm, hV, versionSpaceDimension_singleton, lt_self_iff_false,
    ite_false]

-- On two points, let `H` hold the three functions that are not `1` twice. The label `0` of the
-- first point leaves two hypotheses, of dimension one, and the label `1` leaves one, of dimension
-- zero. The algorithm predicts `0`, against a rule for ties that says `1`.
example : standardOptimalAlgorithm {h : Bool → Bool | ¬(h false = true ∧ h true = true)}
    (fun _ _ => true) [] false = false := by
  set H : ConceptClass Bool Bool := {h | ¬(h false = true ∧ h true = true)}
  have h₀ : HasMistakeTree {h ∈ versionSpace H [] | h false = false} 1 := by
    have key (b : Bool) :
        HasMistakeTree {h ∈ {h ∈ versionSpace H [] | h false = false} | h true = b} 0 :=
      hasMistakeTree_zero_iff.2
        ⟨fun x => x && b, ⟨⟨by simp [H], by simp⟩, by simp⟩, by simp⟩
    exact hasMistakeTree_succ_iff.2 ⟨true, false, true, Bool.false_ne_true, key _, key _⟩
  have h₁ : ¬HasMistakeTree {h ∈ versionSpace H [] | h false = true} 1 := by
    rw [hasMistakeTree_succ_iff]
    rintro ⟨r, y₀, y₁, hne, h, h'⟩
    obtain ⟨g, ⟨⟨hgH, -⟩, hg⟩, hgr⟩ := hasMistakeTree_zero_iff.1 h
    obtain ⟨g', ⟨⟨hgH', -⟩, hg'⟩, hgr'⟩ := hasMistakeTree_zero_iff.1 h'
    have hval : ∀ g ∈ H, g false = true → g r = !r := by
      intro g hgH hg
      cases r
      · exact hg
      · simpa [H, hg] using hgH
    exact hne (by rw [← hgr, ← hgr', hval g hgH hg, hval g' hgH' hg'])
  rw [hasMistakeTree_bool_iff, ← natCast_le_versionSpaceDimension_iff] at h₀ h₁
  have hlt := (not_le.1 h₁).trans_le h₀
  rw [standardOptimalAlgorithm, ite_eq_right hlt.not_gt, ite_eq_left hlt]

/-! ### The bounds -/

-- For every number `k` of rounds, every learner errs in each of them on some threshold on `[0, 1]`.
example (A : List (I × Bool) → I → Bool) (k : ℕ) :
    ∃ S : List (I × Bool), S.length = k ∧
      Realizable (thresholds (fun x : I => (x : ℝ)) (Set.Icc 0 1)) (fun t : Fin S.length => S[t]) ∧
        OnlineClassification.mistakes A S = k :=
  (littlestoneDimension_optimalMistakeBound thresholds_unitInterval_nonempty).1 k
    (by simp [littlestoneDimension_thresholds_unitInterval]) A

example : optimalMistakeBound (thresholds (fun x : I => (x : ℝ)) (Set.Icc 0 1)) = ⊤ := by
  rw [optimalMistakeBound_bool, littlestoneDimension_thresholds_unitInterval]

-- On a finite class the number `m` of mistakes of the algorithm satisfies `2 ^ m ≤ |H|`, the bound
-- of the halving algorithm.
example {H : ConceptClass X Bool} (hH : H.Finite) (tie : List (X × Bool) → X → Bool)
    {S : List (X × Bool)} (hS : Realizable H fun t : Fin S.length => S[t]) :
    2 ^ OnlineClassification.mistakes (standardOptimalAlgorithm H tie) S ≤ H.ncard := by
  have hle : OnlineClassification.mistakes (standardOptimalAlgorithm H tie) S ≤
      Nat.log 2 H.ncard := by
    exact_mod_cast (mistakes_standardOptimalAlgorithm_le tie hS).trans
      (littlestoneDimension_le_log_ncard hH)
  obtain ⟨h, hh, -⟩ := hS
  exact (Nat.pow_le_pow_right two_pos hle).trans
    (Nat.pow_log_le_self 2 ((Set.ncard_pos hH).2 ⟨h, hh⟩).ne')

-- The optimal mistake bound, written out for the mistakes of online binary classification and the
-- realizable sequences.
example (H : ConceptClass X Bool) :
    (⨅ A : List (X × Bool) → X → Bool, ⨆ (S : List (X × Bool))
      (_ : Realizable H fun t : Fin S.length => S[t]), (OnlineClassification.mistakes A S : ℕ∞)) =
        littlestoneDimension H := by
  rw [← optimalMistakeBound_bool]
  exact iInf_congr fun A => iSup_congr fun S =>
    iSup_congr_Prop (OnlineClassification.realizable_iff H S) fun _ => rfl

/-! ### The VC dimension -/

-- All functions on `n` points: the lower bound comes from the VC dimension, the upper bound from
-- the number of functions.
example (n : ℕ) : littlestoneDimension (Set.univ : ConceptClass (Fin n) Bool) = n := by
  classical
  refine le_antisymm ?_ (le_trans ?_ iSup_card_setShatters_le_littlestoneDimension)
  · simpa [Set.ncard_univ] using
      littlestoneDimension_le_log_ncard (Set.finite_univ (α := Fin n → Bool))
  · exact le_iSup₂_of_le Finset.univ
      (fun W _ => ⟨fun x => decide (x ∈ W), Set.mem_univ _, by ext; simp⟩) (by simp)

-- CSLib's `vcDim`, which is a natural number and is `0` when the shattered sizes are unbounded.
example (H : ConceptClass X Bool) : (vcDim H : ℕ∞) ≤ littlestoneDimension H := by
  by_cases hH : HasFiniteVCDim H
  · rw [vcDim, ENat.natCast_sSup hH]
    refine iSup₂_le ?_
    rintro _ ⟨W, rfl, hW⟩
    exact le_trans (le_iSup₂_of_le W hW le_rfl) iSup_card_setShatters_le_littlestoneDimension
  · rw [vcDim, csSup_of_not_bddAbove hH]
    simp

/-! ### One infinite sequence -/

-- The learner that predicts by a threshold, first `m` and then raised above each point labelled 1,
-- makes at most `M - m` mistakes on the examples labelled by the threshold `M`, if `m ≤ M`.
private theorem mistakes_raise_add_le {M : ℕ} (S : List (ℕ × Bool)) {m : ℕ} (hm : m ≤ M)
    (hS : ∀ e ∈ S, decide (e.1 < M) = e.2) :
    OnlineClassification.mistakes
      (fun s x => decide (x < s.foldl (fun n e => if e.2 then max n (e.1 + 1) else n) m)) S + m ≤
        M := by
  induction S generalizing m with
  | nil => simpa using hm
  | cons e S ih =>
    obtain ⟨z, b⟩ := e
    obtain ⟨hz, hS'⟩ := List.forall_mem_cons.1 hS
    rw [OnlineClassification.mistakes_cons]
    simp only [List.foldl_nil, List.foldl_cons]
    cases b with
    | false =>
      have hz : ¬z < M := of_decide_eq_false hz
      have := ih hm hS'
      simpa [show ¬z < m by omega] using this
    | true =>
      have hz : z < M := of_decide_eq_true hz
      have := ih (m := max m (z + 1)) (by omega) hS'
      simp only [ite_true] at this ⊢
      split_ifs with h
      · have := of_decide_eq_true h
        omega
      · have := mt decide_eq_true h
        omega

-- The thresholds on `ℕ` have infinite Littlestone dimension. Yet some learner has, on every
-- infinite sequence `x` labelled by one threshold `h`, a bound `M` for its mistakes on prefixes.
example : littlestoneDimension (thresholds (fun x : ℕ => (x : ℝ)) Set.univ) = ⊤ ∧
    ∃ A : List (ℕ × Bool) → ℕ → Bool, ∀ h ∈ thresholds (fun x : ℕ => (x : ℝ)) Set.univ,
      ∀ x : ℕ → ℕ, ∃ M : ℕ, ∀ T : ℕ,
        OnlineClassification.mistakes A ((List.range T).map fun t => (x t, h (x t))) ≤ M := by
  constructor
  · refine ENat.eq_top_iff_forall_ge.2 fun d => le_sSup ⟨d, rfl, ?_⟩
    exact hasLittlestoneTree_of_thresholds d (fun k => k) fun j _ =>
      ⟨_, ⟨j, Set.mem_univ _, fun _ => rfl⟩, fun k => by simp⟩
  · refine ⟨fun s x => decide (x < s.foldl (fun n e => if e.2 then max n (e.1 + 1) else n) 0), ?_⟩
    rintro h ⟨a, -, ha⟩ x
    refine ⟨⌈a⌉₊, fun T => mistakes_raise_add_le _ (Nat.zero_le _) fun e he => ?_⟩
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 he
    rw [ha, decide_eq_decide]
    exact Nat.lt_ceil

end CSLibExtTest.MachineLearning.LittlestoneMistakeBound
