/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LemkeHowson

import MathlibExt.Analysis.Convex.StdSimplexWeights

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.ProdSigma

/-! # Support enumeration for bimatrix games

Let `A B : Fin m → Fin n → ℚ` be the payoff matrices of a bimatrix game; both players maximize.
For `I ⊆ Fin m` and `J ⊆ Fin n` the support system `S(I, J)` (`SupportSystem`) has unknowns
`x, y, u, v`: `x` and `y` are nonnegative, sum to `1` and vanish outside `I` and `J` (zeros inside
`I` and `J` are allowed), `(Ay)ᵢ = u` for `i ∈ I` and `(Ay)ᵢ ≤ u` for all `i`, and
`(Bᵀx)ⱼ = v` for `j ∈ J` and `(Bᵀx)ⱼ ≤ v` for all `j`. The levels `u, v` are free signed values;
no positivity or nondegeneracy is assumed.

**Oracle model.** A query is the support system of `(A, B)` at `(I, J)`, given as `(A, B, I, J)`.
An oracle (`SupportOracle`) is a Lean function, hence total and terminating; it answers `some w`
with a rational witness `w = (x, y, u, v)` or `none`. Its laws at `(A, B)` (`SupportOracle.Lawful`)
are hypotheses of the theorems: a returned witness solves the rational system, and `none` excludes
every real solution. `supportEnumeration` returns the witness of the first pair reported
feasible, in the fixed order of `supportPairs`. Informally, `List.findSome?` stops at that first
pair, so at most `(2 ^ m - 1) * (2 ^ n - 1)` pairs — the count in `length_supportPairs` — are
examined; no declaration counts oracle calls. Matching pennies is evaluated with a fixture oracle
proved lawful at matching pennies, on every support pair.

## Clause map

* S1, support systems and best responses: `SupportSystem`, `instDecidableSupportSystem`,
  `realMatrix`, `SupportSystem.ratCast`, `SupportSystem.exists_isBimatrixNash`,
  `SupportSystem.bilinPayoff_eq_rowLevel`, `SupportSystem.bilinPayoff_eq_colLevel`,
  `isBimatrixNash_iff_exists_supportSystem`.
* S2, oracle model: `SupportWitness`, `SupportOracle`, `SupportOracle.Lawful`.
* S3, procedure and pair count: `supports`, `supportPairs`, `mem_supportPairs`,
  `nodup_supportPairs`, `length_supportPairs`, `supportEnumeration`,
  `supportEnumeration_first_feasible`.
* S4, soundness and completeness: `supportEnumeration_sound`, `isSome_of_isBimatrixNash`,
  `isSome_supportEnumeration_iff`.
* S5, matching pennies: `matchingPenniesA`, `matchingPenniesB`, `matchingPenniesOracle`,
  `matchingPenniesOracle_lawful`, `supportEnumeration_matchingPennies`.

## References

* R. Savani and B. von Stengel, *Hard-to-solve bimatrix games*, Econometrica 74 (2006), 397–429,
  Section 1 (support enumeration) and Lemma 1 (best responses are characterized by supports).
  Savani and von Stengel, Section 1, credit support enumeration to Dickhaut and Kaplan (1991),
  Porter, Nudelman and Shoham (2004), and Bárány, Vempala and Vetta (2005).
* J. Nash, *Non-cooperative games*, Ann. of Math. 54 (1951), 286-295, for the best-response
  condition.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SupportEnumeration

open Convexity LemkeHowsonWanted

section System

variable {K M N : Type*} [Semiring K] [LE K] [Fintype M] [Fintype N]

/-- **Support system** `S(I, J)` of the bimatrix game `(A, B)`: `x` and `y` are probability
vectors vanishing outside `I` and `J`, every row in `I` earns the level `u` against `y` and no
row earns more, and every column in `J` earns the level `v` against `x` and no column earns
more. -/
def SupportSystem (A B : M → N → K) (I : Finset M) (J : Finset N) (x : M → K) (y : N → K)
    (u v : K) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ (∀ i ∉ I, x i = 0) ∧
    (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 ∧ (∀ j ∉ J, y j = 0) ∧
    (∀ i ∈ I, ∑ j, A i j * y j = u) ∧ (∀ i, ∑ j, A i j * y j ≤ u) ∧
    (∀ j ∈ J, ∑ i, x i * B i j = v) ∧ ∀ j, ∑ i, x i * B i j ≤ v

/-- **Decidability of a support system.** With finite row and column types, decidable equality
on the indices and scalars, and decidable scalar inequalities, feasibility of the given weights
and levels is decidable. -/
instance instDecidableSupportSystem [DecidableEq M] [DecidableEq N] [DecidableEq K] [DecidableLE K]
    (A B : M → N → K)
    (I : Finset M) (J : Finset N) (x : M → K) (y : N → K) (u v : K) :
    Decidable (SupportSystem A B I J x y u v) := by
  unfold SupportSystem
  infer_instance

end System

variable {M N : Type*} [Fintype M] [Fintype N]

/-- The real payoff matrix with the entries of the rational matrix `A`. -/
def realMatrix (A : M → N → ℚ) : M → N → ℝ := fun i j => (A i j : ℝ)

/-- A rational solution of a support system is a real solution of the cast system. -/
theorem SupportSystem.ratCast {A B : M → N → ℚ} {I : Finset M} {J : Finset N} {x : M → ℚ}
    {y : N → ℚ} {u v : ℚ} (h : SupportSystem A B I J x y u v) :
    SupportSystem (realMatrix A) (realMatrix B) I J (fun i => (x i : ℝ)) (fun j => (y j : ℝ))
      (u : ℝ) (v : ℝ) := by
  unfold SupportSystem at h ⊢
  simp only [realMatrix]
  exact_mod_cast h

/-- A mixed pair whose weights solve the support system of some sets `I` and `J` at some levels
`u` and `v` is a Nash equilibrium. -/
private theorem SupportSystem.isBimatrixNash {A B : M → N → ℝ} {I : Finset M} {J : Finset N}
    {σ : StdSimplex ℝ M} {τ : StdSimplex ℝ N} {u v : ℝ}
    (h : SupportSystem A B I J σ.weights τ.weights u v) : IsBimatrixNash A B σ τ := by
  obtain ⟨-, -, hxI, -, -, hyJ, hAu, hAle, hBv, hBle⟩ := h
  refine (isBimatrixNash_iff A B σ τ).mpr ⟨fun i hi => ?_, fun j hj => ?_⟩
  · simpa [bestResponses₁, hAu i (by_contra fun hc => hi (hxI i hc))] using hAle
  · simpa [bestResponses₂, hBv j (by_contra fun hc => hj (hyJ j hc))] using hBle

/-- **Soundness of support systems.** The weights of a real solution of any support system form a
Nash equilibrium. -/
theorem SupportSystem.exists_isBimatrixNash {A B : M → N → ℝ} {I : Finset M} {J : Finset N}
    {x : M → ℝ} {y : N → ℝ} {u v : ℝ} (h : SupportSystem A B I J x y u v) :
    ∃ (σ : StdSimplex ℝ M) (τ : StdSimplex ℝ N), ⇑σ.weights = x ∧ ⇑τ.weights = y ∧
      IsBimatrixNash A B σ τ := by
  have hσ := funext (StdSimplex.ofWeights_weights x h.1 h.2.1)
  have hτ := funext (StdSimplex.ofWeights_weights y h.2.2.2.1 h.2.2.2.2.1)
  refine ⟨_, _, hσ, hτ, SupportSystem.isBimatrixNash (I := I) (J := J) (u := u) (v := v) ?_⟩
  rwa [hσ, hτ]

/-- **The row level is the row player's expected payoff.** If the weights of `σ` and `τ` solve
a support system with levels `u` and `v`, then `σᵀAτ = u`. -/
theorem SupportSystem.bilinPayoff_eq_rowLevel {A B : M → N → ℝ} {I : Finset M} {J : Finset N}
    {σ : StdSimplex ℝ M} {τ : StdSimplex ℝ N} {u v : ℝ}
    (h : SupportSystem A B I J σ.weights τ.weights u v) : bilinPayoff A σ τ = u := by
  obtain ⟨i, hi⟩ := σ.support_weights_nonempty
  have hi := Finsupp.mem_support_iff.mp hi
  rw [← h.isBimatrixNash.row_payoff_eq_bilinPayoff hi]
  obtain ⟨-, -, hxI, -, -, -, hAu, -, -, -⟩ := h
  exact hAu i (by_contra fun hc => hi (hxI i hc))

/-- **The column level is the column player's expected payoff.** If the weights of `σ` and `τ`
solve a support system with levels `u` and `v`, then `σᵀBτ = v`. -/
theorem SupportSystem.bilinPayoff_eq_colLevel {A B : M → N → ℝ} {I : Finset M} {J : Finset N}
    {σ : StdSimplex ℝ M} {τ : StdSimplex ℝ N} {u v : ℝ}
    (h : SupportSystem A B I J σ.weights τ.weights u v) : bilinPayoff B σ τ = v := by
  obtain ⟨j, hj⟩ := τ.support_weights_nonempty
  have hj := Finsupp.mem_support_iff.mp hj
  rw [← h.isBimatrixNash.col_payoff_eq_bilinPayoff hj]
  obtain ⟨-, -, -, -, -, hyJ, -, -, hBv, -⟩ := h
  exact hBv j (by_contra fun hc => hj (hyJ j hc))

/-- **Best-response condition as a support system** (Savani and von Stengel, Lemma 1, after
Nash 1951). A mixed pair is a Nash equilibrium iff, for some levels `u` and `v`, it solves
the support system of its own supports. -/
theorem isBimatrixNash_iff_exists_supportSystem (A B : M → N → ℝ) (σ : StdSimplex ℝ M)
    (τ : StdSimplex ℝ N) :
    IsBimatrixNash A B σ τ ↔
      ∃ u v, SupportSystem A B σ.weights.support τ.weights.support σ.weights τ.weights u v := by
  classical
  refine ⟨fun h => ⟨bilinPayoff A σ τ, bilinPayoff B σ τ, σ.weights_nonneg, σ.total_of_fintype,
    fun i => Finsupp.notMem_support_iff.mp, τ.weights_nonneg, τ.total_of_fintype,
    fun j => Finsupp.notMem_support_iff.mp,
    fun i hi => h.row_payoff_eq_bilinPayoff (Finsupp.mem_support_iff.mp hi), fun i => ?_,
    fun j hj => h.col_payoff_eq_bilinPayoff (Finsupp.mem_support_iff.mp hj), fun j => ?_⟩,
    fun ⟨u, v, h⟩ => h.isBimatrixNash⟩
  · simpa [bilinPayoff_eq_left, Finsupp.single_apply, ite_mul] using h.1 (.single i)
  · simpa [bilinPayoff_eq_right, Finsupp.single_apply, ite_mul] using h.2 (.single j)

variable {m n : ℕ}

/-- The nonempty subsets of `Fin m`, in the order of `List.sublists (List.finRange m)`. -/
def supports (m : ℕ) : List (Finset (Fin m)) :=
  ((List.finRange m).sublists.filter fun l => !l.isEmpty).map List.toFinset

/-- The pairs `(I, J)` of nonempty supports in a fixed order: `I` in the order of `supports m`
and, for each `I`, `J` in the order of `supports n`. -/
def supportPairs (m n : ℕ) : List (Finset (Fin m) × Finset (Fin n)) :=
  supports m ×ˢ supports n

/-- Helper: the enumerated supports are exactly the nonempty finsets. -/
private theorem mem_supports {m : ℕ} {I : Finset (Fin m)} :
    I ∈ supports m ↔ I.Nonempty := by
  constructor
  · intro h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
    simpa [List.toFinset_nonempty_iff] using (List.mem_filter.1 hl).2
  · rintro ⟨i, hi⟩
    exact List.mem_map.2 ⟨(List.finRange m).filter (· ∈ I), List.mem_filter.2
      ⟨List.mem_sublists.2 List.filter_sublist, by simpa using ⟨i, hi⟩⟩, by ext; simp⟩

/-- Every pair of nonempty supports, of any cardinalities, is enumerated. -/
theorem mem_supportPairs {p : Finset (Fin m) × Finset (Fin n)} :
    p ∈ supportPairs m n ↔ p.1.Nonempty ∧ p.2.Nonempty := by
  obtain ⟨I, J⟩ := p
  rw [supportPairs, List.mem_product]
  exact ⟨fun h => ⟨mem_supports.mp h.1, mem_supports.mp h.2⟩,
    fun h => ⟨mem_supports.mpr h.1, mem_supports.mpr h.2⟩⟩

/-- Helper: no support is enumerated twice. -/
private theorem nodup_supports {m : ℕ} : (supports m).Nodup := by
  rw [supports]
  refine List.Nodup.map_on ?_ ?_
  · intro l₁ hl₁ l₂ hl₂ heq
    rw [List.mem_filter] at hl₁ hl₂
    have hsub1 : l₁.Sublist (List.finRange m) := List.mem_sublists.mp hl₁.1
    have hsub2 : l₂.Sublist (List.finRange m) := List.mem_sublists.mp hl₂.1
    have hL : (List.finRange m).Nodup := List.nodup_finRange m
    exact (hL.perm_iff_eq_of_sublist hsub1 hsub2).mp
      (List.perm_of_nodup_nodup_toFinset_eq (hsub1.nodup hL) (hsub2.nodup hL) heq)
  · exact List.Nodup.filter _ (List.nodup_sublists.mpr (List.nodup_finRange m))

/-- No pair is enumerated twice. -/
theorem nodup_supportPairs : (supportPairs m n).Nodup := by
  rw [supportPairs]
  exact nodup_supports.product nodup_supports

/-- Helper: there are `2 ^ m - 1` nonempty supports. -/
private theorem length_supports {m : ℕ} : (supports m).length = 2 ^ m - 1 := by
  have hmem : [] ∈ (List.finRange m).sublists :=
    List.mem_sublists.mpr (List.nil_sublist _)
  have hnod : (List.finRange m).sublists.Nodup :=
    List.nodup_sublists.mpr (List.nodup_finRange m)
  simpa only [supports, List.length_map, hnod.erase_eq_filter, bne, List.beq_nil_eq,
    List.length_sublists, List.length_finRange] using List.length_erase_of_mem hmem

/-- There are exactly `(2 ^ m - 1) * (2 ^ n - 1)` pairs of nonempty supports. -/
theorem length_supportPairs : (supportPairs m n).length = (2 ^ m - 1) * (2 ^ n - 1) := by
  rw [supportPairs, List.length_product, length_supports, length_supports]

/-- A rational witness `(x, y, u, v)` for a support system of an `m × n` game. -/
structure SupportWitness (m n : ℕ) where
  /-- The weights of the row player. -/
  x : Fin m → ℚ
  /-- The weights of the column player. -/
  y : Fin n → ℚ
  /-- The payoff level of the row player. -/
  u : ℚ
  /-- The payoff level of the column player. -/
  v : ℚ
deriving DecidableEq

/-- An oracle for the support systems of `m × n` rational bimatrix games: on the query
`(A, B, I, J)` it answers `some w` with a rational witness, or `none`. -/
abbrev SupportOracle (m n : ℕ) : Type :=
  (Fin m → Fin n → ℚ) → (Fin m → Fin n → ℚ) → Finset (Fin m) → Finset (Fin n) →
    Option (SupportWitness m n)

/-- **Laws of an exact oracle at the game `(A, B)`**, for every query `(I, J)`. -/
structure SupportOracle.Lawful (O : SupportOracle m n) (A B : Fin m → Fin n → ℚ) : Prop where
  /-- A returned rational witness solves the queried rational system. -/
  sound : ∀ I J w, O A B I J = some w → SupportSystem A B I J w.x w.y w.u w.v
  /-- The answer `none` excludes every real solution of the queried system. -/
  infeasible : ∀ I J, O A B I J = none →
    ∀ x y u v, ¬ SupportSystem (realMatrix A) (realMatrix B) I J x y u v

/-- **Support enumeration.** Ask `O` about the support systems of `(A, B)` for the pairs of
`supportPairs m n` in order, and return the witness for the first pair reported feasible. -/
def supportEnumeration (O : SupportOracle m n) (A B : Fin m → Fin n → ℚ) :
    Option (SupportWitness m n) :=
  (supportPairs m n).findSome? fun p => O A B p.1 p.2

/-- **First feasible pair.** Under the oracle laws, a returned witness is the oracle's answer for
some enumerated pair, and the support system of every earlier pair has no real solution. -/
theorem supportEnumeration_first_feasible {O : SupportOracle m n} {A B : Fin m → Fin n → ℚ}
    (hO : O.Lawful A B) {w : SupportWitness m n} (hw : supportEnumeration O A B = some w) :
    ∃ l₁ p l₂, supportPairs m n = l₁ ++ p :: l₂ ∧ O A B p.1 p.2 = some w ∧
      ∀ q ∈ l₁, ∀ x y u v, ¬ SupportSystem (realMatrix A) (realMatrix B) q.1 q.2 x y u v := by
  rw [supportEnumeration, List.findSome?_eq_some_iff] at hw
  obtain ⟨l₁, p, l₂, hsplit, hsome, hnone⟩ := hw
  exact ⟨l₁, p, l₂, hsplit, hsome,
    fun q hq x y u v => hO.infeasible q.1 q.2 (hnone q hq) x y u v⟩

/-- **Soundness.** Under the oracle laws, a returned witness has weights that form a Nash
equilibrium of the real game. -/
theorem supportEnumeration_sound {O : SupportOracle m n} {A B : Fin m → Fin n → ℚ}
    (hO : O.Lawful A B) {w : SupportWitness m n} (hw : supportEnumeration O A B = some w) :
    ∃ (σ : StdSimplex ℝ (Fin m)) (τ : StdSimplex ℝ (Fin n)),
      (⇑σ.weights = fun i => (w.x i : ℝ)) ∧ (⇑τ.weights = fun j => (w.y j : ℝ)) ∧
        IsBimatrixNash (realMatrix A) (realMatrix B) σ τ := by
  rw [supportEnumeration, List.findSome?_eq_some_iff] at hw
  obtain ⟨_, p, _, _, hsome, _⟩ := hw
  exact SupportSystem.exists_isBimatrixNash (hO.sound p.1 p.2 w hsome).ratCast

/-- **Completeness at the equilibrium supports.** Under the oracle laws, the supports of every
Nash equilibrium form an enumerated pair whose system the oracle reports feasible. -/
theorem isSome_of_isBimatrixNash {O : SupportOracle m n} {A B : Fin m → Fin n → ℚ}
    (hO : O.Lawful A B) {σ : StdSimplex ℝ (Fin m)} {τ : StdSimplex ℝ (Fin n)}
    (h : IsBimatrixNash (realMatrix A) (realMatrix B) σ τ) :
    (σ.weights.support, τ.weights.support) ∈ supportPairs m n ∧
      (O A B σ.weights.support τ.weights.support).isSome := by
  constructor
  · rw [mem_supportPairs]
    exact ⟨σ.support_weights_nonempty, τ.support_weights_nonempty⟩
  · by_contra hc
    rw [Option.not_isSome_iff_eq_none] at hc
    obtain ⟨u, v, hsys⟩ := (isBimatrixNash_iff_exists_supportSystem _ _ σ τ).mp h
    exact hO.infeasible _ _ hc _ _ _ _ hsys

/-- **Correctness.** Under the oracle laws, support enumeration returns a witness iff the real
game has a Nash equilibrium. -/
theorem isSome_supportEnumeration_iff {O : SupportOracle m n} {A B : Fin m → Fin n → ℚ}
    (hO : O.Lawful A B) :
    (supportEnumeration O A B).isSome ↔
      ∃ (σ : StdSimplex ℝ (Fin m)) (τ : StdSimplex ℝ (Fin n)),
        IsBimatrixNash (realMatrix A) (realMatrix B) σ τ := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨σ, τ, -, -, hNash⟩ := supportEnumeration_sound hO hw
    exact ⟨σ, τ, hNash⟩
  · rintro ⟨σ, τ, hNash⟩
    exact List.findSome?_isSome_iff.2 ⟨_, isSome_of_isBimatrixNash hO hNash⟩

/-! ### Matching pennies -/

/-- Matching pennies: the row player wins `1` when the coins match and loses `1` otherwise. -/
def matchingPenniesA : Fin 2 → Fin 2 → ℚ := ![![1, -1], ![-1, 1]]

/-- The payoffs of the column player in matching pennies, `B = -A`. -/
def matchingPenniesB : Fin 2 → Fin 2 → ℚ := fun i j => -matchingPenniesA i j

/-- Fixture oracle for matching pennies: the uniform witness for the query `(univ, univ)` and
`none` for every other query. It is proved lawful at matching pennies. -/
def matchingPenniesOracle : SupportOracle 2 2 := fun _ _ I J =>
  if I = Finset.univ ∧ J = Finset.univ then some ⟨![1 / 2, 1 / 2], ![1 / 2, 1 / 2], 0, 0⟩
  else none

/-- Helper: every real solution of a matching-pennies support system has full supports. -/
private theorem matchingPennies_forces_univ {I : Finset (Fin 2)} {J : Finset (Fin 2)}
    {x y : Fin 2 → ℝ} {u v : ℝ}
    (h : SupportSystem (realMatrix matchingPenniesA) (realMatrix matchingPenniesB) I J x y
      u v) :
    I = Finset.univ ∧ J = Finset.univ := by
  obtain ⟨-, hx1, hxI, -, hy1, hyJ, hAu, hAle, hBv, hBle⟩ := h
  have hA (i : Fin 2) : x i * (∑ j, realMatrix matchingPenniesA i j * y j - u) = 0 := by
    by_cases hi : i ∈ I
    · rw [hAu i hi, sub_self, mul_zero]
    · rw [hxI i hi, zero_mul]
  have hB (j : Fin 2) : y j * (∑ i, x i * realMatrix matchingPenniesB i j - v) = 0 := by
    by_cases hj : j ∈ J
    · rw [hBv j hj, sub_self, mul_zero]
    · rw [hyJ j hj, zero_mul]
  simp only [realMatrix, matchingPenniesA, matchingPenniesB, Fin.sum_univ_two, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hx1 hy1 hA hB hAle hBle
  push_cast at hA hB hAle hBle
  obtain ⟨hA0, hA1⟩ := hAle
  obtain ⟨hB0, hB1⟩ := hBle
  -- The game is zero-sum, so the levels add up to zero; both are nonnegative, hence both vanish.
  have huv : u + v = 0 := by linear_combination -hA.1 - hA.2 - hB.1 - hB.2 - u * hx1 - v * hy1
  have hx : ∀ i, x i ≠ 0 := Fin.forall_fin_two.2 ⟨fun _ => by linarith, fun _ => by linarith⟩
  have hy : ∀ j, y j ≠ 0 := Fin.forall_fin_two.2 ⟨fun _ => by linarith, fun _ => by linarith⟩
  exact ⟨Finset.eq_univ_of_forall fun i => by_contra fun hi => hx i (hxI i hi),
    Finset.eq_univ_of_forall fun j => by_contra fun hj => hy j (hyJ j hj)⟩

/-- The fixture oracle satisfies both laws on every query about matching pennies. -/
theorem matchingPenniesOracle_lawful :
    matchingPenniesOracle.Lawful matchingPenniesA matchingPenniesB := by
  refine ⟨fun I J w h => ?_, fun I J hnone x y u v hsys => ?_⟩
  · unfold matchingPenniesOracle at h
    split_ifs at h with hc
    obtain ⟨rfl, rfl⟩ := hc
    cases h
    decide +kernel
  · simp [matchingPenniesOracle, matchingPennies_forces_univ hsys] at hnone

/-- Evaluated return of `matchingPenniesOracle` on matching pennies: `x = y = (1/2, 1/2)`
with levels `u = v = 0`. -/
theorem supportEnumeration_matchingPennies :
    supportEnumeration matchingPenniesOracle matchingPenniesA matchingPenniesB =
      some ⟨![1 / 2, 1 / 2], ![1 / 2, 1 / 2], 0, 0⟩ := by
  decide +kernel

end MathlibExt.GameTheory.SupportEnumeration
