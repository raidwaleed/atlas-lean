/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The 290 theorem

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.NumberTheory.TwoNinetyTheorem` — two_ninety_theorem (manifest
`manifests/problems/two_ninety_theorem.toml`, rev 1, submitter
Bolton Bailey/Project Numina, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the
`MathlibExt.NumberTheory.TwoNinetyTheoremWanted` namespace. Mathematical
statements are unchanged. Source: M. Bhargava, J. Hanke, Universal
quadratic forms and the 290-theorem, preprint (2011). See also
https://en.wikipedia.org/wiki/15_and_290_theorems

Later change (ATLAS, 2026): `two_ninety_theorem` was proved and moved from
`WantedExt/NumberTheory/TwoNinetyTheoremWanted.lean` to this `MathlibExt` module, together with
the definitions its statement uses, with unchanged names, statements and docstrings; the import
of `Batteries.Util.ProofWanted` was dropped.

The rest of this file is new ATLAS work, not adapted from lean-eval: the proof of
`two_ninety_theorem`, the private lemmas it uses, and the proof map, chapters and references of
the module documentation.
-/
module

import MathlibExt.NumberTheory.QuadraticForms.Internal.Escalation
import MathlibExt.NumberTheory.QuadraticForms.Internal.CanonicalCoverage
public import Mathlib

@[expose] public section

namespace MathlibExt.NumberTheory.TwoNinetyTheoremWanted
namespace NumberTheory.TwoNinety

-- The full names of the declarations moved here from the wanted module repeat
-- `NumberTheory`; they keep the names that the graph's pages link.
set_option linter.dupNamespace false

/-!
# The 290 theorem

A positive-definite integral quadratic form represents every positive integer
as soon as it represents the 29 critical numbers
`1, 2, 3, 5, 6, 7, 10, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30, 31, 34, 35,
37, 42, 58, 93, 110, 145, 203, 290`.

See <https://en.wikipedia.org/wiki/15_and_290_theorems>.

## Proof map

The given matrix is real, symmetric and positive definite; its quadratic form takes
integer values on integer vectors. Write the requested positive integer as `a² m` with
`m` squarefree. A vector for `m` scales to one for `a² m`. For a critical `m` the
hypothesis already gives the vector. For the others the proof has two parts.

* **From local conditions to an integral representation (A, 1–5).** Four integral vectors in the
  given form, chosen using only critical norms, reduce the question to a row of a finite table: an
  extension of one of 35 listed ternary matrices `T` by a fourth vector. Such a row represents `m`
  if some value `w` of the fourth coordinate makes the signed residual negative and passes the
  local, mark and neighbour tests. This part has its own map, at the top of its first file,
  `QuadraticForms/Internal/MarkedTernary.lean`.
* **A successful `w` for every target (6–9).** The sieve proves that there is always a way to
  choose the coordinate for a squarefree `m` outside the exceptions, or supplies a vector
  outright. It covers all 9,165 rows: 21 stages need no neighbour, four use only odd primes, and
  ten also allow moves at two. The finite checks cover unbounded targets by joining finite
  intervals to periodic sets, not by extrapolating from small examples.

The chapters below use the notation of chapter A there: `d = det T`, `D` for the bordered
determinant, and `g = D w² - 2dm` for the signed residual at `w`, which has to be negative. The
other tests at `w` ask for local solutions at the primes dividing `d`, for the uniqueness of the
mark, a residue modulo `d`, and for a move back to `T` where the stage has neighbours.

## The theorem

Read `Internal.squarefree_test` for the join. `Internal.find_extension` checks the small norms
and all stage tests against `criticalNumbers`, and supplies the extension and its realisation in
the given form. `Keys.select` selects a row with the same key. The proof checks that every
`Sieve.exceptions` entry is critical, applies `Sieve.canonical` to the row, then uses
`Extension.sameKey.represents` and the realisation in that order. `two_ninety_theorem` performs
the scaling.

Chapter paths are relative to `library/MathlibExt/NumberTheory/QuadraticForms/Internal/`. Names of
declarations there and the lists `Needed for` are to be read as in the map of the first part. The
two names that begin with `Internal` are in this file.

- Main statement: `two_ninety_theorem`
- Files: `TwoNinetyTheorem.lean`

## 6. Checking local conditions and settling the 21 singleton stages

For each table, `LocalBlock.valid_of_mem` certifies the prime list, orbit grid, local
solution tables and changes of variables. A set bit for `m` in the local mask of a
matching row at `w` gives both integral local solutions at all primes dividing `d` and
orbit uniqueness (`LocalBlock.local_sound`). The tables reuse lifting tests under
translations and unit scalings. For `d = 2p` with `p` an odd prime and `p ∤ D w`,
`Dyadic.prime_unit` gives both conclusions from the dyadic seeds and a spanning,
separating scalar grid. This shortcut is used only where separately certified.

The coverage problem here and in chapters 7–9 concerns squarefree targets outside
`Sieve.exceptions`. For the 3,173 singleton rows, `ShortData.sound` combines explicit
vectors below 1,024 with local hits where `g < 0`. From 1,024 on, all trial coordinates
meet the sign condition and a periodic union of local masks suffices. The empty rule
needs no auxiliary test. `Sieve.reduce_to_neighbours` applies `singleton_represents` and
leaves exactly the 14 blocks in `withNeighbours` to chapters 7–9.

- Main statements: `Sieve.reduce_to_neighbours`, `LocalBlock.valid_of_mem`,
  `LocalBlock.local_sound`, `Dyadic.prime_unit`, `Sieve.exceptions`
- Files: `NeighbourReduction.lean`, `LocalBlock.lean`, `LocalBlocks.lean`,
  `LocalTranslation.lean`, `LocalTable.lean`, `LocalPeriod.lean`, `LocalShear.lean`,
  `LocalProfile.lean`, `LocalResidues.lean`, `ProfilesA.lean`, `ProfilesB.lean`,
  `PrimeUnit.lean`, `TransferMask.lean`, `TargetMasks.lean`, `ShortCoverage.lean`,
  `ShortRowsLocal.lean`
- Needed for: 7, 8, 9, the theorem

## 7. The four odd-only stages and the divisibility split

For stages 16, 20, 26 and 27 (1,059 rows), `OddStages` joins two checks. Through 5,000,
`InitialData.sound` combines explicit vectors with trials satisfying the sign, local
and transfer tests. Above 5,000, a nonzero rule code selects `RangeData.sound`: check
any intervening finite interval, then cover pairs of local and auxiliary residues by
rectangles, one per trial. No independence of the periods is needed.

The remaining rows of stage 20 use `DivisorRows20`. Split according to which selected
primes divide `m`. In a branch with factor `f ∣ m`, taking `w` a multiple of `f` makes
`f ∣ g`, so every positive slot dividing `f` passes with square zero and can be left out of
the test. Negative slots stay in it, because a negative slot fails if it divides `g`. Check
the finite interval in the quotient and the periodic tail. `parts_cover` ensures no target is
lost; 8 uses the same split. The odd-only plans in 5 turn this coverage into representations.

- Main statements: `Sieve.ordinary16`, `Sieve.ordinary20`, `Sieve.ordinary26`,
  `Sieve.ordinary27`, `parts_cover`
- Files: `OddStages.lean`, `InitialInterval.lean`, `TransferStrip.lean`, `InitialRows16.lean`,
  `InitialRows20.lean`, `InitialRows26.lean`, `InitialRows27.lean`, `TailRectangles.lean`,
  `ClearTail.lean`, `RangeCoverage.lean`, `JoinRanges.lean`, `RangeRows16.lean`,
  `RangeRows20.lean`, `RangeRows26.lean`, `RangeRows27.lean`, `DivisorSplit.lean`,
  `AffineTransfer.lean`, `PullMask.lean`, `MultipleSegment.lean`, `SegmentCoverage.lean`,
  `BranchCoverage.lean`, `DivisorSchedule.lean`, `DivisorInterval.lean`, `DivisorRows20.lean`
- Needed for: 8, 9

## 8. How to check a mixed plan for every target

Take a valid block with positive definite `T`, even `d`, a proved plan and a justified
shortcut (or none); together these are `Ready`. A shortcut uses `Dyadic.prime_unit` from 6
instead of the local tables, and `shortcut_of_scalar` justifies it. `Early.sound` then covers
squarefree non-exceptions through 5,000 given a passing initial check. As in 7, explicit
vectors can fill gaps between successful trials.

For fixed `w`, `m` modulo four determines `g` modulo sixteen since `d` is even. Thus above
5,000 we can fix the test at two by treating residues 1, 2 and 3 separately; in this split
squarefreeness serves only to exclude residue zero. The local conditions and the finite part
of a branch use it again, to drop targets divisible by the square of a prime.

Each class splits by divisibility as in 7. `BranchJob.sound` joins a possibly empty
finite progression to a periodic tail at the same cutoff. `normalized_tail` lets rows
share the odd-prime square test. `Shared.represents` still checks the row's unit square
classes, coprimality, cutoff, local and dyadic conditions. `Part.fallback_sound` uses
rectangles instead when local masks vary. `ClassData.Covers.all` recovers the conclusion
for any row and any squarefree `m > 5000`, given `Ready`, checked coverage of all three
classes per row and a verified directory of shared schedules.

- Main statements: `ClassData.Covers.all`, `Early.sound`, `shortcut_of_scalar`
- Files: `TailPacket.lean`, `BranchJob.lean`, `Quarter.lean`, `QuarterTrials.lean`,
  `NormalizedTail.lean`, `SharedSquares.lean`, `SharedRow.lean`, `FallbackTail.lean`,
  `TailDirectory.lean`, `TransferLevel.lean`, `TailSide.lean`, `PlanMasks.lean`,
  `EarlyStrips.lean`, `EarlyCoverage.lean`
- Needed for: 9

## 9. The ten mixed stages and the final join

For the remaining 4,933 rows, `CanonicalCoverage` pairs each `EarlyRows` check with
its `SharedSchedules` directory and `Packets` proof from the same stage. For example,
stage 24 has 1,062 rows. `Packets24` joins four consecutive ranges starting at class
indices 0, 846, 1,689 and 2,520 to cover all 3,186 classes. The private lemma `mixed` applies
8 with the stage's plan from 5; a nonzero shortcut parameter requires the scalar grid check
of 3 and the stage's dyadic data. The four odd-only cases come from 7. Applying the reduction
of 6 now proves `Sieve.canonical`: for any listed table with positive definite ternary
part and any in-range row, every squarefree target outside the exceptions is represented.

- Main statement: `Sieve.canonical`
- Files: `CanonicalCoverage.lean`, `SharedSchedules.lean`, `EarlyRows5.lean`,
  `EarlyRows12.lean`, `EarlyRows13.lean`, `EarlyRows14.lean`, `EarlyRows15.lean`,
  `EarlyRows22.lean`, `EarlyRows24.lean`, `EarlyRows28.lean`, `EarlyRows30.lean`,
  `EarlyRows33.lean`, `Packets5.lean`, `Packets12.lean`, `Packets13.lean`, `Packets14.lean`,
  `Packets15.lean`, `Packets22.lean`, `Packets24.lean`, `Packets24From0.lean`,
  `Packets24From846.lean`, `Packets24From1689.lean`, `Packets24From2520.lean`,
  `Packets28.lean`, `Packets30.lean`, `Packets33.lean`
- Needed for: the theorem

## References

The theorem is due to M. Bhargava and J. Hanke, *Universal quadratic forms and the
290-Theorem*, preprint (2011). As in the paper, the proof here starts with an escalation
to forms in four variables. From there on it takes another route: instead of computing
with modular forms, it moves between neighbouring ternary forms and checks a finite table.

Earlier work: Chang Su, *A Lean 4 formalization of the Bhargava–Hanke 290 theorem*,
Zenodo (2026) (not read; unverified). This formalization makes no claim of
independence or priority.

## Pages

No new pages besides the theorem. `evalQ`, `Represents`, `IsUniversal`, `Integral` and
`criticalNumbers` keep their names and docstrings from the wanted statement.
-/

open Matrix

variable {R : Type*} [Ring R] {n : ℕ}

/-- **Quadratic form of a matrix.** For a ring $R$ and an $n \times n$ matrix $M$ with entries
in $R$, the value of the quadratic form of $M$ at a vector $x \in R^n$ is
$x \cdot (M x) = \sum_{i,j} x_i M_{ij} x_j$, where $i$ and $j$ range over $\{0, \dots, n-1\}$.

No symmetry of $M$ is assumed, and $R$ need not be commutative. -/
def evalQ (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) : R := v ⬝ᵥ M *ᵥ v

/-- **Natural numbers represented by a quadratic form.** For a ring $R$, an $n \times n$ matrix
$M$ with entries in $R$ represents a natural number $m$ if there is an integer vector
$x \in \mathbb{Z}^n$ with $\sum_{i,j} x_i M_{ij} x_j = m$, where the entries of $x$ and the
number $m$ are viewed as elements of $R$. -/
def Represents (M : Matrix (Fin n) (Fin n) R) (m : ℕ) : Prop :=
  ∃ v : Fin n → ℤ, evalQ M (v · : _ → R) = m

/-- **Universal quadratic forms over a ring.** For a ring $R$, an $n \times n$ matrix $M$ with
entries in $R$ is universal if it represents every positive integer: for every positive
integer $m$ there is $x \in \mathbb{Z}^n$ with $\sum_{i,j} x_i M_{ij} x_j = m$ in $R$. -/
def IsUniversal (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ m : ℕ, 0 < m → Represents M m

/-- **Integer-valued quadratic forms.** For a ring $R$, an $n \times n$ matrix $M$ with entries
in $R$ is integral if its quadratic form takes integer values at integer vectors: for every
$x \in \mathbb{Z}^n$, the value $\sum_{i,j} x_i M_{ij} x_j$ computed in $R$ lies in the image
of $\mathbb{Z}$ in $R$. -/
def Integral (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ v : Fin n → ℤ, evalQ M (v · : _ → R) ∈ Set.range ((↑) : ℤ → R)

/-- **Critical numbers of the 290 theorem.** The critical numbers of the 290 theorem form the
set of the 29 natural numbers $1, 2, 3, 5, 6, 7, 10, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29,
30, 31, 34, 35, 37, 42, 58, 93, 110, 145, 203, 290$. -/
def criticalNumbers : Finset ℕ :=
  {1, 2, 3, 5, 6, 7, 10, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30, 31,
   34, 35, 37, 42, 58, 93, 110, 145, 203, 290}


namespace Internal

open _root_.NumberTheory.QuadraticForms.Internal

private theorem find_extension (M : Matrix (Fin n) (Fin n) ℝ) (hpos : M.PosDef)
    (hIntegral : Integral M) (hrep : ∀ m ∈ criticalNumbers, Represents M m) :
    ∃ S ∈ stages, ∃ A : Extension, S.admits A ∧ A.T.PosDef ∧ (∀ i, 2 ∣ A.T i i) ∧
      ∀ x w, ∃ v : Fin n → ℤ, 2 * evalQ M (v · : _ → ℝ) = (A.value x w : ℝ) := by
  have hi : ∀ v, ∃ z : ℤ, pairing M v v = 2 * (z : ℝ) := by
    intro v
    obtain ⟨z, hz⟩ := hIntegral v
    exact ⟨z, congrArg (fun r : ℝ => 2 * r) hz.symm⟩
  have hr : ∀ m ∈ criticalNumbers, ∃ v, pairing M v v = 2 * (m : ℝ) := by
    intro m hm
    obtain ⟨v, hv⟩ := hrep m hm
    exact ⟨v, congrArg (fun r : ℝ => 2 * r) hv⟩
  have hsmall : ([1, 2, 3, 5] : List ℕ).all (fun t => decide (t ∈ criticalNumbers)) = true := by
    decide +kernel
  have hnext : stages.all (fun S => decide (S.test ∈ criticalNumbers)) = true := by
    decide +kernel
  exact findExtension hpos hi (fun t h => hr t (of_decide_eq_true (List.all_eq_true.mp hsmall t h)))
    (fun S h => hr S.test (of_decide_eq_true (List.all_eq_true.mp hnext S h)))

private theorem squarefree_test (M : Matrix (Fin n) (Fin n) ℝ) (hpos : M.PosDef)
    (hIntegral : Integral M) (hrep : ∀ m ∈ criticalNumbers, Represents M m)
    (m : ℕ) (hsf : Squarefree m) : Represents M m := by
  by_cases hc : m ∈ criticalNumbers
  · exact hrep m hc
  obtain ⟨S, hs, A, ha, ht, _, embed⟩ := find_extension M hpos hIntegral hrep
  obtain ⟨K, hK, rfl, i, hi, hkey⟩ := Keys.select hs ha ht
  have hex : Sieve.exceptions.all (fun n => decide (n ∈ criticalNumbers)) = true := by
    decide +kernel
  have hn : m ∉ Sieve.exceptions := fun h => hc (of_decide_eq_true (List.all_eq_true.mp hex m h))
  have hT : K.stage.T.PosDef := by rw [← ha.1]; exact ht
  have hv := hkey.represents ht.isHermitian.isSymm ht.det_pos.ne'
    (Sieve.canonical hK hT hi hsf hn)
  obtain ⟨x, w, h⟩ := hv
  obtain ⟨v, hv⟩ := embed x w
  rw [h] at hv
  push_cast at hv
  exact ⟨v, by linarith⟩

end Internal

/-- **The 290 theorem.** Let $n$ be a natural number and let $M$ be a real $n \times n$ matrix
that is positive definite (symmetric, with $x^{\top} M x > 0$ for every nonzero
$x \in \mathbb{R}^n$) and integral (for every $x \in \mathbb{Z}^n$, the value $x^{\top} M x$ is
an integer). If $M$ represents each of the 29 critical numbers of the 290 theorem, that is,
for each critical number $m$ there is $x \in \mathbb{Z}^n$ with $x^{\top} M x = m$, then $M$
is universal: for every positive integer $m$ there is $x \in \mathbb{Z}^n$ with
$x^{\top} M x = m$.

Source: M. Bhargava, J. Hanke, Universal quadratic forms and the 290-theorem, preprint (2011). See
also https://en.wikipedia.org/wiki/15_and_290_theorems Via leanprover/lean-eval@38361be, problem
`two_ninety_theorem`. -/
public theorem two_ninety_theorem {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hpos : M.PosDef)
    (hIntegral : Integral M)
    (hrep : ∀ m ∈ criticalNumbers, Represents M m) :
    IsUniversal M := by
  intro m _
  obtain ⟨a, d, rfl, hd⟩ := exists_sq_mul_squarefree m
  obtain ⟨v, hv⟩ := Internal.squarefree_test M hpos hIntegral hrep d hd
  refine ⟨fun i => (a : ℤ) * v i, ?_⟩
  have hcast : (fun i => (((a : ℤ) * v i : ℤ) : ℝ)) = (a : ℝ) • (v · : _ → ℝ) := by
    ext i
    simp
  change evalQ M (fun i => (((a : ℤ) * v i : ℤ) : ℝ)) = _
  unfold evalQ at hv ⊢
  rw [hcast, mulVec_smul, smul_dotProduct, dotProduct_smul, hv]
  push_cast
  simp only [smul_eq_mul]
  ring

end NumberTheory.TwoNinety

end MathlibExt.NumberTheory.TwoNinetyTheoremWanted
