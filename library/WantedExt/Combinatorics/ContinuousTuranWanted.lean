/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Continuous Turán numbers

Statements from Sections 2-6 of Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24
(2024), Article A1 (primary text: arXiv:2105.04864).

`S ⊆ ℝ²` contains `P ⊆ ℝ²` when coordinate maps expanding all distances (slope at least one)
send `P` into `S`; `opx(n, P)` is the supremum of the Lebesgue measure of open `P`-free subsets
of `[0, n]²`. The upper bound for stacked horizontal segments is proved in `MathlibExt`.
-/
module

public import MathlibExt.Combinatorics.ContinuousTuranOpxDPermutationPatternLe
import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.ContinuousTuranOpenPatterns
public import MathlibExt.Combinatorics.ContinuousTuranGrid
public import MathlibExt.Combinatorics.ContinuousTuranMonotonicity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Asymptotics.Theta
public import MathlibExt.Combinatorics.ContinuousTuranInverseAckermann
public import MathlibExt.Combinatorics.ContinuousTuranPlanarOpen
public import MathlibExt.Combinatorics.ContinuousTuranRectangleAlteration
public import MathlibExt.Combinatorics.ContinuousTuranDiscreteLowerBound
public import MathlibExt.Combinatorics.FiniteGridTuran

public import MathlibExt.Combinatorics.ContinuousTuranPlanarIncrement
public import MathlibExt.Combinatorics.ContinuousTuranProjection
public import MathlibExt.Combinatorics.ContinuousTuranStaircase
public import MathlibExt.Combinatorics.ContinuousTuranSuperadditivity
public import MathlibExt.Combinatorics.ContinuousTuran
public import MathlibExt.Combinatorics.ContinuousTuranOpxUnionSegmentLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxDDilateLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxGridTwoColumnsIsTheta
public import MathlibExt.Combinatorics.ContinuousTuranOpxDStackTwo
public import MathlibExt.Combinatorics.ContinuousTuranOpxDRationalPointsEmbedIsTheta
public import MathlibExt.Combinatorics.ContinuousTuranOpxDilateLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxGridIsBigO
public import MathlibExt.Combinatorics.ContinuousTuranExistsOpxIsBigORpow
public import MathlibExt.Combinatorics.ContinuousTuranOpxRationalPointsIsTheta
public import MathlibExt.Combinatorics.ContinuousTuranOpxStackedSegmentsIsBigO
public import MathlibExt.Combinatorics.ContinuousTuranOpxHorizontalSegmentsIsBigO
public import MathlibExt.Combinatorics.StackedPatternVolume
public import MathlibExt.Combinatorics.EqualSignTuran

namespace MetaMathlibExt

@[expose] public section

-- For the whole open pattern, see `opx_open_isTheta` in `ContinuousTuranPlanarOpen`.

/-- **The $d$-dimensional extremal function of the empty pattern vanishes.** For all natural
numbers $d$ and $n$, $\operatorname{ex}(n, M_\emptyset, d) = 0$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Section 5
(definitions of `ex(n, M, d)` and of `M_P`). -/
public theorem patternExD_empty (d n : ℕ) : patternExD d n ∅ = 0 := by
  have h : ∀ A : Set (Fin d → ℕ), CellsContainPatternD A ∅ :=
    fun A => ⟨fun _ _ => 0, fun _ => by simp [StrictMonoOn], by simp⟩
  simp [patternExD, h]

/-- **The $d$-dimensional extremal function of a single point vanishes.** For all natural numbers
$d$ and $n$ and every point $p \in \mathbb{R}^d$, $\operatorname{ex}(n, M_{\{p\}}, d) = 0$, since a
single point is contained in every nonempty set of cells.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Section 5
(definitions of `ex(n, M, d)` and of `M_P`). -/
public theorem patternExD_singleton (d n : ℕ) (p : Fin d → ℝ) : patternExD d n {p} = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro k ⟨A, -, rfl, hA⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · exact absurd ⟨fun i _ => a i, fun i => by simp, by simpa using ha⟩ hA

/-- **Stacked permutation patterns in three dimensions.** Let $P \subseteq \mathbb{R}^2$ be a
finite set of at least two points with pairwise distinct $x$-coordinates and pairwise distinct
$y$-coordinates, and for $i \in \{2, 3\}$ let
$P_i = \{(x, y, j) : (x, y) \in P,\ j \in \{1, \dots, i\}\} \subseteq \mathbb{R}^3$. Then, as $n$
tends to infinity through the natural numbers, $\mathrm{opx}(n, P_2, 3) = \Theta(n^{5/2})$ and
$\mathrm{opx}(n, P_3, 3) = \Theta(n^{8/3})$.

The requirement of at least two points is the paper's standing assumption on the permutation
matrix: for a single point, $P_2$ is two points on a vertical line and
$\mathrm{opx}(n, P_2, 3) \le n^2$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 5.15
(`integers-2024-A1-cor-5-15`). -/
public theorem_wanted opxD_permutation_stack_isTheta {P : Finset (ℝ × ℝ)} (hk : 2 ≤ P.card)
    (hx : Set.InjOn Prod.fst (P : Set (ℝ × ℝ))) (hy : Set.InjOn Prod.snd (P : Set (ℝ × ℝ))) :
    (fun n : ℕ => opxD 3 n {v | (v 0, v 1) ∈ P ∧ ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 ∧ v 2 = j})
        =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (5 / 2 : ℝ)) ∧
      (fun n : ℕ => opxD 3 n {v | (v 0, v 1) ∈ P ∧ ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 ∧ v 2 = j})
        =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (8 / 3 : ℝ))

end

end MetaMathlibExt
