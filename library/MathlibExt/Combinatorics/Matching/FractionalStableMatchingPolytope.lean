/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import MathlibExt.Combinatorics.Enumerative.StableMatchingSequences

/-!
# The fractional stable matching polytope

For a one-to-one market of $n$ men and $n$ women with complete strict preferences, given as a
`PreferenceProfile n`, the fractional stable matching polytope is the set of real $n \times n$
matrices $x$ (rows indexed by the men $p$, columns by the women $r$) with $x \ge 0$, every row
and column sum equal to $1$, and, for every pair $(p, r)$,
$$x_{pr} + \sum_{r' \succ_p r} x_{pr'} + \sum_{p' \succ_r p} x_{p'r} \ge 1,$$
where $r' \succ_p r$ means that $p$ ranks $r'$ strictly above $r$ and $p' \succ_r p$ that $r$
ranks $p'$ strictly above $p$.

Main results:

* `fractionalStableMatchingPolytope`: the polytope, defined by these constraints.
* `permMatrix_mem_fractionalStableMatchingPolytope_iff`: the incidence matrix of a perfect
  matching $\mu$, given as a permutation (the permutation matrix with a $1$ in position
  $(p, \mu(p))$), lies in the polytope if and only if $\mu$ is stable.

## References

* J. H. Vande Vate, *Linear Programming Brings Marital Bliss*, *Operations Research Letters*
  8(3), 1989 (not read; unverified).
* U. G. Rothblum, *Characterization of Stable Matchings as Extreme Points of a Polytope*,
  *Mathematical Programming* 54, 1992 (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.StableMatchingSequences

open Finset

variable {n : ℕ}

/-- **Fractional stable matching polytope.** Let $P$ be a preference profile of $n$ men and
$n$ women with complete strict preferences. The fractional stable matching polytope of $P$ is
the set of real $n \times n$ matrices $x$, with rows indexed by the men $p$ and columns by the
women $r$, such that

* $x_{pr} \ge 0$ for every man $p$ and woman $r$;
* $\sum_{r} x_{pr} = 1$ for every man $p$ and $\sum_{p} x_{pr} = 1$ for every woman $r$;
* for every man $p$ and woman $r$,
  $x_{pr} + \sum_{r' \succ_p r} x_{pr'} + \sum_{p' \succ_r p} x_{p'r} \ge 1$, where the first
  sum runs over the women $r'$ whom $p$ ranks strictly above $r$ (`manRank P p r' <
  manRank P p r`) and the second over the men $p'$ whom $r$ ranks strictly above $p$
  (`womanRank P r p' < womanRank P r p`).

Sources: J. H. Vande Vate, *Linear Programming Brings Marital Bliss*, Operations Research
Letters 8(3), 1989 (not read; unverified); U. G. Rothblum, *Characterization of Stable
Matchings as Extreme Points of a Polytope*, Mathematical Programming 54, 1992 (not read;
unverified). -/
def fractionalStableMatchingPolytope (P : PreferenceProfile n) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {x | (∀ p r, 0 ≤ x p r) ∧
    (∀ p, ∑ r, x p r = 1) ∧
    (∀ r, ∑ p, x p r = 1) ∧
    ∀ p r, 1 ≤ x p r +
      ∑ r' ∈ univ.filter (fun r' => manRank P p r' < manRank P p r), x p r' +
      ∑ p' ∈ univ.filter (fun p' => womanRank P r p' < womanRank P r p), x p' r}

private theorem permMatrix_apply (μ : Equiv.Perm (Fin n)) (p r : Fin n) :
    μ.permMatrix ℝ p r = if μ p = r then 1 else 0 := by
  simp [Equiv.toPEquiv_apply]

private theorem sum_row_filter (μ : Equiv.Perm (Fin n)) (p : Fin n) (s : Finset (Fin n)) :
    ∑ r' ∈ s, μ.permMatrix ℝ p r' = if μ p ∈ s then 1 else 0 := by
  simp only [permMatrix_apply]
  exact Finset.sum_ite_eq s (μ p) (fun _ => (1 : ℝ))

private theorem sum_col_filter (μ : Equiv.Perm (Fin n)) (r : Fin n) (s : Finset (Fin n)) :
    ∑ p' ∈ s, μ.permMatrix ℝ p' r = if μ.symm r ∈ s then 1 else 0 := by
  simp only [permMatrix_apply, ← Equiv.eq_symm_apply]
  exact Finset.sum_ite_eq' s (μ.symm r) (fun _ => (1 : ℝ))

private theorem manRank_ne {P : PreferenceProfile n} {p a b : Fin n} (h : a ≠ b) :
    manRank P p a ≠ manRank P p b := by
  intro hab
  exact h ((P.1 p).symm.injective (Fin.ext hab))

private theorem womanRank_ne {P : PreferenceProfile n} {r a b : Fin n} (h : a ≠ b) :
    womanRank P r a ≠ womanRank P r b := by
  intro hab
  exact h ((P.2 r).symm.injective (Fin.ext hab))

/-- **For complete strict preferences, a perfect matching is stable iff its incidence matrix lies in
the fractional stable matching polytope.** Let $P$ be a preference profile of $n$ men and $n$ women
with complete strict preferences, and let $\mu$ be a perfect matching, given as a permutation of the
$n$ indices, in which man $p$ marries woman $\mu(p)$. Its incidence matrix, the permutation matrix
`μ.permMatrix ℝ` with entry $1$ in position $(p, \mu(p))$ and $0$ elsewhere, lies in the fractional
stable matching polytope of $P$ if and only if $\mu$ is a stable matching of $P$.

Sources: J. H. Vande Vate, *Linear Programming Brings Marital Bliss*, Operations Research
Letters 8(3), 1989 (not read; unverified); U. G. Rothblum, *Characterization of Stable
Matchings as Extreme Points of a Polytope*, Mathematical Programming 54, 1992 (not read;
unverified). -/
theorem permMatrix_mem_fractionalStableMatchingPolytope_iff (P : PreferenceProfile n)
    (μ : Equiv.Perm (Fin n)) :
    μ.permMatrix ℝ ∈ fractionalStableMatchingPolytope P ↔ IsStableMatching P μ := by
  rw [isStableMatching_iff]
  constructor
  · rintro ⟨-, -, -, hstab⟩ p r ⟨hp, hr⟩
    have h := hstab p r
    have hne : μ p ≠ r := by
      rintro rfl
      exact lt_irrefl _ hp
    have hne' : μ.symm r ≠ p := by
      rintro rfl
      exact lt_irrefl _ hr
    rw [sum_row_filter, sum_col_filter, permMatrix_apply, ite_eq_right hne] at h
    simp only [mem_filter, mem_univ, true_and] at h
    rw [ite_eq_right (lt_asymm hp), ite_eq_right (lt_asymm hr)] at h
    norm_num at h
  · intro hstab
    refine ⟨fun p r => ?_, fun p => ?_, fun r => ?_, fun p r => ?_⟩
    · rw [permMatrix_apply]
      split_ifs <;> norm_num
    · simp
    · simpa using sum_col_filter μ r univ
    · rw [sum_row_filter, sum_col_filter, permMatrix_apply]
      simp only [mem_filter, mem_univ, true_and]
      by_cases hpr : μ p = r
      · rw [ite_eq_left hpr]
        split_ifs <;> norm_num
      · rw [ite_eq_right hpr]
        have hpr' : μ.symm r ≠ p := fun h => hpr (by rw [← h, Equiv.apply_symm_apply])
        rcases not_and_or.mp (hstab p r) with h1 | h2
        · have : manRank P p (μ p) < manRank P p r :=
            lt_of_le_of_ne (not_lt.mp h1) (manRank_ne hpr)
          rw [ite_eq_left this]
          split_ifs <;> norm_num
        · have : womanRank P r (μ.symm r) < womanRank P r p :=
            lt_of_le_of_ne (not_lt.mp h2) (womanRank_ne hpr')
          rw [ite_eq_left this]
          split_ifs <;> norm_num

end MetaMathlibExt.StableMatchingSequences
