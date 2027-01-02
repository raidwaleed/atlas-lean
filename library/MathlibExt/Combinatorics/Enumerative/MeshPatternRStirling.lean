/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import MathlibExt.Combinatorics.Enumerative.RStirlingFirstAlternatingExpansion
public import MathlibExt.Combinatorics.Enumerative.MeshPatternStirlingRecursion
import MathlibExt.Combinatorics.Enumerative.MeshPatternGeneratingFunction
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

section
namespace MetaMathlibExt

-- Helper N2: insertion recurrence for the canonical polynomial.
private theorem meshPoly_step (k m : ℕ) (hk : 1 < k) (hm : k ≤ m) :
    PolyN m k =
      (Polynomial.X + (((m - 1 : ℕ)) : Polynomial ℕ)) * PolyN (m - 1) k := by
  have h : PolyN m k =
      (Polynomial.X + Polynomial.C (m - 1)) * PolyN (m - 1) k :=
    (meshPatternCount_stirlingRecursion k m 1 hk hm one_pos).2.1
  rwa [eq_natCast Polynomial.C] at h

-- Helper N3: base case for the canonical polynomial.
private theorem meshPoly_base (k : ℕ) (hk : 1 < k) :
    PolyN (k - 1) k = ((((k - 1).factorial : ℕ)) : Polynomial ℕ) := by
  have h : PolyN (k - 1) k = Polynomial.C ((k - 1).factorial) :=
    (meshPatternCount_stirlingRecursion k k 1 hk le_rfl one_pos).2.2.2
  rwa [eq_natCast Polynomial.C] at h

-- Helper N4: closed product form for the canonical polynomial.
private theorem meshPoly_eq_factorial_mul_prod (n k : ℕ) (hkn : k ≤ n) (hk : 2 ≤ k) :
    PolyN n k =
      ((((k - 1).factorial : ℕ)) : Polynomial ℕ) *
        ∏ i ∈ Finset.range (n - k + 1),
          (Polynomial.X + ((((k - 1 + i : ℕ))) : Polynomial ℕ)) := by
  have hk1 : 1 < k := by omega
  have hk0 : 0 < k := by omega
  exact meshPatternGeneratingFunction_eq_factorial_mul_prod_general PolyN n k
    Polynomial.X hk0 hkn (meshPoly_base k hk1)
    (fun m hm => meshPoly_step k m hk1 hm)

/--
**Distribution of the canonical mesh-pattern statistic.** Let $2 \le k \le n$ and let $j$ be a
natural number. For a permutation $\sigma$ of $\{1, \dots, n\}$ with positions numbered
$1, \dots, n$, let $p$ be the position of its largest value, and let $N_k(\sigma)$ be the
canonical mesh-pattern statistic: the number of positions $i$ such that $\sigma(t) < \sigma(i)$
for all $t < i$ and at least $k - 1$ positions $t$ with $i < t < p$ have $\sigma(t) > \sigma(i)$,
plus $1$ if $p \ge k$. Then the number of permutations $\sigma$ of $\{1, \dots, n\}$ with
$N_k(\sigma) = j$ equals $(k-1)!\, c_{k-1}(n, j + k - 1)$, where the unsigned $r$-Stirling
number of the first kind $c_r(n, m)$ is the coefficient of $X^m$ in
$X^r (X + r)(X + r + 1) \cdots (X + n - 1)$.
-/
theorem meshPatternCount_eq_factorial_mul_rStirlingNumber_general
    (n k j : ℕ) (hkn : k ≤ n) (hk : 2 ≤ k) :
    Fintype.card {σ : Equiv.Perm (Fin n) // meshN k σ = j} =
      (k - 1).factorial * rStirlingFirst n (j + k - 1) (k - 1) := by
  have hcoeff : Fintype.card {σ : Equiv.Perm (Fin n) // meshN k σ = j} = (PolyN n k).coeff j := by
    simp [PolyN, Polynomial.coeff_X_pow, Fintype.card_subtype, eq_comm]
  rw [hcoeff, meshPoly_eq_factorial_mul_prod n k hkn hk, Polynomial.coeff_natCast_mul,
    show j + k - 1 = j + (k - 1) by omega, rStirlingFirst, Polynomial.coeff_X_pow_mul,
    Finset.prod_Ico_eq_prod_range, show n - (k - 1) = n - k + 1 by omega]
  simp

/--
**Counting permutations by mesh-pattern matches.** Let $2 \le k \le n$ and let $j$ be a
natural number. For a permutation $\sigma$ of $\{1, \dots, n\}$, let $p$ be the position of its
largest entry, and call a position $i$ a match if $\sigma(t) < \sigma(i)$ for every position
$t < i$ and at least $k - 1$ positions $q$ with $i < q < p$ have $\sigma(q) > \sigma(i)$. Let
$N(\sigma)$ be the number of matches, plus $1$ if $p \ge k$. Then the number of permutations
$\sigma$ of $\{1, \dots, n\}$ with $N(\sigma) = j$ equals $(k-1)!\, c_{k-1}(n, j + k - 1)$, where
the unsigned $r$-Stirling number of the first kind $c_r(n, m)$ is the coefficient of $X^m$ in
$X^r (X + r)(X + r + 1) \cdots (X + n - 1)$.

Source: Matt Davis, "Quadrant Marked Mesh Patterns and the r-Stirling Numbers", Journal of Integer Sequences 18 (2015), Article 15.10.1, Theorem `thm:rstir`, line 201, <https://cs.uwaterloo.ca/journals/JIS/VOL18/Davis/davis3.tex>.

Proves `Wanted` entry `meshPatternCount_eq_factorial_mul_rStirlingNumber`.
-/
theorem meshPatternCount_eq_factorial_mul_rStirlingNumber
    (n k j : ℕ) (hkn : k ≤ n) (hk : 2 ≤ k) :
    let isLeftToRightMaximum := fun (σ : Equiv.Perm (Fin n)) (i : Fin n) =>
      ∀ h : Fin n, h < i → σ h < σ i
    let isGlobalMaximum := fun (σ : Equiv.Perm (Fin n)) (i : Fin n) =>
      ∀ h : Fin n, σ h ≤ σ i
    let matchesMeshPattern := fun (σ : Equiv.Perm (Fin n)) (i : Fin n) =>
      isLeftToRightMaximum σ i ∧
        k - 1 ≤ (Finset.univ.filter fun q : Fin n =>
          i < q ∧
            (∀ m : Fin n, isGlobalMaximum σ m → q < m) ∧
            σ i < σ q).card
    Fintype.card {σ : Equiv.Perm (Fin n) //
        (Finset.univ.filter (matchesMeshPattern σ)).card +
          (if ∃ m : Fin n, isGlobalMaximum σ m ∧ k ≤ m.val + 1 then 1 else 0) = j} =
      (k - 1).factorial * rStirlingFirst n (j + k - 1) (k - 1) := by
  intro isLeftToRightMaximum isGlobalMaximum matchesMeshPattern
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [← meshPatternCount_eq_factorial_mul_rStirlingNumber_general n k j hkn hk]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
  obtain ⟨M, hM⟩ := Finite.exists_max σ
  have hmax (m : Fin n) : (∀ h, σ h ≤ σ m) ↔ m = M :=
    ⟨fun hm => σ.injective (le_antisymm (hM m) (hm M)), fun h => h ▸ hM⟩
  have hmatch (i : Fin n) : matchesMeshPattern σ i ↔ MatchPred k σ i := by
    simp only [matchesMeshPattern, isLeftToRightMaximum, isGlobalMaximum, MatchPred, hmax,
      forall_eq, exists_eq_left]
    exact and_comm
  simp only [hmatch]
  rfl

end MetaMathlibExt
end
