/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

/-!
# Payoff for a sequence of hypercube guesses

A planner guesses corners of $W=\{-1,1\}^p$ starting at $w_0=\mathbf 1$. Each new guess differs
from the preceding corner in at least $p/4$ coordinates. The secret $w^\star$ is allowed when its
Hamming distance from $\mathbf 1$ lies in $[p/4,3p/4]$. For $p\ge 2$ the payoff is the product of
$g_p(x)=1-x/p+x(x-1)/(2p^2)$ over the distances of the steps and the distance from the final corner
to the secret. The final corner is $w_0$ for an empty sequence.

**Setting.** A corner of $W$ is a map `Fin p → Bool`, with `true` for $1$ and `false` for $-1$.
Mathlib's `hammingDist` counts unequal coordinates. A sequence of $k$ guesses is a map
`Fin k → Fin p → Bool`, and `corner s` prepends $w_0=\mathbf 1$.

* `one`, `IsAllowed`, `corner`, `IsAdmissible`, `factor`, `payoff`: the corner $\mathbf 1$, allowed
  secrets, the corners of a sequence, admissible sequences, the factor $g_p$ and the payoff.
* `factor_pos`, `factor_le_one`, `factor_le`, `le_factor`: for $p \ge 2$ and $0 \le x \le p$,
  $0 < g_p(x) \le 1$; $g_p(x) \le 25/32$ for $x \ge p/4$; $g_p(x) \ge 11/32$ for $x \le 3p/4$.
* `payoff_empty_mem_Icc`, `payoff_pos_and_le`: for $p\ge 2$ the empty sequence pays between $11/32$
  and $25/32$ for an allowed secret. For any secret and any admissible sequence of $k$ guesses, the
  payoff is positive and at most $(25/32)^{k+b}$, where $b=1$ if the final corner is at distance at
  least $p/4$ from the secret and $b=0$ otherwise.

**Reading.** With $p = 4$, the factor of a step of distance $1$ is $g_4(1) = 3/4$, and of distance
$4$ it is $g_4(4) = 3/8$ (tests).
-/

@[expose] public section

open Finset

namespace CSLibExt.Algorithms.Lean.MDP.HypercubeGuessingPayoff

/-- **The all-ones corner of the hypercube: for $p \in \mathbb{N}$, the point $\mathbf 1$ of
$W = \{-1, 1\}^p$ with every coordinate equal to $1$, written here as the constant map to the
Boolean true.** The corners of $W$ are the maps from $\{1, \dots, p\}$ to the Booleans, with true
for $1$ and false for $-1$.

Source: in substance, G. Weisz, Cs. Szepesvári and A. György, *TensorPlan and the Few Actions Lower
Bound for Planning in MDPs under Linear Realizability of Optimal Value Functions*, ALT 2022, PMLR
167, arXiv:2110.02195v2, Section 4.2, Eqs. (8)–(9); written here with Boolean coordinates. -/
def one (p : ℕ) : Fin p → Bool := fun _ => true

/-- **An allowed secret: for $p \in \mathbb{N}$, a corner $w^\star$ of $W = \{-1, 1\}^p$ with
$p/4 \le \operatorname{dist}(\mathbf 1, w^\star) \le 3p/4$, where $\operatorname{dist}$ is the
Hamming distance, the number of coordinates at which two corners differ.**

Source: in substance, G. Weisz, Cs. Szepesvári and A. György, *TensorPlan and the Few Actions Lower
Bound for Planning in MDPs under Linear Realizability of Optimal Value Functions*, ALT 2022, PMLR
167, arXiv:2110.02195v2, Section 4.2, Eqs. (8)–(9). -/
def IsAllowed (p : ℕ) (w : Fin p → Bool) : Prop :=
  (p : ℝ) / 4 ≤ hammingDist (one p) w ∧ (hammingDist (one p) w : ℝ) ≤ 3 * p / 4

/-- **The corners of a sequence of guesses: for a sequence $s = (w_1, \dots, w_k)$ of corners of
$W = \{-1, 1\}^p$, the sequence $(w_0, w_1, \dots, w_k)$ with $w_0 = \mathbf 1$.** Its entry $i$ is
$w_i$; the guess $w_i$ of the source is the entry $i$ here, and $w_0$ is the starting corner.

Source: introduced here, as notation. -/
def corner {p k : ℕ} (s : Fin k → Fin p → Bool) : Fin (k + 1) → Fin p → Bool :=
  Fin.cons (one p) s

/-- **An admissible sequence of guesses: for $p, K \in \mathbb{N}$ and a sequence
$s = (w_1, \dots, w_k)$ of corners of $W = \{-1, 1\}^p$, $k \le K$ and every $i \in \{1, \dots, k\}$
has $\operatorname{dist}(w_{i-1}, w_i) \ge p/4$, with $w_0 = \mathbf 1$.**

Source: in substance, G. Weisz, Cs. Szepesvári and A. György, *TensorPlan and the Few Actions Lower
Bound for Planning in MDPs under Linear Realizability of Optimal Value Functions*, ALT 2022, PMLR
167, arXiv:2110.02195v2, Section 4.2, Eqs. (8)–(9). -/
def IsAdmissible (p K : ℕ) {k : ℕ} (s : Fin k → Fin p → Bool) : Prop :=
  k ≤ K ∧ ∀ i : Fin k, (p : ℝ) / 4 ≤ hammingDist (corner s i.castSucc) (corner s i.succ)

/-- **For natural numbers $p$ and $x$, the factor for a distance $x$ in dimension $p$ is
$g_p(x)=1-x/p+x(x-1)/(2p^2)$, with $g_0(x)=1$ since division by zero gives zero.**

Source: G. Weisz, Cs. Szepesvári and A. György, *TensorPlan and the Few Actions Lower Bound for
Planning in MDPs under Linear Realizability of Optimal Value Functions*, ALT 2022, PMLR 167,
arXiv:2110.02195v2, Section 4.2, the payoff formula following Eq. (9). -/
noncomputable def factor (p x : ℕ) : ℝ := 1 - x / p + x * (x - 1) / (2 * p ^ 2)

/-- **For a corner $w^\star$ and a sequence $s=(w_1,\ldots,w_k)$ in $\{-1,1\}^p$, with
$w_0=\mathbf 1$, the payoff is $f_{w^\star}(s)=P\,g_p(\operatorname{dist}(w_k,w^\star))$, where
$P=\prod_{i=1}^k g_p(\operatorname{dist}(w_{i-1},w_i))$, $\operatorname{dist}$ counts unequal
coordinates and $g_p(x)=1-x/p+x(x-1)/(2p^2)$.** For $k=0$ the product is $1$ and the final corner
is $w_0$. For $p=0$ every factor and the payoff are $1$.

Source: G. Weisz, Cs. Szepesvári and A. György, *TensorPlan and the Few Actions Lower Bound for
Planning in MDPs under Linear Realizability of Optimal Value Functions*, ALT 2022, PMLR 167,
arXiv:2110.02195v2, Section 4.2, the payoff formula following Eq. (9). -/
noncomputable def payoff {p k : ℕ} (w : Fin p → Bool) (s : Fin k → Fin p → Bool) : ℝ :=
  (∏ i : Fin k, factor p (hammingDist (corner s i.castSucc) (corner s i.succ))) *
    factor p (hammingDist (corner s (Fin.last k)) w)

/-! ### The factor -/

-- The factor as a square plus a term positive for p ≥ 2 and distances at most p.
private theorem factor_eq {p : ℕ} (hp : 2 ≤ p) (x : ℕ) :
    factor p x = (((p : ℝ) - x) ^ 2 + (p ^ 2 - x)) / (2 * p ^ 2) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  unfold factor
  field_simp
  ring

/-- **For integers $p\ge 2$ and $0\le x\le p$, the factor $g_p(x)=1-x/p+x(x-1)/(2p^2)$ is
positive.**

Source: derived here. -/
theorem factor_pos {p x : ℕ} (hp : 2 ≤ p) (hx : x ≤ p) : 0 < factor p x := by
  rw [factor_eq hp]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hx' : (x : ℝ) ≤ p := by exact_mod_cast hx
  have : (x : ℝ) < p ^ 2 := by nlinarith
  positivity

/-- **For integers $p \ge 2$ and $0 \le x \le p$, the factor $g_p(x) = 1 - x/p + x(x - 1)/(2p^2)$ is
at most $1$.**

Source: derived here. -/
theorem factor_le_one {p x : ℕ} (hp : 2 ≤ p) (hx : x ≤ p) : factor p x ≤ 1 := by
  have hp' : (0 : ℝ) < p := by positivity
  have hx' : (x : ℝ) ≤ p := by exact_mod_cast hx
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  unfold factor
  rw [sub_add_eq_add_sub, sub_le_iff_le_add, add_le_add_iff_left, div_le_div_iff₀ (by positivity)
    hp']
  nlinarith [mul_nonneg (mul_nonneg hx0 hp'.le) (by linarith : (0 : ℝ) ≤ 2 * p - (x - 1))]

/-- **For integers $p\ge 2$ and $p/4\le x\le p$, the factor $g_p(x)=1-x/p+x(x-1)/(2p^2)$ is at most
$25/32$.**

Source: derived here; in substance, G. Weisz, Cs. Szepesvári and A. György, *TensorPlan and the Few
Actions Lower Bound for Planning in MDPs under Linear Realizability of Optimal Value Functions*, ALT
2022, PMLR 167, arXiv:2110.02195v2, Section 4.2, Lemma 4.2. -/
theorem factor_le {p x : ℕ} (hp : 2 ≤ p) (hx1 : (p : ℝ) / 4 ≤ x) (hx : x ≤ p) :
    factor p x ≤ 25 / 32 := by
  have hp' : (0 : ℝ) < p := by positivity
  have hx' : (x : ℝ) ≤ p := by exact_mod_cast hx
  set y := (x : ℝ) / p with hy
  have hy1 : y ≤ 1 := by rw [hy, div_le_one hp']; exact hx'
  have hy0 : 1 / 4 ≤ y := by rw [hy, le_div_iff₀ hp']; linarith
  have e : factor p x = 1 - y + y ^ 2 / 2 - y / (2 * p) := by
    unfold factor
    rw [hy]
    field_simp
    ring
  rw [e]
  have : 0 ≤ y / (2 * p) := by positivity
  nlinarith

/-- **For integers $p\ge 2$ and $0\le x\le 3p/4$, the factor $g_p(x)=1-x/p+x(x-1)/(2p^2)$ is at
least $11/32$.**

Source: derived here; in substance, G. Weisz, Cs. Szepesvári and A. György, *TensorPlan and the Few
Actions Lower Bound for Planning in MDPs under Linear Realizability of Optimal Value Functions*, ALT
2022, PMLR 167, arXiv:2110.02195v2, Section 4.2, Lemma 4.2. -/
theorem le_factor {p x : ℕ} (hp : 2 ≤ p) (hx : (x : ℝ) ≤ 3 * p / 4) :
    11 / 32 ≤ factor p x := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  set y := (x : ℝ) / p with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 3 / 4 := by rw [hy, div_le_iff₀ hp0]; linarith
  have e : factor p x = 1 - y + y ^ 2 / 2 - y / (2 * p) := by
    unfold factor
    rw [hy]
    field_simp
    ring
  rw [e]
  have h1 : y / (2 * p) ≤ 3 / 16 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-! ### The payoff -/

-- Hamming distances on `Fin p` are at most `p`.
private theorem hammingDist_le {p : ℕ} (u v : Fin p → Bool) : hammingDist u v ≤ p :=
  (hammingDist_le_card_fintype).trans_eq (Fintype.card_fin p)

/-- **For an integer $p\ge 2$ and a secret $w^\star\in\{-1,1\}^p$ at Hamming distance between $p/4$
and $3p/4$ inclusive from $\mathbf 1$, the empty sequence has payoff
$11/32\le f_{w^\star}(())\le 25/32$.**

Source: G. Weisz, Cs. Szepesvári and A. György, *TensorPlan and the Few Actions Lower Bound for
Planning in MDPs under Linear Realizability of Optimal Value Functions*, ALT 2022, PMLR 167,
arXiv:2110.02195v2, Section 4.2, Lemma 4.2, Eqs. (11)–(12), in substance. -/
theorem payoff_empty_mem_Icc {p : ℕ} (hp : 2 ≤ p) {w : Fin p → Bool} (hw : IsAllowed p w)
    (s : Fin 0 → Fin p → Bool) : payoff w s ∈ Set.Icc (11 / 32 : ℝ) (25 / 32) := by
  have hc : corner s (Fin.last 0) = one p := rfl
  simp only [payoff, Finset.univ_eq_empty, Finset.prod_empty, one_mul, hc]
  exact ⟨le_factor hp hw.2, factor_le hp hw.1 (hammingDist_le _ _)⟩

/-- **Let $p\ge 2$ and $0\le k\le K$ be integers. For any corner $w^\star$ of $\{-1,1\}^p$ and any
sequence $s=(w_1,\ldots,w_k)$ with $w_0=\mathbf 1$ and Hamming distance at least $p/4$ at each
step, the payoff satisfies $0<f_{w^\star}(s)\le (25/32)^{k+b}$, where $b=1$ if the distance from
$w_k$ to $w^\star$ is at least $p/4$ and $b=0$ otherwise.** For $k=0$ the final corner is $w_0$.

Source: G. Weisz, Cs. Szepesvári and A. György, *TensorPlan and the Few Actions Lower Bound for
Planning in MDPs under Linear Realizability of Optimal Value Functions*, ALT 2022, PMLR 167,
arXiv:2110.02195v2, Section 4.2, Lemma 4.2, Eqs. (11)–(12), in substance. -/
theorem payoff_pos_and_le {p K k : ℕ} (hp : 2 ≤ p) {w : Fin p → Bool}
    {s : Fin k → Fin p → Bool} (hs : IsAdmissible p K s) :
    0 < payoff w s ∧ payoff w s ≤ (25 / 32 : ℝ) ^
      (k + if (p : ℝ) / 4 ≤ hammingDist (corner s (Fin.last k)) w then 1 else 0) := by
  have hfac : ∀ i : Fin k, 0 < factor p (hammingDist (corner s i.castSucc) (corner s i.succ)) ∧
      factor p (hammingDist (corner s i.castSucc) (corner s i.succ)) ≤ 25 / 32 := fun i =>
    ⟨factor_pos hp (hammingDist_le _ _), factor_le hp (hs.2 i) (hammingDist_le _ _)⟩
  have hprod_pos : 0 < ∏ i : Fin k, factor p (hammingDist (corner s i.castSucc)
      (corner s i.succ)) := Finset.prod_pos fun i _ => (hfac i).1
  have hprod_le : ∏ i : Fin k, factor p (hammingDist (corner s i.castSucc) (corner s i.succ)) ≤
      (25 / 32 : ℝ) ^ k := by
    calc _ ≤ ∏ _i : Fin k, (25 / 32 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => (hfac i).1.le) fun i _ => (hfac i).2
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlast := factor_pos hp (hammingDist_le (corner s (Fin.last k)) w)
  refine ⟨mul_pos hprod_pos hlast, ?_⟩
  rw [pow_add, payoff]
  split_ifs with hb
  · exact mul_le_mul hprod_le (by simpa using factor_le hp hb (hammingDist_le _ _)) hlast.le
      (by positivity)
  · rw [pow_zero]
    exact mul_le_mul hprod_le (factor_le_one hp (hammingDist_le _ _)) hlast.le (by positivity)

end CSLibExt.Algorithms.Lean.MDP.HypercubeGuessingPayoff
