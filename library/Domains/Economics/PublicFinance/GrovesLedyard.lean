/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The Groves–Ledyard mechanism

Three or more agents pay for a public good that is produced at the constant marginal cost `c`. Each
agent sends a real number, and the sum of the messages is the level of the public good. The
mechanism assigns each agent a payment computed from the message profile. For every real message
profile the payments sum to `c` times the sum of the messages. Let the utilities be continuous and
quasiconcave. At a Nash equilibrium with a positive level of the public good and positive private
consumption, where the utilities are differentiable and the marginal utilities of private
consumption are positive, the marginal rates of substitution sum to `c`, and the allocation is
Pareto optimal.

## Main statements

* `sum_payment`: the payments sum to the cost of the public good.
* `samuelson_and_pareto`: this identity, and the Samuelson condition and Pareto optimality at a Nash
  equilibrium.

## Implementation notes

A bundle is a pair of private consumption and the level of the public good. Budget balance holds
for arbitrary real messages. At equilibrium (`IsNash`) every bundle must be nonnegative. A
unilateral deviation is tested whenever the deviator's own private consumption and the public level
are nonnegative; other agents' post-deviation bundles are not tested.

## References

* T. Groves and J. Ledyard, *Optimal allocation of public goods: a solution to the free rider
  problem*, Econometrica 45 (1977) (not read; unverified).
-/

@[expose] public section

namespace Domains.Economics.GrovesLedyard

open Finset Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- The number `μ_{-i}`: the sum of the messages of the other agents, divided by `n - 1`.
noncomputable def meanOthers (m : ι → ℝ) (i : ι) : ℝ :=
  (∑ j ∈ univ.erase i, m j) / (Fintype.card ι - 1)

-- The number `σ²_{-i}`: the squared deviations of the other messages from their mean, summed and
-- divided by `n - 2`.
noncomputable def varianceOthers (m : ι → ℝ) (i : ι) : ℝ :=
  (∑ j ∈ univ.erase i, (m j - meanOthers m i) ^ 2) / (Fintype.card ι - 2)

-- The payment `t_i(m)` of agent `i`.
noncomputable def payment (c γ : ℝ) (m : ι → ℝ) (i : ι) : ℝ :=
  c / Fintype.card ι * ∑ j, m j +
    γ / 2 * ((Fintype.card ι - 1) / Fintype.card ι * (m i - meanOthers m i) ^ 2 -
      varianceOthers m i)

-- The bundle of agent `i`: the endowment less the payment, and the level of the public good.
noncomputable def bundle (c γ : ℝ) (w m : ι → ℝ) (i : ι) : ℝ × ℝ :=
  (w i - payment c γ m i, ∑ j, m j)

-- `m` is a Nash equilibrium for the endowments `w` and the utilities `u`: all bundles are
-- nonnegative, and no agent gains by another message with a nonnegative bundle.
def IsNash (c γ : ℝ) (w : ι → ℝ) (u : ι → ℝ × ℝ → ℝ) (m : ι → ℝ) : Prop :=
  ∀ i, (0 ≤ (bundle c γ w m i).1 ∧ 0 ≤ (bundle c γ w m i).2) ∧
    ∀ a : ℝ, 0 ≤ (bundle c γ w (Function.update m i a) i).1 →
      0 ≤ (bundle c γ w (Function.update m i a) i).2 →
        u i (bundle c γ w (Function.update m i a) i) ≤ u i (bundle c γ w m i)

private theorem sum_erase (f : ι → ℝ) (i : ι) :
    ∑ j ∈ univ.erase i, f j = ∑ j, f j - f i := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  ring

private theorem sum_sub_meanOthers (hn : 3 ≤ Fintype.card ι) (m : ι → ℝ) :
    ∑ i, (m i - meanOthers m i) = 0 := by
  have h3 : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have h1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  simp only [meanOthers, sum_erase, sum_sub_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
  rw [show (Fintype.card ι : ℝ) * ∑ j, m j - ∑ j, m j = (Fintype.card ι - 1) * ∑ j, m j by ring,
    mul_div_cancel_left₀ _ h1, sub_self]

/-- **Budget balance of the Groves–Ledyard mechanism.** There are $n \ge 3$ agents. If agent $i$
sends $m_i \in \mathbb{R}$, the level of the public good is $y = \sum_j m_j$. Let
$\mu_{-i} = \frac{1}{n - 1} \sum_{j \ne i} m_j$ and
$\sigma^2_{-i} = \frac{1}{n - 2} \sum_{j \ne i} (m_j - \mu_{-i})^2$. For real $c$ and $\gamma$,
agent $i$ pays

$$t_i(m) = \frac{c}{n}\, y +
  \frac{\gamma}{2} \Bigl[\frac{n - 1}{n} (m_i - \mu_{-i})^2 - \sigma^2_{-i}\Bigr].$$

Then $\sum_i t_i(m) = c\, y$ for all messages $m$. This is an intermediate step of the theorem on
the Groves–Ledyard mechanism (`samuelson_and_pareto`).

Source: [T. Groves and J. Ledyard, *Optimal allocation of public goods: a solution to the free rider
problem*](https://doi.org/10.2307/1912672) (not read; unverified). -/
theorem sum_payment (hn : 3 ≤ Fintype.card ι) (c γ : ℝ) (m : ι → ℝ) :
    ∑ i, payment c γ m i = c * ∑ j, m j := by
  have h3 : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  set n : ℝ := (Fintype.card ι : ℝ) with hnd
  have h0 : n ≠ 0 := by linarith
  have h1 : n - 1 ≠ 0 := by linarith
  have h2 : n - 2 ≠ 0 := by linarith
  set S := ∑ j, m j with hS
  set Q := ∑ j, m j ^ 2 with hQ
  have hmean : ∀ i, meanOthers m i = (S - m i) / (n - 1) := fun i => by
    rw [meanOthers, sum_erase]
  have hvar : ∀ i, varianceOthers m i =
      (Q - m i ^ 2 - (S - m i) ^ 2 / (n - 1)) / (n - 2) := fun i => by
    rw [varianceOthers, sum_erase]
    congr 1
    have : ∑ j, (m j - meanOthers m i) ^ 2 =
        Q - 2 * meanOthers m i * S + n * meanOthers m i ^ 2 := by
      rw [hQ, hS, hnd, mul_sum]
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      congr 2
      exact sum_congr rfl fun j _ => by ring
    rw [this, hmean]
    field_simp
    ring
  have hp : ∀ i, payment c γ m i = c / n * S + γ / 2 *
      ((n - 1) / n * (m i - (S - m i) / (n - 1)) ^ 2 -
        (Q - m i ^ 2 - (S - m i) ^ 2 / (n - 1)) / (n - 2)) := fun i => by
    rw [payment, hmean, hvar]
  have hq : ∀ i, payment c γ m i = (c / n * S + γ / 2 * (S ^ 2 / (n * (n - 1)) -
      (Q - S ^ 2 / (n - 1)) / (n - 2))) +
      (γ / 2 * (-(2 * S) / (n - 1) - 2 * S / ((n - 1) * (n - 2)))) * m i +
      (γ / 2 * (n / (n - 1) + n / ((n - 1) * (n - 2)))) * m i ^ 2 := fun i => by
    rw [hp]
    field_simp
    ring
  simp only [hq, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [← hnd, ← hS, ← hQ]
  field_simp
  ring

-- The derivative of the payment of agent `i` in the own message.
private theorem hasDerivAt_payment (c γ : ℝ) (m : ι → ℝ) (i : ι) :
    HasDerivAt (fun a => payment c γ (Function.update m i a) i)
      (c / Fintype.card ι + γ * ((Fintype.card ι - 1) / Fintype.card ι) * (m i - meanOthers m i))
      (m i) := by
  have hmean : ∀ a, meanOthers (Function.update m i a) i = meanOthers m i := fun a => by
    rw [meanOthers, meanOthers]
    congr 1
    exact sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _
  have hvar : ∀ a, varianceOthers (Function.update m i a) i = varianceOthers m i := fun a => by
    rw [varianceOthers, varianceOthers, hmean]
    congr 1
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have hsum : ∀ a, ∑ j, Function.update m i a j = a + ∑ j ∈ univ.erase i, m j := fun a => by
    rw [← Finset.add_sum_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _
  have e : (fun a => payment c γ (Function.update m i a) i) = fun a =>
      c / Fintype.card ι * (a + ∑ j ∈ univ.erase i, m j) +
        γ / 2 * ((Fintype.card ι - 1) / Fintype.card ι * (a - meanOthers m i) ^ 2 -
          varianceOthers m i) := by
    funext a
    rw [payment, hmean, hvar, hsum, Function.update_self]
  rw [e]
  have h1 := ((hasDerivAt_id' (m i)).add_const (∑ j ∈ univ.erase i, m j)).const_mul
    (c / Fintype.card ι)
  have h2 := ((((hasDerivAt_id' (m i)).sub_const (meanOthers m i)).fun_pow 2).const_mul
    (((Fintype.card ι : ℝ) - 1) / Fintype.card ι)).sub_const (varianceOthers m i)
  refine (h1.fun_add (h2.const_mul (γ / 2))).congr_deriv ?_
  push_cast
  ring

-- For a function that is quasiconcave on the points with nonnegative coordinates and has the
-- derivative `D` at such a point `z`: if its value at another such point `z'` is at least that at
-- `z`, then `D (z' - z) ≥ 0`.
private theorem gradient_nonneg {v : ℝ × ℝ → ℝ}
    (hv : QuasiconcaveOn ℝ (Set.Ici 0 ×ˢ Set.Ici 0) v) {z z' : ℝ × ℝ} {D : ℝ × ℝ →L[ℝ] ℝ}
    (hD : HasFDerivAt v D z) (hz : z ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
    (hz' : z' ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (h : v z ≤ v z') : 0 ≤ D (z' - z) := by
  by_contra! hneg
  have hd : HasDerivAt (fun τ : ℝ => v (z + τ • (z' - z))) (D (z' - z)) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => z + τ • (z' - z)) (z' - z) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (z' - z)).const_add z
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun τ : ℝ => z + τ • (z' - z)) ?_ h1
    simpa using hD
  have hlt : ∀ᶠ τ in 𝓝[>] (0 : ℝ), v (z + τ • (z' - z)) < v z := by
    have := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).1
      (hd.hasDerivWithinAt (s := Set.Ioi 0))
    filter_upwards [this.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with τ h1 h2
    have h2 : 0 < τ := h2
    simp only [slope_def_field, sub_zero, zero_smul, add_zero] at h1
    have := (div_neg_iff.1 h1).resolve_left fun h => h.2.not_gt h2
    linarith [this.1]
  obtain ⟨τ, h1, h2, h3⟩ := (hlt.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hconv := hv (v z) ⟨hz, le_rfl⟩ ⟨hz', h⟩ (sub_nonneg.2 h3.le) h2.le (sub_add_cancel 1 τ)
  have e : (1 - τ) • z + τ • z' = z + τ • (z' - z) := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [e] at hconv
  exact hconv.2.not_gt h1

/-- **Budget balance and welfare in the Groves–Ledyard mechanism.** There are $n \ge 3$ agents with
endowments $w_i$ of a private good, which are arbitrary real numbers, and utilities $u_i(x_i, y)$
of private consumption $x_i \ge 0$ and the level $y \ge 0$ of a public good, which costs $c$ per
unit. We take the consumption set to be the closed nonnegative quadrant. Each $u_i$ is continuous
and quasiconcave on $\{x_i \ge 0, y \ge 0\}$. Agent $i$ sends $m_i \in \mathbb{R}$; then $y =
\sum_j m_j$, and with $\mu_{-i} = \frac{1}{n - 1} \sum_{j \ne i} m_j$ and $\sigma^2_{-i} =
\frac{1}{n - 2} \sum_{j \ne i} (m_j - \mu_{-i})^2$ agent $i$ pays

$$t_i(m) = \frac{c}{n}\, y +
  \frac{\gamma}{2} \Bigl[\frac{n - 1}{n} (m_i - \mu_{-i})^2 - \sigma^2_{-i}\Bigr]$$

and consumes $x_i = w_i - t_i(m)$. Here $c$ and $\gamma$ are any real numbers.

1. For all messages $m$, $\sum_i t_i(m) = c\, y$.

Let $m^*$ be a Nash equilibrium: all $x_i^* \ge 0$ and $y^* \ge 0$, and no agent gains by another
message for which the own private consumption and the level of the public good are nonnegative. Let
$y^* > 0$ and $x_i^* > 0$ for every $i$, and let $u_i$ be differentiable at $(x_i^*, y^*)$ with
$\partial u_i / \partial x_i > 0$ there. Then:

2. with the partial derivatives at $(x_i^*, y^*)$,

   $$\sum_i \frac{\partial u_i / \partial y}{\partial u_i / \partial x_i} = c;$$

3. $\sum_i x_i^* + c\, y^* = \sum_i w_i$;
4. the allocation $(x^*, y^*)$ is Pareto optimal: there are no $x_i \ge 0$ and $y \ge 0$ with
   $\sum_i x_i + c\, y \le \sum_i w_i$ and $u_i(x_i, y) \ge u_i(x_i^*, y^*)$ for every $i$, with
   strict inequality for some $i$.

Source: [T. Groves and J. Ledyard, *Optimal allocation of public goods: a solution to the free rider
problem*](https://doi.org/10.2307/1912672) (not read; unverified). -/
theorem samuelson_and_pareto (hn : 3 ≤ Fintype.card ι) {c γ : ℝ} {w : ι → ℝ}
    {u : ι → ℝ × ℝ → ℝ} (hc : ∀ i, ContinuousOn (u i) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hq : ∀ i, QuasiconcaveOn ℝ (Set.Ici 0 ×ˢ Set.Ici 0) (u i)) :
    (∀ m : ι → ℝ, ∑ i, payment c γ m i = c * ∑ j, m j) ∧
      ∀ m : ι → ℝ, IsNash c γ w u m → 0 < ∑ j, m j → (∀ i, 0 < (bundle c γ w m i).1) →
        (∀ i, DifferentiableAt ℝ (u i) (bundle c γ w m i)) →
        (∀ i, 0 < deriv (fun x => u i (x, ∑ j, m j)) (bundle c γ w m i).1) →
          ∑ i, deriv (fun y => u i ((bundle c γ w m i).1, y)) (∑ j, m j) /
              deriv (fun x => u i (x, ∑ j, m j)) (bundle c γ w m i).1 = c ∧
            ∑ i, (bundle c γ w m i).1 + c * ∑ j, m j = ∑ i, w i ∧
            ¬ ∃ (x : ι → ℝ) (y : ℝ), (∀ i, 0 ≤ x i) ∧ 0 ≤ y ∧ ∑ i, x i + c * y ≤ ∑ i, w i ∧
              (∀ i, u i (bundle c γ w m i) ≤ u i (x i, y)) ∧
                ∃ i, u i (bundle c γ w m i) < u i (x i, y) := by
  refine ⟨sum_payment hn c γ, fun m hm hy hx hd hux => ?_⟩
  have h3 : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  set y₀ := ∑ j, m j with hy₀
  set x₀ : ι → ℝ := fun i => (bundle c γ w m i).1 with hx₀
  have hb : ∀ i, bundle c γ w m i = (x₀ i, y₀) := fun i => rfl
  choose D hD using hd
  have e1 : ∀ i, deriv (fun x => u i (x, y₀)) (x₀ i) = D i (1, 0) := fun i =>
    ((hD i).comp_hasDerivAt (x₀ i)
      ((hasDerivAt_id (x₀ i)).prodMk (hasDerivAt_const (x₀ i) y₀))).deriv
  have e2 : ∀ i, deriv (fun y => u i (x₀ i, y)) y₀ = D i (0, 1) := fun i =>
    ((hD i).comp_hasDerivAt y₀ ((hasDerivAt_const y₀ (x₀ i)).prodMk (hasDerivAt_id y₀))).deriv
  have hlin : ∀ i a b, D i (a, b) = a * D i (1, 0) + b * D i (0, 1) := fun i a b => by
    have : ((a, b) : ℝ × ℝ) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hux' : ∀ i, 0 < D i (1, 0) := fun i => e1 i ▸ hux i
  -- The marginal rate of substitution equals the marginal payment.
  have hmrs : ∀ i, D i (0, 1) / D i (1, 0) = c / Fintype.card ι +
      γ * ((Fintype.card ι - 1) / Fintype.card ι) * (m i - meanOthers m i) := fun i => by
    have hp := hasDerivAt_payment c γ m i
    have hs : HasDerivAt (fun a => ∑ j, Function.update m i a j) 1 (m i) := by
      have e : (fun a => ∑ j, Function.update m i a j) = fun a => a + ∑ j ∈ univ.erase i, m j := by
        funext a
        rw [← Finset.add_sum_erase _ _ (mem_univ i), Function.update_self]
        congr 1
        exact sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _
      rw [e]
      exact (hasDerivAt_id' (m i)).add_const _
    have hbd : HasDerivAt (fun a => bundle c γ w (Function.update m i a) i) (-(c / Fintype.card ι +
        γ * ((Fintype.card ι - 1) / Fintype.card ι) * (m i - meanOthers m i)), 1) (m i) :=
      (hp.const_sub (w i)).prodMk hs
    have hself : bundle c γ w (Function.update m i (m i)) i = bundle c γ w m i := by
      rw [Function.update_eq_self]
    have hcomp : HasDerivAt (fun a => u i (bundle c γ w (Function.update m i a) i))
        (D i (-(c / Fintype.card ι +
          γ * ((Fintype.card ι - 1) / Fintype.card ι) * (m i - meanOthers m i)), 1)) (m i) :=
      HasFDerivAt.comp_hasDerivAt (m i) (hself ▸ hD i) hbd
    have hloc : IsLocalMax (fun a => u i (bundle c γ w (Function.update m i a) i)) (m i) := by
      have hc1 := (continuous_fst.continuousAt.comp hbd.continuousAt).eventually
        (lt_mem_nhds (show 0 < (bundle c γ w (Function.update m i (m i)) i).1 from hself ▸ hx i))
      have hc2 := (continuous_snd.continuousAt.comp hbd.continuousAt).eventually
        (lt_mem_nhds (show 0 < (bundle c γ w (Function.update m i (m i)) i).2 from hself ▸ hy))
      filter_upwards [hc1, hc2] with a h1 h2
      simp only [hself]
      exact (hm i).2 a (le_of_lt h1) (le_of_lt h2)
    have h0 := hloc.hasDerivAt_eq_zero hcomp
    rw [hlin] at h0
    rw [div_eq_iff (hux' i).ne']
    linarith
  have hsam : ∑ i, D i (0, 1) / D i (1, 0) = c := by
    simp only [hmrs, sum_add_distrib, ← mul_sum, sum_sub_meanOthers hn, mul_zero, add_zero,
      sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ c hn0
  have hfeas : ∑ i, x₀ i + c * y₀ = ∑ i, w i := by
    simp only [hx₀, bundle, sum_sub_distrib, sum_payment hn]
    ring
  refine ⟨?_, hfeas, ?_⟩
  · refine Eq.trans ?_ hsam
    exact sum_congr rfl fun i _ => congrArg₂ (· / ·) (e2 i) (e1 i)
  rintro ⟨x, y, hx', hy', hfeas', hle, i₀, hlt⟩
  -- In units of the private good, every agent's bundle costs at least as much as before.
  have hge : ∀ i, 0 ≤ x i - x₀ i + D i (0, 1) / D i (1, 0) * (y - y₀) := fun i => by
    have h := gradient_nonneg (hq i) (hD i) ⟨(hx i).le, hy.le⟩
      (show (x i, y) ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) from ⟨hx' i, hy'⟩) (hle i)
    rw [show (x i, y) - bundle c γ w m i = (x i - x₀ i, y - y₀) from rfl, hlin] at h
    have h' := div_nonneg h (hux' i).le
    rwa [add_div, mul_div_cancel_right₀ _ (hux' i).ne', mul_div_assoc, mul_comm (y - y₀)] at h'
  have hgt : 0 < x i₀ - x₀ i₀ + D i₀ (0, 1) / D i₀ (1, 0) * (y - y₀) := by
    refine (hge i₀).lt_of_ne fun h0 => ?_
    -- Move the better bundle towards a point below the tangent line.
    have hcont : Tendsto
        (fun τ : ℝ => u i₀ ((1 - τ) * x i₀ + τ * (x₀ i₀ / 2), (1 - τ) * y + τ * y₀))
        (𝓝[Set.Icc 0 1] 0) (𝓝 (u i₀ (x i₀, y))) := by
      have hc0 : ContinuousWithinAt (fun τ : ℝ =>
          (((1 - τ) * x i₀ + τ * (x₀ i₀ / 2), (1 - τ) * y + τ * y₀) : ℝ × ℝ)) (Set.Icc 0 1) 0 :=
        (by fun_prop : Continuous fun τ : ℝ =>
          (((1 - τ) * x i₀ + τ * (x₀ i₀ / 2), (1 - τ) * y + τ * y₀) : ℝ × ℝ)).continuousWithinAt
      have hc1 := (hc i₀ (x i₀, y) ⟨hx' i₀, hy'⟩)
      have := ContinuousWithinAt.comp (x := (0 : ℝ)) (t := Set.Ici 0 ×ˢ Set.Ici 0)
        (g := u i₀) (by simpa using hc1) hc0 (fun τ hτ => ?_)
      · simpa [ContinuousWithinAt, Function.comp_def] using this
      · exact ⟨add_nonneg (mul_nonneg (sub_nonneg.2 hτ.2) (hx' i₀))
          (mul_nonneg hτ.1 (half_pos (hx i₀)).le),
          add_nonneg (mul_nonneg (sub_nonneg.2 hτ.2) hy') (mul_nonneg hτ.1 hy.le)⟩
    have hev := hcont.eventually (lt_mem_nhds hlt)
    have hpos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), u i₀ (bundle c γ w m i₀) <
        u i₀ ((1 - τ) * x i₀ + τ * (x₀ i₀ / 2), (1 - τ) * y + τ * y₀) := by
      have h1 : 𝓝[Set.Ioo 0 1] (0 : ℝ) ≤ 𝓝[Set.Icc 0 1] 0 :=
        nhdsWithin_mono _ Set.Ioo_subset_Icc_self
      rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at h1
      exact h1 hev
    obtain ⟨τ, h1, h2, h3⟩ := (hpos.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    have hin : (((1 - τ) * x i₀ + τ * (x₀ i₀ / 2), (1 - τ) * y + τ * y₀) : ℝ × ℝ) ∈
        Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) :=
      ⟨add_nonneg (mul_nonneg (sub_nonneg.2 h3.le) (hx' i₀))
          (mul_nonneg h2.le (half_pos (hx i₀)).le),
        add_nonneg (mul_nonneg (sub_nonneg.2 h3.le) hy') (mul_nonneg h2.le hy.le)⟩
    have h := gradient_nonneg (hq i₀) (hD i₀) ⟨(hx i₀).le, hy.le⟩ hin h1.le
    rw [show (((1 - τ) * x i₀ + τ * (x₀ i₀ / 2), (1 - τ) * y + τ * y₀) : ℝ × ℝ) -
      bundle c γ w m i₀ = ((1 - τ) * (x i₀ - x₀ i₀) - τ * (x₀ i₀ / 2), (1 - τ) * (y - y₀)) from
        Prod.ext (by change _ - x₀ i₀ = _; simp only; ring) (by change _ - y₀ = _; simp only; ring),
      hlin] at h
    have h' := div_nonneg h (hux' i₀).le
    rw [add_div, mul_div_cancel_right₀ _ (hux' i₀).ne'] at h'
    have e : (1 - τ) * (y - y₀) * D i₀ (0, 1) / D i₀ (1, 0) =
        (1 - τ) * (D i₀ (0, 1) / D i₀ (1, 0) * (y - y₀)) := by ring
    rw [e] at h'
    have : 0 < τ * (x₀ i₀ / 2) := mul_pos h2 (half_pos (hx i₀))
    have h5 : (1 - τ) * (x i₀ - x₀ i₀) + (1 - τ) * (D i₀ (0, 1) / D i₀ (1, 0) * (y - y₀)) = 0 := by
      rw [← mul_add, ← h0, mul_zero]
    linarith
  have hsum := sum_lt_sum (fun i (_ : i ∈ univ) => hge i) ⟨i₀, mem_univ _, hgt⟩
  simp only [sum_const_zero, sum_add_distrib, sum_sub_distrib, ← sum_mul, hsam] at hsum
  linarith

end Domains.Economics.GrovesLedyard
