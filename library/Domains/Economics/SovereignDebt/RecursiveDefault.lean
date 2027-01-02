/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recursive sovereign default with one-period bonds

The government can repay and trade bonds or enter exclusion. A repayment policy records
an optimizer conditional on repayment, even in states where default is better. The actual
policy repays on ties. Lenders receive one on repayment and nothing on default.
-/

@[expose] public noncomputable section

open Set

namespace SovereignDebt

/-- **Sovereign default economy.** Endowments form a finite positive Markov chain. The
borrower discounts utility at `β ∈ (0, 1)`. Utility is continuous, strictly increasing
and strictly concave on nonnegative consumption. The government trades one-period bonds
in a compact set containing zero. Negative holdings denote debt. Default gives positive
output no larger than the endowment, with a probability `θ ∈ [0, 1]` of re-entry at zero
holdings next period. Risk-neutral lenders face a positive net risk-free rate `r`.

Source: Eaton and Gersovitz (1981), *Debt with Potential Repudiation: Theoretical and
Empirical Analysis*, Review of Economic Studies 48(2), 289–309, DOI 10.2307/2296886
(not read; unverified)

Source: Arellano (2008), *Default Risk and Income Fluctuations in Emerging Economies*,
American Economic Review 98(3), 690–712, DOI 10.1257/aer.98.3.690 (not read; unverified) -/
structure Economy where
  /-- Possible endowments. -/
  Y : Finset ℝ
  /-- At least one state is possible. -/
  nonempty : Y.Nonempty
  /-- Every endowment is positive. -/
  positive : ∀ y ∈ Y, 0 < y
  /-- Available signed bond holdings. -/
  B : Set ℝ
  /-- The bond set is compact. -/
  compact : IsCompact B
  /-- Zero debt and assets are admissible at re-entry. -/
  zero : (0 : ℝ) ∈ B
  /-- Transition probability from the first endowment to the second. -/
  prob : Y → Y → ℝ
  /-- Each transition has nonnegative weight. -/
  nonneg : ∀ y z, 0 ≤ prob y z
  /-- The probabilities out of each state sum to one. -/
  total : ∀ y, ∑ z, prob y z = 1
  /-- Government discount factor. -/
  β : ℝ
  /-- The government discounts future utility strictly. -/
  discount : β ∈ Ioo 0 1
  /-- Net risk-free rate. -/
  r : ℝ
  /-- The net rate is positive. -/
  rate : 0 < r
  /-- Probability of re-entry. Zero means permanent exclusion. -/
  θ : ℝ
  /-- Both endpoints are allowed. -/
  entry : θ ∈ Icc 0 1
  /-- Output while excluded. -/
  h : Y → ℝ
  /-- Exclusion leaves positive output at most equal to the endowment. -/
  output : ∀ y, h y ∈ Ioc 0 y.val
  /-- Per-period utility, used on nonnegative consumption. -/
  u : ℝ → ℝ
  /-- Utility is continuous, including at zero. -/
  continuous : ContinuousOn u (Ici 0)
  /-- More consumption strictly improves utility. -/
  increasing : StrictMonoOn u (Ici 0)
  /-- Utility is strictly concave on the consumption domain. -/
  concave : StrictConcaveOn ℝ (Ici 0) u

/-- A candidate price, two finite continuation values, and a conditional repayment choice
for each state of a sovereign default economy. Optimality is imposed at equilibrium. -/
structure Schedule (E : Economy) where
  /-- Price given next holdings and the current endowment. -/
  q : E.B → E.Y → ℝ
  /-- No bond price is negative. -/
  q_nonneg : ∀ a y, 0 ≤ q a y
  /-- Value with market access and a choice between repayment and default. -/
  access : E.B → E.Y → ℝ
  /-- Value upon default, independent of current debt. -/
  exclusion : E.Y → ℝ
  /-- Proposed next holdings conditional on repayment, absent if repayment is infeasible. -/
  next : E.B → E.Y → Option E.B

namespace Schedule

variable {E : Economy} (s : Schedule E)

/-- Consumption from repaying at current holdings `b` and choosing next holdings `a`.
Negative `b` is debt falling due. Negative `a` is new borrowing, with proceeds
`-s.q a y * a.val` that may be zero. -/
def consumption (b : E.B) (y : E.Y) (a : E.B) : ℝ := y.val + b.val - s.q a y * a.val

/-- Choices of next holdings that leave nonnegative consumption after repayment. -/
def feasible (b : E.B) (y : E.Y) : Set E.B := {a | 0 ≤ s.consumption b y a}

/-- The return from a repayment choice is current utility plus discounted expected access
value. Only choices with nonnegative consumption enter the repayment problem. -/
def score (b : E.B) (y : E.Y) (a : E.B) : ℝ :=
  E.u (s.consumption b y a) + E.β * ∑ z, E.prob y z * s.access a z

/-- Repayment value as an extended-real supremum over feasible next holdings. It is minus
infinity on an empty menu. A conditional optimizer must attain it on a nonempty menu. -/
def repayment (b : E.B) (y : E.Y) : EReal :=
  ⨆ a ∈ s.feasible b y, (s.score b y a : EReal)

/-- A conditional repayment policy reports infeasibility or selects a feasible maximizer. -/
def OptimalAt (b : E.B) (y : E.Y) : Prop :=
  match s.next b y with
  | none => s.feasible b y = ∅
  | some a => a ∈ s.feasible b y ∧ IsMaxOn (s.score b y) (s.feasible b y) a

/-- Endowments at which exclusion strictly dominates repayment at current holdings `b`. -/
def defaultSet (b : E.B) : Set E.Y := {y | s.repayment b y < (s.exclusion y : EReal)}

open Classical in
/-- The actual bond policy defaults (`none`) in the strict default set and otherwise uses
the conditional repayment choice, including at equality. -/
def policy (b : E.B) (y : E.Y) : Option E.B :=
  if y ∈ s.defaultSet b then none else s.next b y

/-- Repayment has value minus infinity exactly when no choice of next holdings gives
nonnegative consumption. This holds even for a candidate with no optimal policy.
It is a corollary of Mathlib's `iSup₂_eq_bot` and `EReal.coe_ne_bot`. -/
theorem repayment_eq_bot_iff (b : E.B) (y : E.Y) :
    s.repayment b y = ⊥ ↔ ¬∃ a, 0 ≤ y.val + b.val - s.q a y * a.val := by
  rw [repayment, iSup₂_eq_bot]
  simp [feasible, consumption]

/-- **Conditional repayment maximum.** At any state, optimality means either no feasible
choice and value minus infinity, or a chosen next holding attaining the repayment value
with nonnegative consumption. The second case is required even if default is preferred. -/
theorem optimalAt_iff (b : E.B) (y : E.Y) :
    s.OptimalAt b y ↔
      (s.next b y = none ∧ s.repayment b y = ⊥) ∨
      ∃ a, s.next b y = some a ∧ 0 ≤ y.val + b.val - s.q a y * a.val ∧
        s.repayment b y = ((E.u (y.val + b.val - s.q a y * a.val) +
          E.β * ∑ z, E.prob y z * s.access a z : ℝ) : EReal) := by
  unfold OptimalAt
  cases h : s.next b y with
  | none =>
    simp only [repayment_eq_bot_iff, true_and, reduceCtorEq, false_and, exists_false, or_false]
    exact Set.eq_empty_iff_forall_notMem.trans not_exists.symm
  | some a =>
    simp only [reduceCtorEq, false_and, false_or, Option.some.injEq, exists_eq_left']
    change a ∈ s.feasible b y ∧ IsMaxOn _ _ _ ↔ a ∈ s.feasible b y ∧
      s.repayment b y = (s.score b y a : EReal)
    apply and_congr_right
    intro ha
    rw [isMaxOn_iff]
    constructor
    · intro hm
      exact le_antisymm (iSup₂_le fun c hc => EReal.coe_le_coe_iff.mpr (hm c hc))
        (le_biSup (fun i => (s.score b y i : EReal)) ha)
    · intro he c hc
      exact EReal.coe_le_coe_iff.mp ((le_biSup (fun i => (s.score b y i : EReal)) hc).trans_eq he)

/-- **Strict default test.** With a conditional optimizer, default occurs precisely when
every feasible repayment return is strictly below the value of exclusion. This includes
the case of no feasible repayment. -/
theorem default_iff (b : E.B) (y : E.Y) (ho : s.OptimalAt b y) :
    y ∈ s.defaultSet b ↔ ∀ a ∈ s.feasible b y, s.score b y a < s.exclusion y := by
  change s.repayment b y < (s.exclusion y : EReal) ↔ _
  constructor
  · intro h a ha
    exact EReal.coe_lt_coe_iff.mp ((le_biSup (fun i => (s.score b y i : EReal)) ha).trans_lt h)
  · intro h
    rcases (s.optimalAt_iff b y).mp ho with ⟨-, he⟩ | ⟨a, -, ha, he⟩
    · rw [he]; exact EReal.bot_lt_coe _
    · rw [he]; exact EReal.coe_lt_coe_iff.mpr (h a ha)

/-- **Default and repayment policy.** Given a conditional optimizer, the actual decision
is default exactly when the repayment value is strictly below exclusion. Whenever repayment
is weakly better, including a tie, the policy chooses a feasible maximizing bond position. -/
theorem policy_spec (b : E.B) (y : E.Y) (ho : s.OptimalAt b y) :
    (s.policy b y = none ↔ s.repayment b y < (s.exclusion y : EReal)) ∧
    ((s.exclusion y : EReal) ≤ s.repayment b y →
      ∃ a, s.policy b y = some a ∧ a ∈ s.feasible b y ∧
        s.repayment b y = (s.score b y a : EReal)) := by
  by_cases hd : y ∈ s.defaultSet b
  · have hlt : s.repayment b y < (s.exclusion y : EReal) := hd
    exact ⟨iff_of_true (by simp [policy, hd]) hlt, fun h => (hlt.not_ge h).elim⟩
  have hle : (s.exclusion y : EReal) ≤ s.repayment b y := le_of_not_gt hd
  rcases (s.optimalAt_iff b y).mp ho with ⟨-, he⟩ | ⟨a, ha, hfeas, he⟩
  · exact ((EReal.bot_lt_coe _).not_ge (hle.trans_eq he)).elim
  · have hp : s.policy b y = some a := by simp [policy, hd, ha]
    exact ⟨iff_of_false (by simp [hp]) hle.not_gt, fun _ => ⟨a, hp, hfeas, he⟩⟩

/-- Value delivered by the actual policy, using the exclusion value on default. -/
def realized (b : E.B) (y : E.Y) : ℝ :=
  (s.policy b y).elim (s.exclusion y) (s.score b y)

/-- **Value with the option to default.** Given a conditional optimizer, the realized
value is the larger of repayment and exclusion, even when the repayment menu is empty. -/
theorem realized_eq_max (b : E.B) (y : E.Y) (ho : s.OptimalAt b y) :
    (s.realized b y : EReal) = max (s.repayment b y) (s.exclusion y : EReal) := by
  obtain ⟨hd, hr⟩ := s.policy_spec b y ho
  unfold realized
  rcases lt_or_ge (s.repayment b y) (s.exclusion y : EReal) with h | h
  · rw [hd.mpr h, max_eq_right h.le]; rfl
  · obtain ⟨a, ha, -, he⟩ := hr h
    rw [ha, max_eq_left h, he]; rfl

/-- Current utility in exclusion plus the discounted mixture of next period's expected
values after re-entry at zero holdings or continued exclusion. -/
def exclusionReturn (y : E.Y) : ℝ :=
  E.u (E.h y) + E.β * (E.θ * (∑ z, E.prob y z * s.access ⟨0, E.zero⟩ z) +
    (1 - E.θ) * ∑ z, E.prob y z * s.exclusion z)

/-- **Value of default.** Mixing re-entry and continued exclusion state by state gives
the exclusion return, including permanent exclusion at `θ = 0`. -/
theorem exclusionReturn_eq (y : E.Y) :
    s.exclusionReturn y = E.u (E.h y) + E.β * ∑ z, E.prob y z *
      (E.θ * s.access ⟨0, E.zero⟩ z + (1 - E.θ) * s.exclusion z) := by
  unfold exclusionReturn
  congr 2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

open Classical in
/-- The probability of default next period, conditional on endowment `y` today and a
bond position `a` carried into the next period. -/
def probability (a : E.B) (y : E.Y) : ℝ :=
  ∑ z, if z ∈ s.defaultSet a then E.prob y z else 0

open Classical in
/-- Expected receipts per unit of face value for risk-neutral lenders, who receive one
outside the default set and zero in it. -/
def receipts (a : E.B) (y : E.Y) : ℝ := ∑ z with z ∉ s.defaultSet a, E.prob y z

open Classical in
/-- **Default probability.** The sum of transition probabilities into the default set lies
in `[0,1]`, and expected lender receipts equal one minus this probability. -/
theorem probability_spec (a : E.B) (y : E.Y) :
    s.probability a y = (∑ z with z ∈ s.defaultSet a, E.prob y z) ∧
    s.probability a y ∈ Icc 0 1 ∧ s.receipts a y = 1 - s.probability a y := by
  have h : s.probability a y = ∑ z with z ∈ s.defaultSet a, E.prob y z :=
    (Finset.sum_filter _ _).symm
  have hsum : s.probability a y + s.receipts a y = 1 := by
    rw [h, receipts, Finset.sum_filter_add_sum_filter_not, E.total]
  have hn : 0 ≤ s.receipts a y := Finset.sum_nonneg fun z _ => E.nonneg y z
  refine ⟨h, ⟨?_, by linarith⟩, by linarith⟩
  rw [h]
  exact Finset.sum_nonneg fun z _ => E.nonneg y z

/-- **Break-even price.** Expected receipts cover the gross risk-free return on the
purchase price exactly when the price is the survival probability divided by `1 + r`.
This permits a zero price when default is certain. -/
theorem breakEven_iff (a : E.B) (y : E.Y) :
    (1 + E.r) * s.q a y = s.receipts a y ↔
      s.q a y = (1 - s.probability a y) / (1 + E.r) := by
  rw [(s.probability_spec a y).2.2, eq_div_iff (add_pos zero_lt_one E.rate).ne', mul_comm]

/-- **Recursive default equilibrium.** At every state the conditional repayment policy is
optimal, access and exclusion values reproduce their respective returns, and lenders break
even on each choice of new holdings. This is a fixed-point condition on a given schedule.

Source: Arellano (2008), *Default Risk and Income Fluctuations in Emerging Economies*,
American Economic Review 98(3), 690–712, DOI 10.1257/aer.98.3.690 (not read; unverified) -/
def IsEquilibrium : Prop :=
  (∀ b y, s.OptimalAt b y) ∧ (∀ b y, s.access b y = s.realized b y) ∧
  (∀ y, s.exclusion y = s.exclusionReturn y) ∧
  ∀ a y, (1 + E.r) * s.q a y = s.receipts a y

/-- **Attainment on a nonempty repayment menu.** At equilibrium, for every current
holding and endowment admitting repayment, some feasible next holding is selected by the
conditional policy. Its return equals the repayment value and dominates the return on
every feasible choice, whether or not the government actually defaults. -/
theorem IsEquilibrium.repayment_maximum {s : Schedule E} (he : s.IsEquilibrium)
    (b : E.B) (y : E.Y) (hf : ∃ a, 0 ≤ y.val + b.val - s.q a y * a.val) :
    ∃ a, s.next b y = some a ∧ 0 ≤ y.val + b.val - s.q a y * a.val ∧
      s.repayment b y = (s.score b y a : EReal) ∧
      ∀ c, 0 ≤ y.val + b.val - s.q c y * c.val → s.score b y c ≤ s.score b y a := by
  rcases (s.optimalAt_iff b y).mp (he.1 b y) with ⟨-, h⟩ | ⟨a, hn, ha, hv⟩
  · exact ((s.repayment_eq_bot_iff b y).mp h hf).elim
  refine ⟨a, hn, ha, hv, fun c hc => ?_⟩
  apply EReal.coe_le_coe_iff.mp
  have hub := le_biSup (fun i => (s.score b y i : EReal)) (show c ∈ s.feasible b y from hc)
  exact hub.trans_eq hv

/-- **Bellman and pricing equations.** A candidate schedule is a recursive equilibrium
if and only if access takes the maximum of repayment and default, the repayment choice
is absent with value minus infinity or is feasible and attains the maximum, default
satisfies the re-entry recursion, and all prices discount the probability of repayment.
These conditions apply at every holding and endowment, including states off the path. -/
theorem isEquilibrium_iff :
    s.IsEquilibrium ↔
      (∀ b y, (s.access b y : EReal) = max (s.repayment b y) (s.exclusion y : EReal)) ∧
      (∀ b y, (s.next b y = none ∧ s.repayment b y = ⊥) ∨
        ∃ a, s.next b y = some a ∧ 0 ≤ y.val + b.val - s.q a y * a.val ∧
          s.repayment b y = ((E.u (y.val + b.val - s.q a y * a.val) +
            E.β * ∑ z, E.prob y z * s.access a z : ℝ) : EReal)) ∧
      (∀ y, s.exclusion y = E.u (E.h y) + E.β * ∑ z, E.prob y z *
        (E.θ * s.access ⟨0, E.zero⟩ z + (1 - E.θ) * s.exclusion z)) ∧
      ∀ a y, s.q a y = (1 - s.probability a y) / (1 + E.r) := by
  simp only [IsEquilibrium, ← s.optimalAt_iff, s.exclusionReturn_eq, s.breakEven_iff]
  constructor
  · rintro ⟨ho, hv, he⟩
    exact ⟨fun b y => by rw [hv, s.realized_eq_max b y (ho b y)], ho, he⟩
  · rintro ⟨hv, ho, he⟩
    refine ⟨ho, fun b y => EReal.coe_eq_coe_iff.mp ?_, he⟩
    rw [hv, s.realized_eq_max b y (ho b y)]

end Schedule

end SovereignDebt
