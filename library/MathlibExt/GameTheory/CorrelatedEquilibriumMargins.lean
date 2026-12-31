/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CorrelatedEquilibriumLPTests
public import MathlibExt.GameTheory.BestReplyAlternative
public import MathlibExt.GameTheory.EmpiricalDeviationsMixed
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Obedience margins in standard equality form

The correlated equilibria of a finite game are cut out of the simplex by linear inequalities, one
for each player, recommendation and switch. Written with one slack variable per inequality, the
margin of obeying the recommendation, they become a linear system in standard equality form, the
form a linear-programming solver takes.

* `obedienceMargin`: the margin $z_{ijk}(x) = \sum_t x_{(j,t)} (u_i(j,t) - u_i(k,t))$, with
  `obedienceMargin_eq_neg_sum_mul_switchGain` relating it to the gains of `IsCorrelatedEq`.
* `obedienceMargin_self`, `obedienceMargin_eq_zero_of_forall`,
  `obedienceMargin_eq_zero_of_marginal_eq_zero`: diagonal pairs, vectors vanishing where the
  recommendation is played, and recommendations of probability zero under a nonnegative vector give
  zero margins.
* `isCorrelatedEq_iff_exists_margins`: for rational payoffs, a vector is a correlated equilibrium
  if and only if it extends to a nonnegative solution of the equality system.
* `margins_unique`: for rational payoffs, the extension is unique.
* `mem_region_iff_exists_margins`: for rational payoffs, the region of the rational obedience
  constraints, the correlated equilibria (`LPTests.region_eq`), is the set of the vectors that
  extend to nonnegative solutions of the equality system; it is cut out of the simplex by
  $\sum_i |S_i|^2$ inequalities (`LPTests.card_obedienceRows`) and nonempty for nonempty strategy
  sets (`LPTests.region_nonempty`).

**Reading.** For a distribution on profiles, the margin $z_{ijk}$ is minus the expected gain of the
switch $j \to k$, so the correlated-equilibrium constraint is $z_{ijk} \ge 0$; for a signed vector
the identity compares linear forms. With no players, the empty profile is the
only profile, a correlated equilibrium gives it mass one, and there are no margins.

## References

* S. Hart and A. Mas-Colell, A simple adaptive procedure leading to correlated equilibrium,
  Econometrica 68 (2000).
-/

@[expose] public section

namespace MathlibExt.GameTheory.CorrelatedEquilibrium

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
  [∀ i, DecidableEq (S i)]

/-- **For a finite player set with decidable equality, finite strategy sets $S_i$, rational payoffs
$u_i$ on the profiles and a real vector $x$ on the profiles, the obedience margin of player $i$ for
the recommendation $j \in S_i$ and the switch $k \in S_i$ is
$z_{ijk}(x) = \sum_{t \in S_{-i}} x_{(j,t)} \bigl(u_i(j,t) - u_i(k,t)\bigr)$, where $(j, t)$ inserts
$j$ into the opponents' profile $t$ at coordinate $i$.** For a probability distribution $x$ it is
the unconditional expected payoff margin of obeying $j$ rather than switching to $k$; for a signed
vector $x$ it is a linear form.

Source: in substance, S. Hart and A. Mas-Colell, A simple adaptive procedure leading to correlated
equilibrium, Econometrica 68 (2000). Introduced here as notation. -/
noncomputable def obedienceMargin (u : ι → (∀ i, S i) → ℚ) (x : (∀ i, S i) → ℝ) (i : ι)
    (j k : S i) : ℝ :=
  ∑ t : StrategicGame.OpponentProfile S i, x ((Equiv.piSplitAt i S).symm (j, t)) *
    ((u i ((Equiv.piSplitAt i S).symm (j, t)) : ℝ) - u i ((Equiv.piSplitAt i S).symm (k, t)))

/-- **For a finite game with finitely many players with decidable equality, finite strategy sets
with decidable equality and rational payoffs $u_i$, every vector $x$ on profiles has obedience
margin $z_{ijk}(x) = -\sum_s x_s\, g_{ijk}(s)$, where $g_{ijk}$ is the gain from the switch
$j \to k$ for the costs $c_i = -u_i$ in the correlated-equilibrium constraints:
$g_{ijk}(s) = u_i(k, s_{-i}) - u_i(s)$ if $s_i = j$, and $0$ otherwise.**

Source: derived here. -/
theorem obedienceMargin_eq_neg_sum_mul_switchGain (u : ι → (∀ i, S i) → ℚ)
    (x : (∀ i, S i) → ℝ) (i : ι) (j k : S i) :
    obedienceMargin u x i j k = -∑ s, x s * switchGain (fun i s => -(u i s : ℝ)) i j k s := by
  rw [sum_mul_switchGain, ← sum_neg_distrib]
  unfold obedienceMargin
  refine sum_nbij' (fun t => (Equiv.piSplitAt i S).symm (j, t))
    (fun s => ((Equiv.piSplitAt i S) s).2) (fun t _ => ?_) (fun s _ => mem_univ _)
    (fun t _ => ?_) (fun s hs => ?_) (fun t _ => ?_)
  · simp [Equiv.piSplitAt_symm_apply]
  · simp
  · have hs : s i = j := (mem_filter.1 hs).2
    rw [← hs]
    exact (Equiv.piSplitAt i S).symm_apply_apply s
  · rw [StrategicGame.update_eq_piSplitAt_symm, Equiv.apply_symm_apply]
    ring

omit [∀ i, DecidableEq (S i)] in
/-- **For a finite game with finitely many players with decidable equality, finite strategy sets and
rational payoffs $u_i$, the obedience margin of every vector for a diagonal pair $j = k$ is $0$.**

Source: derived here. -/
theorem obedienceMargin_self (u : ι → (∀ i, S i) → ℚ) (x : (∀ i, S i) → ℝ) (i : ι) (j : S i) :
    obedienceMargin u x i j j = 0 := by
  simp [obedienceMargin]

omit [∀ i, DecidableEq (S i)] in
/-- **For a finite game with finitely many players with decidable equality, finite strategy sets and
rational payoffs $u_i$, if a vector $x$ vanishes on the profiles at which player $i$ plays $j$, its
obedience margins for the recommendation $j$ are $0$.**

Source: derived here. -/
theorem obedienceMargin_eq_zero_of_forall (u : ι → (∀ i, S i) → ℚ) (x : (∀ i, S i) → ℝ) (i : ι)
    (j : S i) (hx : ∀ s, s i = j → x s = 0) (k : S i) : obedienceMargin u x i j k = 0 := by
  refine sum_eq_zero fun t _ => ?_
  rw [hx _ (by simp [Equiv.piSplitAt_symm_apply]), zero_mul]

/-- **For a finite game with finitely many players with decidable equality, finite strategy sets
with decidable equality and rational payoffs $u_i$, if a nonnegative vector $x$ on profiles gives
the recommendation $j$ of player $i$ total mass $0$, its obedience margins for the recommendation
$j$ are $0$.**

Source: derived here. -/
theorem obedienceMargin_eq_zero_of_marginal_eq_zero (u : ι → (∀ i, S i) → ℚ)
    {x : (∀ i, S i) → ℝ} (hx : ∀ s, 0 ≤ x s) (i : ι) (j k : S i)
    (h0 : EmpiricalJointLaw.marginal x i j = 0) : obedienceMargin u x i j k = 0 := by
  rw [obedienceMargin_eq_neg_sum_mul_switchGain,
    EmpiricalDeviations.sum_mul_switchGain_eq_zero_of_marginal_eq_zero
      (cost := fun i s => -(u i s : ℝ)) hx i j k h0, neg_zero]

/-- **For a finite game with finitely many players with decidable equality, finite strategy sets
with decidable equality and rational payoffs $u_i$, a real vector $x$ on profiles is a correlated
equilibrium for the costs $c_i = -u_i$ with error $0$ if and only if it extends to a nonnegative
solution $(x, z)$ of $\sum_s x_s = 1$ and $z_{ijk}(x) - z_{ijk} = 0$ for all players $i$ and
strategies $j, k$ of $i$.**

Source: in substance, S. Hart and A. Mas-Colell, A simple adaptive procedure leading to correlated
equilibrium, Econometrica 68 (2000). -/
theorem isCorrelatedEq_iff_exists_margins (u : ι → (∀ i, S i) → ℚ) (x : (∀ i, S i) → ℝ) :
    IsCorrelatedEq (fun i s => -(u i s : ℝ)) x 0 ↔
      (∀ s, 0 ≤ x s) ∧ ∑ s, x s = 1 ∧ ∃ z : (i : ι) → S i → S i → ℝ, (∀ i j k, 0 ≤ z i j k) ∧
        ∀ i j k, obedienceMargin u x i j k - z i j k = 0 := by
  constructor
  · rintro ⟨⟨h0, h1⟩, hce⟩
    refine ⟨h0, h1, fun i j k => obedienceMargin u x i j k, fun i j k => ?_,
      fun _ _ _ => sub_self _⟩
    change 0 ≤ obedienceMargin u x i j k
    rw [obedienceMargin_eq_neg_sum_mul_switchGain]
    linarith [hce i j k]
  · rintro ⟨h0, h1, z, hz, heq⟩
    refine ⟨⟨h0, h1⟩, fun i j k => ?_⟩
    have := heq i j k
    rw [obedienceMargin_eq_neg_sum_mul_switchGain] at this
    linarith [hz i j k]

omit [∀ i, DecidableEq (S i)] in
/-- **For a finite game with finitely many players with decidable equality, finite strategy sets and
rational payoffs $u_i$, two solutions $z, z'$ of the margin equations $z_{ijk}(x) - z_{ijk} = 0$ for
the same vector $x$ are equal.**

Source: derived here. -/
theorem margins_unique (u : ι → (∀ i, S i) → ℚ) (x : (∀ i, S i) → ℝ)
    {z z' : (i : ι) → S i → S i → ℝ} (hz : ∀ i j k, obedienceMargin u x i j k - z i j k = 0)
    (hz' : ∀ i j k, obedienceMargin u x i j k - z' i j k = 0) : z = z' := by
  funext i j k
  linarith [hz i j k, hz' i j k]

/-- **For a finite game with finitely many players with decidable equality, finite strategy sets
with decidable equality and rational payoffs $u_i$, a real vector $x$ on profiles lies in the region
of the rational obedience constraints if and only if $x \ge 0$, $\sum_s x_s = 1$ and some $z \ge 0$
solves $z_{ijk}(x) - z_{ijk} = 0$ for all players $i$ and strategies $j, k$ of $i$.**

Source: in substance, S. Hart and A. Mas-Colell, A simple adaptive procedure leading to correlated
equilibrium, Econometrica 68 (2000). -/
theorem mem_region_iff_exists_margins (u : ι → (∀ i, S i) → ℚ) (x : (∀ i, S i) → ℝ) :
    x ∈ LPTests.region u ↔
      (∀ s, 0 ≤ x s) ∧ ∑ s, x s = 1 ∧ ∃ z : (i : ι) → S i → S i → ℝ, (∀ i j k, 0 ≤ z i j k) ∧
        ∀ i j k, obedienceMargin u x i j k - z i j k = 0 := by
  rw [LPTests.region_eq]
  exact isCorrelatedEq_iff_exists_margins u x

end MathlibExt.GameTheory.CorrelatedEquilibrium
