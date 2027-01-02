/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.UCRL2ConfidenceSets

/-!
# The inner maximum of extended value iteration

Extended value iteration of UCRL2 maximizes $\sum_s q(s) u(s)$ over the laws $q$ within $\ell^1$
distance $\beta$ of a law $p$. The maximum moves as much probability as allowed,
$m = \min\{\beta/2, 1 - p(s_0)\}$, to a state $s_0$ of largest value and removes it from the states
of smallest value; when values tie, $s_0$ may also be among the states of smallest value, and its
net gain is then $m - r(s_0)$. With a threshold $v$ in place of a sorting, the removal $r$ takes all
of $p$ below $v$, part of it at $v$ and nothing above.

* `IsThresholdRemoval` and `exists_isThresholdRemoval`: the removal, and its existence for a law
  $p$ on a finite nonempty set and $0 \le m \le 1$.
* `bestNext_eq_of_isThresholdRemoval`: for a law $p$, $\beta \ge 0$, a state $s_0$ of largest value
  and a removal $r$ of $m = \min\{\beta/2, 1 - p(s_0)\}$, the law $p - r + m \mathbf{1}_{s_0}$
  attains the maximum.
* `exists_mem_lawsNear_eq_bestNext`, `exists_isEVIChoice`, `exists_isEVIChoice_empirical`:
  maximizing laws and greedy choices exist when every $p(\cdot \mid s, a)$ is a law with
  $\beta(s, a) \ge 0$ or is $0$ with $\beta(s, a) \ge 1$, and so for the empirical laws of UCRL2
  with $0 < \delta < 1$.
* `bddAbove_means`, `le_bestNext`: the best mean bounds every mean over the ball.

For a law $q'$ within distance $\beta$ of $p$ let $a = (p - q')^+$, $b = (q' - p)^+$ and
$\mu = \sum a = \sum b \le \beta/2$. Then $\sum (q' - p) V \le \sum a (V(s_0) - V)$ and
$\sum (q - p) V = \sum r (V(s_0) - V)$. If $\mu \le m$, then $(r - a)(v - V) \ge 0$ pointwise, which
gives the comparison; if $\mu > m$, then $m = 1 - p(s_0)$ and $r = p$ on the states with
$V < V(s_0)$.

## References

* T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*, Journal
  of Machine Learning Research 11 (2010), 1563–1600, Section 3.1 and Figure 2.
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.UCRL2

open RobustL1Ball (lawsNear)

universe u

variable {S : Type u} [Fintype S] [DecidableEq S]

/-- **Removal of mass $m$ from the states of smallest value: for a finite set $S$, vectors
$p, V : S \to \mathbb{R}$, $m, v \in \mathbb{R}$ and $r : S \to \mathbb{R}$, $0 \le r \le p$,
$\sum_s r(s) = m$, $r(s) = p(s)$ where $V(s) < v$ and $r(s) = 0$ where $V(s) > v$.**

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 3.1, Figure 2, in substance: the
mass is removed from the states of smallest value; derived here with a threshold in place of a
sorting. -/
def IsThresholdRemoval (p V : S → ℝ) (m v : ℝ) (r : S → ℝ) : Prop :=
  (∀ s, 0 ≤ r s ∧ r s ≤ p s) ∧ ∑ s, r s = m ∧ (∀ s, V s < v → r s = p s) ∧
    ∀ s, v < V s → r s = 0

omit [DecidableEq S] in
/-- **A threshold removal exists. For a finite nonempty set $S$, a law $p$ on $S$,
$V : S \to \mathbb{R}$ and $0 \le m \le 1$, there are $v \in \mathbb{R}$ and $r : S \to \mathbb{R}$
with $0 \le r \le p$, $\sum_s r(s) = m$, $r(s) = p(s)$ where $V(s) < v$ and $r(s) = 0$ where
$V(s) > v$.**

Source: derived here: $v$ is the least value of $V$ with $P(V \le v) \ge m$. -/
theorem exists_isThresholdRemoval [Nonempty S] {p : S → ℝ} (hp0 : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s, p s = 1) (V : S → ℝ) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    ∃ v r, IsThresholdRemoval p V m v r := by
  classical
  -- the least value `v` of `V` with `P(V ≤ v) ≥ m`
  set T := univ.filter fun s ↦ m ≤ ∑ y with V y ≤ V s, p y with hT
  obtain ⟨s₂, -, hs₂⟩ := Finset.exists_max_image univ V univ_nonempty
  have hTne : T.Nonempty := ⟨s₂, by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.filter_true_of_mem fun y _ ↦ hs₂ y (mem_univ y), hp1]
    exact hm1⟩
  obtain ⟨s₁, hs₁T, hs₁⟩ := Finset.exists_min_image T V hTne
  set v := V s₁ with hv
  have hle : m ≤ ∑ y with V y ≤ v, p y := by
    simpa [hT] using hs₁T
  set L := ∑ y with V y < v, p y with hL
  set E := ∑ y with V y = v, p y with hE
  have hLE : ∑ y with V y ≤ v, p y = L + E := by
    rw [hL, hE, ← Finset.sum_union]
    · congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact le_iff_lt_or_eq
    · exact Finset.disjoint_filter.2 fun y _ h1 h2 ↦ (ne_of_lt h1) h2
  have hLm : L ≤ m := by
    by_contra hlt
    push Not at hlt
    have hpos : (univ.filter fun y ↦ V y < v).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : L = 0 := by rw [hL, hne, Finset.sum_empty]
      linarith
    obtain ⟨y₀, hy₀, hy₀max⟩ := Finset.exists_max_image _ V hpos
    have hy₀v : V y₀ < v := by simpa using hy₀
    have hset : (univ.filter fun y ↦ V y ≤ V y₀) = univ.filter fun y ↦ V y < v := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact lt_of_le_of_lt h hy₀v
      · intro h; exact hy₀max y (by simpa using h)
    have hy₀T : y₀ ∈ T := by
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hset]
      exact hlt.le
    linarith [hs₁ y₀ hy₀T]
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun y _ ↦ hp0 y
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun y _ ↦ hp0 y
  -- the removal: all of `p` below `v`, a fraction of it at `v`, nothing above
  set c : ℝ := if E = 0 then 0 else (m - L) / E with hc
  have hc0 : 0 ≤ c := by
    simp only [hc]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (by linarith) hE0
  have hc1 : c ≤ 1 := by
    simp only [hc]
    split_ifs with h
    · exact zero_le_one
    · rw [div_le_one (lt_of_le_of_ne hE0 (Ne.symm h))]
      linarith
  set r : S → ℝ := fun s ↦ (if V s < v then p s else 0) + if V s = v then c * p s else 0 with hr
  refine ⟨v, r, fun s ↦ ?_, ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · simp only [hr]
    rcases lt_trichotomy (V s) v with h | h | h
    · simp [h, ne_of_lt h, hp0 s]
    · simp only [h, lt_irrefl, ite_false, ite_true, zero_add]
      exact ⟨mul_nonneg hc0 (hp0 s), by nlinarith [hp0 s]⟩
    · simp [not_lt.2 h.le, ne_of_gt h, hp0 s]
  · have hsplit : ∑ s, r s = L + c * E := by
      simp only [hr, Finset.sum_add_distrib, ← Finset.sum_filter, hL, hE, Finset.mul_sum]
    rw [hsplit]
    simp only [hc]
    split_ifs with h
    · rw [h] at hLE; linarith
    · field_simp; ring
  · simp [hr, hs, ne_of_lt hs]
  · simp [hr, not_lt.2 hs.le, ne_of_gt hs]

omit [DecidableEq S] in
/-- **For a finite set $S$, vectors $p, V : S \to \mathbb{R}$ and $\beta \in \mathbb{R}$, the set of
the means $\sum_s q(s) V(s)$ over the laws $q$ on $S$ with $\sum_s |q(s) - p(s)| \le \beta$ is
bounded above.**

Source: derived here, from the lower bound of the means of $-V$. -/
theorem bddAbove_means (p V : S → ℝ) (β : ℝ) :
    BddAbove ((fun q ↦ ∑ s, q s * V s) '' lawsNear p β) := by
  obtain ⟨c, hc⟩ := RobustL1Ball.bddBelow_means p (fun s ↦ -V s) β
  refine ⟨-c, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have h := hc ⟨q, hq, rfl⟩
  simp only [mul_neg, Finset.sum_neg_distrib] at h
  linarith

omit [DecidableEq S] in
/-- **For a finite set $S$, vectors $p, V : S \to \mathbb{R}$, $\beta \in \mathbb{R}$ and a law $q$
on $S$ with $\sum_s |q(s) - p(s)| \le \beta$, the mean $\sum_s q(s) V(s)$ is at most the supremum
of $\sum_s q'(s) V(s)$ over the laws $q'$ on $S$ with $\sum_s |q'(s) - p(s)| \le \beta$.**

Source: derived here. -/
theorem le_bestNext {p q : S → ℝ} {β : ℝ} (hq : q ∈ lawsNear p β) (V : S → ℝ) :
    ∑ s, q s * V s ≤ bestNext p V β := by
  have h := RobustL1Ball.worstNext_le (V := fun s ↦ -V s) hq
  simp only [mul_neg, Finset.sum_neg_distrib] at h
  rw [bestNext_eq_neg]
  linarith

/-- **The greedy transfer attains the inner maximum. For a finite set $S$, a law $p$ on $S$,
$\beta \ge 0$, $V : S \to \mathbb{R}$, a state $s_0$ with $V(s) \le V(s_0)$ for every $s$,
$m = \min\{\beta/2, 1 - p(s_0)\}$, and $v \in \mathbb{R}$ and $r : S \to \mathbb{R}$ with
$0 \le r \le p$, $\sum_s r(s) = m$, $r(s) = p(s)$ where $V(s) < v$ and $r(s) = 0$ where
$V(s) > v$, the vector $q = p - r + m\, \mathbf{1}_{s_0}$ is a law with
$\sum_s |q(s) - p(s)| \le \beta$, and the supremum $B$ of $\sum_s q'(s) V(s)$ over the laws $q'$
on $S$ with $\sum_s |q'(s) - p(s)| \le \beta$ satisfies
$B = \sum_s q(s) V(s) = \sum_s p(s) V(s) + m V(s_0) - \sum_s r(s) V(s)$.**

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 3.1, Figure 2, in substance;
derived here by comparing an arbitrary law $q'$ with $p$ through $(p - q')^+$ and $(q' - p)^+$. -/
theorem bestNext_eq_of_isThresholdRemoval {p : S → ℝ} (hp0 : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s, p s = 1) {β : ℝ} (hβ : 0 ≤ β) (V : S → ℝ) {s₀ : S} (hs₀ : ∀ s, V s ≤ V s₀)
    {v : ℝ} {r : S → ℝ} (hr : IsThresholdRemoval p V (min (β / 2) (1 - p s₀)) v r) :
    (fun s ↦ p s - r s + if s = s₀ then min (β / 2) (1 - p s₀) else 0) ∈ lawsNear p β ∧
      bestNext p V β = ∑ s, p s * V s + min (β / 2) (1 - p s₀) * V s₀ - ∑ s, r s * V s ∧
      ∑ s, (p s - r s + if s = s₀ then min (β / 2) (1 - p s₀) else 0) * V s = bestNext p V β := by
  set m := min (β / 2) (1 - p s₀) with hm
  obtain ⟨hr01, hrsum, hlt, hgt⟩ := hr
  set q : S → ℝ := fun s ↦ p s - r s + if s = s₀ then m else 0 with hq
  have hp1' : p s₀ ≤ 1 := by
    rw [← hp1]; exact Finset.single_le_sum (fun s _ ↦ hp0 s) (mem_univ s₀)
  have hm0 : 0 ≤ m := le_min (by linarith) (by linarith)
  have hmβ : m ≤ β / 2 := min_le_left _ _
  -- the law `q` is within distance `β` of `p`
  have hqmem : q ∈ lawsNear p β := by
    refine ⟨fun s ↦ ?_, ?_, ?_⟩
    · have := (hr01 s).2
      simp only [hq]
      split_ifs <;> linarith
    · simp only [hq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hrsum,
        Finset.sum_ite_eq', mem_univ, ite_true]
      ring
    · calc ∑ s, |q s - p s| ≤ ∑ s, (r s + if s = s₀ then m else 0) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            have e : q s - p s = -r s + (if s = s₀ then m else 0) := by simp only [hq]; ring
            rw [e]
            refine (abs_add_le _ _).trans ?_
            rw [abs_neg, abs_of_nonneg (hr01 s).1]
            split_ifs <;> simp [abs_of_nonneg hm0]
        _ = 2 * m := by
            rw [Finset.sum_add_distrib, hrsum, Finset.sum_ite_eq', ite_eq_left_iff.2
              (fun h ↦ absurd (mem_univ s₀) h)]
            ring
        _ ≤ β := by linarith
  have hqV : ∑ s, q s * V s = ∑ s, p s * V s + m * V s₀ - ∑ s, r s * V s := by
    simp only [hq, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', mem_univ, ite_true]
    ring
  -- every law within distance `β` does no better
  have hbest : ∀ q' ∈ lawsNear p β, ∑ s, q' s * V s ≤ ∑ s, q s * V s := by
    intro q' ⟨hq'0, hq'1, hq'β⟩
    set a : S → ℝ := fun s ↦ max (p s - q' s) 0 with ha
    set b : S → ℝ := fun s ↦ max (q' s - p s) 0 with hb
    have ha0 : ∀ s, 0 ≤ a s := fun s ↦ le_max_right _ _
    have hb0 : ∀ s, 0 ≤ b s := fun s ↦ le_max_right _ _
    have hap : ∀ s, a s ≤ p s := fun s ↦ max_le (by linarith [hq'0 s]) (hp0 s)
    have hab : ∀ s, q' s - p s = b s - a s := fun s ↦ by
      simp only [ha, hb]
      rcases le_total (q' s) (p s) with h | h
      · rw [max_eq_right (by linarith : q' s - p s ≤ 0), max_eq_left (by linarith : 0 ≤ p s - q' s)]
        ring
      · rw [max_eq_left (by linarith : 0 ≤ q' s - p s), max_eq_right (by linarith : p s - q' s ≤ 0)]
        ring
    have habs : ∀ s, |q' s - p s| = b s + a s := fun s ↦ by
      simp only [ha, hb]
      rcases le_total (q' s) (p s) with h | h
      · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith : q' s - p s ≤ 0),
          max_eq_left (by linarith : 0 ≤ p s - q' s)]
        ring
      · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith : 0 ≤ q' s - p s),
          max_eq_right (by linarith : p s - q' s ≤ 0)]
        ring
    set μ := ∑ s, a s with hμ
    have hbμ : ∑ s, b s = μ := by
      have : ∑ s, (q' s - p s) = 0 := by rw [Finset.sum_sub_distrib, hq'1, hp1, sub_self]
      simp only [hab, Finset.sum_sub_distrib] at this
      linarith
    have hμβ : μ ≤ β / 2 := by
      have : ∑ s, |q' s - p s| = 2 * μ := by
        simp only [habs, Finset.sum_add_distrib, hbμ, ← hμ]
        ring
      linarith
    -- the gain of `q'` over `p` is at most `∑ a (V s₀ - V)`
    have hgain : ∑ s, q' s * V s - ∑ s, p s * V s ≤ ∑ s, a s * (V s₀ - V s) := by
      have e : ∑ s, q' s * V s - ∑ s, p s * V s = ∑ s, b s * V s - ∑ s, a s * V s := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by
          have := hab s
          linear_combination V s * this
      have hb : ∑ s, b s * V s ≤ μ * V s₀ := by
        rw [← hbμ, Finset.sum_mul]
        exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hs₀ s) (hb0 s)
      have e2 : ∑ s, a s * (V s₀ - V s) = μ * V s₀ - ∑ s, a s * V s := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hμ]
      linarith
    have hgoal : ∑ s, a s * (V s₀ - V s) ≤ ∑ s, r s * (V s₀ - V s) := by
      by_cases hμm : μ ≤ m
      · by_cases hvs : v ≤ V s₀
        · -- pointwise `(r - a)(v - V) ≥ 0`
          have hpt : ∀ s, 0 ≤ (r s - a s) * (v - V s) := by
            intro s
            rcases lt_trichotomy (V s) v with h | h | h
            · rw [hlt s h]; exact mul_nonneg (by linarith [hap s]) (by linarith)
            · rw [h, sub_self, mul_zero]
            · rw [hgt s h]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith [ha0 s])
                (by linarith)
          have hsum := Finset.sum_nonneg fun s (_ : s ∈ univ) ↦ hpt s
          have e : ∑ s, (r s - a s) * (V s₀ - V s) =
              (m - μ) * (V s₀ - v) + ∑ s, (r s - a s) * (v - V s) := by
            have : ∀ s, (r s - a s) * (V s₀ - V s) =
                (r s - a s) * (V s₀ - v) + (r s - a s) * (v - V s) := fun s ↦ by ring
            simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
              hrsum, ← hμ]
          have h3 : 0 ≤ (m - μ) * (V s₀ - v) := mul_nonneg (by linarith) (by linarith)
          have : 0 ≤ ∑ s, (r s - a s) * (V s₀ - V s) := by linarith
          simp only [sub_mul, Finset.sum_sub_distrib] at this
          linarith
        · -- above every value, `r = p`
          push Not at hvs
          have hrp : ∀ s, r s = p s := fun s ↦ hlt s ((hs₀ s).trans_lt hvs)
          exact Finset.sum_le_sum fun s _ ↦ by
            rw [hrp s]; exact mul_le_mul_of_nonneg_right (hap s) (by linarith [hs₀ s])
      · push Not at hμm
        -- then `m = 1 - p s₀`, and `r = p` on the states of smaller value
        have hm1 : m = 1 - p s₀ := by
          rcases min_choice (β / 2) (1 - p s₀) with h | h
          · rw [← hm] at h; linarith
          · rw [← hm] at h; exact h
        have hrp : ∀ y, V y < V s₀ → r y = p y := by
          intro y hy
          by_contra hne
          have hry : r y < p y := lt_of_le_of_ne (hr01 y).2 hne
          have hvy : v ≤ V y := by
            by_contra h; push Not at h; exact hne (hlt y h)
          have hrs₀ : r s₀ = 0 := hgt s₀ (lt_of_le_of_lt hvy hy)
          have hys₀ : y ≠ s₀ := by rintro rfl; exact lt_irrefl _ hy
          have h1 : ∑ s, r s = ∑ s ∈ univ.erase s₀, r s := by
            rw [Finset.sum_erase_eq_sub (mem_univ s₀), hrs₀, sub_zero]
          have h2 : ∑ s ∈ univ.erase s₀, r s < ∑ s ∈ univ.erase s₀, p s :=
            Finset.sum_lt_sum (fun s _ ↦ (hr01 s).2) ⟨y, Finset.mem_erase.2 ⟨hys₀, mem_univ y⟩, hry⟩
          have h3 : ∑ s ∈ univ.erase s₀, p s = 1 - p s₀ := by
            rw [Finset.sum_erase_eq_sub (mem_univ s₀), hp1]
          linarith
        refine Finset.sum_le_sum fun s _ ↦ ?_
        rcases (hs₀ s).lt_or_eq with h | h
        · rw [hrp s h]; exact mul_le_mul_of_nonneg_right (hap s) (by linarith)
        · rw [h, sub_self, mul_zero, mul_zero]
    have e3 : ∑ s, q s * V s - ∑ s, p s * V s = ∑ s, r s * (V s₀ - V s) := by
      rw [hqV]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrsum]
      ring
    linarith
  have heq : bestNext p V β = ∑ s, q s * V s :=
    le_antisymm (csSup_le ⟨_, q, hqmem, rfl⟩ fun _ ⟨q', hq', hx⟩ ↦ hx ▸ hbest q' hq')
      (le_csSup (bddAbove_means p V β) ⟨q, hqmem, rfl⟩)
  exact ⟨hqmem, heq.trans hqV, heq.symm⟩

omit [DecidableEq S] in
/-- **The inner maximum is attained. For a finite nonempty set $S$, $V : S \to \mathbb{R}$, and
either a law $p$ on $S$ and $\beta \ge 0$, or $p = 0$ and $\beta \ge 1$, some law $q$ on $S$ with
$\sum_s |q(s) - p(s)| \le \beta$ has $\sum_s q(s) V(s)$ equal to the supremum of
$\sum_s q'(s) V(s)$ over the laws $q'$ on $S$ with $\sum_s |q'(s) - p(s)| \le \beta$.**

Source: derived here; for $p = 0$ the point mass at a state of largest value. -/
theorem exists_mem_lawsNear_eq_bestNext [Nonempty S] {p : S → ℝ} {β : ℝ}
    (hp : ((∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧ 0 ≤ β) ∨ (p = 0 ∧ 1 ≤ β)) (V : S → ℝ) :
    ∃ q ∈ lawsNear p β, ∑ s, q s * V s = bestNext p V β := by
  classical
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_max_image univ V univ_nonempty
  rcases hp with ⟨hp0, hp1, hβ⟩ | ⟨rfl, hβ⟩
  · have hp1' : p s₀ ≤ 1 := by
      rw [← hp1]; exact Finset.single_le_sum (fun s _ ↦ hp0 s) (mem_univ s₀)
    obtain ⟨v, r, hr⟩ := exists_isThresholdRemoval hp0 hp1 V
      (le_min (by linarith) (by linarith) : (0 : ℝ) ≤ min (β / 2) (1 - p s₀))
      ((min_le_right _ _).trans (by linarith [hp0 s₀]))
    obtain ⟨hq, -, heq⟩ := bestNext_eq_of_isThresholdRemoval hp0 hp1 hβ V
      (fun s ↦ hs₀ s (mem_univ s)) hr
    exact ⟨_, hq, heq⟩
  · -- every law is within distance `β ≥ 1` of `0`, and the point mass at `s₀` is best
    set q : S → ℝ := fun s ↦ if s = s₀ then 1 else 0 with hq
    have hlaw : ∀ q' : S → ℝ, (∀ s, 0 ≤ q' s) → ∑ s, q' s = 1 → q' ∈ lawsNear 0 β :=
      fun q' h0 h1 ↦ ⟨h0, h1, by
        have e : ∑ s, |q' s - (0 : S → ℝ) s| = ∑ s, q' s := Finset.sum_congr rfl fun s _ ↦ by
          rw [Pi.zero_apply, sub_zero, abs_of_nonneg (h0 s)]
        rw [e, h1]
        exact hβ⟩
    have hqmem : q ∈ lawsNear 0 β := hlaw q (fun s ↦ by simp only [hq]; split_ifs <;> norm_num)
      (by simp [hq])
    have hqV : ∑ s, q s * V s = V s₀ := by simp [hq]
    refine ⟨q, hqmem, le_antisymm (le_bestNext hqmem V) (csSup_le ⟨_, q, hqmem, rfl⟩ ?_)⟩
    rintro _ ⟨q', ⟨hq'0, hq'1, -⟩, rfl⟩
    rw [hqV]
    calc ∑ s, q' s * V s ≤ ∑ s, q' s * V s₀ :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hs₀ s (mem_univ s)) (hq'0 s)
      _ = V s₀ := by rw [← Finset.sum_mul, hq'1, one_mul]

omit [DecidableEq S] in
/-- **Greedy choices of extended value iteration exist. For finite nonempty sets $S$ of states
and $A$ of actions, rewards $\tilde r(s, a)$, radii $\beta(s, a)$, vectors $p(\cdot \mid s, a)$ on
$S$ each of which is a law with $\beta(s, a) \ge 0$ or is $0$ with $\beta(s, a) \ge 1$, and every
$u : S \to \mathbb{R}$, there are a policy $\pi : S \to A$ and vectors $q(\cdot \mid s, a)$ such
that every $q(\cdot \mid s, a)$ is a law with
$\sum_{s'} |q(s' \mid s, a) - p(s' \mid s, a)| \le \beta(s, a)$ whose mean
$\sum_{s'} q(s' \mid s, a) u(s')$ is the best mean $B(s, a)$, the supremum of these means over all
such laws, and $\pi(s)$ maximizes $\tilde r(s, a) + B(s, a)$ over $a$.**

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 3.1, in substance. -/
theorem exists_isEVIChoice [Nonempty S] {A : Type u} [Finite A] [Nonempty A]
    (r : S → A → ℝ) (p : S → A → S → ℝ) (β : S → A → ℝ)
    (hp : ∀ s a, ((∀ s', 0 ≤ p s a s') ∧ ∑ s', p s a s' = 1 ∧ 0 ≤ β s a) ∨
      (p s a = 0 ∧ 1 ≤ β s a)) (u : S → ℝ) :
    ∃ π q, IsEVIChoice r p β u π q := by
  have := Fintype.ofFinite A
  have hq : ∀ s a, ∃ q ∈ lawsNear (p s a) (β s a), ∑ s', q s' * u s' = bestNext (p s a) u (β s a) :=
    fun s a ↦ exists_mem_lawsNear_eq_bestNext (hp s a) u
  choose q hqmem hqeq using hq
  have hπ : ∀ s, ∃ a₀, ∀ a, r s a + bestNext (p s a) u (β s a) ≤
      r s a₀ + bestNext (p s a₀) u (β s a₀) := fun s ↦ by
    obtain ⟨a₀, -, ha₀⟩ := Finset.exists_max_image univ
      (fun a ↦ r s a + bestNext (p s a) u (β s a)) univ_nonempty
    exact ⟨a₀, fun a ↦ ha₀ a (mem_univ a)⟩
  choose π hπ using hπ
  exact ⟨π, q, fun s a ↦ ⟨hqmem s a, hqeq s a⟩, hπ⟩

/-- **Greedy choices exist for UCRL2. For a finite nonempty set of $S$ states and one of $A$
actions, $0 < \delta < 1$, a history of $t$ steps with visit counts $N(s, a)$, empirical mean
rewards $\hat r(s, a)$ and empirical laws $\hat p(\cdot \mid s, a)$ (the zero vector for an
unvisited pair), and every vector $u$ on the states, there are a policy $\pi$ and laws
$q(\cdot \mid s, a)$ within $\ell^1$ distance $\rho(s, a)$ of $\hat p(\cdot \mid s, a)$, where
$\rho(s, a) = \sqrt{14 S \log(2 A (t + 1) / \delta) / \max\{1, N(s, a)\}}$, such that every
$q(\cdot \mid s, a)$ attains the best mean $B(s, a)$ of $u$ over these laws and $\pi(s)$ maximizes
$\tilde r(s, a) + B(s, a)$, with $\tilde r(s, a) = \min\{1, \hat r(s, a) + d(s, a)\}$ and
$d(s, a) = \sqrt{7 \log(2 S A (t + 1) / \delta) / (2 \max\{1, N(s, a)\})}$.**

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 3.1, in substance; for an
unvisited pair the radius is at least $1$ and the empirical vector is $0$. -/
theorem exists_isEVIChoice_empirical [Nonempty S] {A : Type u} [Fintype A] [DecidableEq A]
    [Nonempty A] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (t : ℕ) (h : History S (A × ℝ) t)
    (u : S → ℝ) :
    ∃ π q, IsEVIChoice (optimisticReward δ t h) (empiricalLaw t h)
      (fun s a ↦ transitionRadius S A δ (t + 1) (visitCount t h s a)) u π q := by
  refine exists_isEVIChoice _ _ _ (fun s a ↦ ?_) u
  rcases Nat.eq_zero_or_pos (visitCount t h s a) with hN | hN
  · -- an unvisited pair: the empirical vector is `0` and the radius is at least `1`
    right
    refine ⟨funext fun s' ↦ ?_, ?_⟩
    · have hsum := sum_transitionCount t h s a
      rw [hN, Finset.sum_eq_zero_iff] at hsum
      simp [empiricalLaw, hsum s' (mem_univ s')]
    · have hS : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos
      have hA : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
      have ht : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos t
      have h2 : (2 : ℝ) ≤ 2 * Fintype.card A * ((t + 1 : ℕ) : ℝ) / δ := by
        rw [le_div_iff₀ hδ0]
        nlinarith
      have hlog : Real.log 2 ≤ Real.log (2 * Fintype.card A * ((t + 1 : ℕ) : ℝ) / δ) :=
        Real.log_le_log (by norm_num) h2
      have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        norm_num at this ⊢
        linarith
      have h1 : (1 : ℝ) ≤ 14 * Fintype.card S *
          Real.log (2 * Fintype.card A * ((t + 1 : ℕ) : ℝ) / δ) / ((max 1 0 : ℕ) : ℝ) := by
        simp only [Nat.max_zero, Nat.cast_one, div_one]
        nlinarith
      rw [transitionRadius, hN]
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ ≤ _ := Real.sqrt_le_sqrt h1
  · left
    obtain ⟨h0, h1⟩ := empiricalLaw_nonneg_and_sum_eq_one t h s a hN
    exact ⟨h0, h1, Real.sqrt_nonneg _⟩

end Cslib.Algorithms.Lean.MarkovDecision.UCRL2
