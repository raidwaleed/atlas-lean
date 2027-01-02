/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Consumer.DemandUniqueness
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Nash bargaining: strict quasi-concavity of the Nash product

For a convex set $S$ of utility pairs in the plane and a point $d$, the Nash product
$H(s) = (s_1 - d_1)(s_2 - d_2)$ is strictly quasi-concave on the pairs of $S$ that exceed $d$ in
both coordinates (`strictQuasiconcaveOn_nashProduct_of_convex`). This proves
`strictQuasiconcaveOn_nashProduct`, whose further hypotheses (the compactness of $S$,
$d \in S$ and a pair of $S$ above $d$) are not used.

## Implementation notes

For $x,y \in S$ strictly above $d$ in both coordinates and real $a,b > 0$ with $a+b=1$,
the proof writes $H(ax+by)-\min(H(x),H(y))$ as a sum of three nonnegative terms.
If all three vanish, then $x=y$.
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.NashBargainingSolution

/-- **The Nash product is strictly quasi-concave on a convex set where both players gain.**
Let $S$ be a convex subset of the plane $\mathbb{R}^2$, and write $s_1$ and $s_2$ for the
first and second coordinates of a point $s$ of the plane. Let $d = (d_1, d_2)$ be a point of the
plane, let $S_{>d} = \{s \in S : s_1 > d_1 \text{ and } s_2 > d_2\}$, and let
$H(s) = (s_1 - d_1)(s_2 - d_2)$ for every point $s$ of the plane. Then $H$ is strictly
quasi-concave on $S_{>d}$: the set $S_{>d}$ is convex, and $H(ax + by) > \min(H(x), H(y))$ for
all distinct $x, y \in S_{>d}$ and all real numbers $a, b > 0$ with $a + b = 1$. Neither
compactness of $S$, nor $d \in S$, nor a pair of $S$ above $d$ in both coordinates is needed.

Source: Derived here from the repository page `strict-quasi-concavity-of-the-nash-product.md` under
`graph/roadmap/GameTheory/cooperative-games/nash-bargaining-solution`. -/
public theorem strictQuasiconcaveOn_nashProduct_of_convex {S : Set (ℝ × ℝ)} (hconv : Convex ℝ S)
    (d : ℝ × ℝ) :
    MathlibExt.Economics.Consumer.StrictQuasiconcaveOn {s ∈ S | d.1 < s.1 ∧ d.2 < s.2}
      fun s : ℝ × ℝ ↦ (s.1 - d.1) * (s.2 - d.2) := by
  refine ⟨hconv.inter ((convex_Ioi d.1).prod (convex_Ioi d.2)), ?_⟩
  rintro x ⟨-, hx1, hx2⟩ y ⟨-, hy1, hy2⟩ hxy a b ha hb hab
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  -- Gains relative to the disagreement point.
  set u₁ := x.1 - d.1 with hu₁
  set u₂ := x.2 - d.2 with hu₂
  set v₁ := y.1 - d.1 with hv₁
  set v₂ := y.2 - d.2 with hv₂
  have hu₁0 : 0 < u₁ := sub_pos.mpr hx1
  have hu₂0 : 0 < u₂ := sub_pos.mpr hx2
  have hv₁0 : 0 < v₁ := sub_pos.mpr hy1
  have hv₂0 : 0 < v₂ := sub_pos.mpr hy2
  have e₁ : a * x.1 + b * y.1 - d.1 = a * u₁ + b * v₁ := by
    rw [hu₁, hv₁]; linear_combination d.1 * hab
  have e₂ : a * x.2 + b * y.2 - d.2 = a * u₂ + b * v₂ := by
    rw [hu₂, hv₂]; linear_combination d.2 * hab
  rw [e₁, e₂]
  -- By AM-GM the mixed term is at least twice the smaller endpoint product.
  set m := min (u₁ * u₂) (v₁ * v₂)
  have hP : m ≤ u₁ * u₂ := min_le_left _ _
  have hQ : m ≤ v₁ * v₂ := min_le_right _ _
  have hm : 0 < m := lt_min (mul_pos hu₁0 hu₂0) (mul_pos hv₁0 hv₂0)
  have hmix : 2 * m ≤ u₁ * v₂ + v₁ * u₂ := by
    refine two_mul_le_add_of_sq_le_mul (by positivity) (by positivity) ?_
    calc
      m ^ 2 = m * m := sq m
      _ ≤ u₁ * u₂ * (v₁ * v₂) := mul_le_mul hP hQ hm.le (hm.le.trans hP)
      _ = u₁ * v₂ * (v₁ * u₂) := by ac_rfl
  -- If the mixture does not improve on m, all three nonnegative terms must vanish.
  by_contra! hle
  have hsum : a ^ 2 * (u₁ * u₂ - m) + b ^ 2 * (v₁ * v₂ - m) +
      a * b * (u₁ * v₂ + v₁ * u₂ - 2 * m) ≤ 0 := by
    linear_combination hle - (a + b + 1) * m * hab
  have h1 := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hP)
  have h2 := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hQ)
  have h3 := mul_nonneg (mul_pos ha hb).le (sub_nonneg.mpr hmix)
  have hzero := le_antisymm hsum (add_nonneg (add_nonneg h1 h2) h3)
  rw [add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) h3, add_eq_zero_iff_of_nonneg h1 h2,
    mul_eq_zero_iff_left (sq_pos_of_pos ha).ne', mul_eq_zero_iff_left (sq_pos_of_pos hb).ne',
    mul_eq_zero_iff_left (mul_pos ha hb).ne', sub_eq_zero, sub_eq_zero, sub_eq_zero] at hzero
  obtain ⟨⟨hP', hQ'⟩, hmix'⟩ := hzero
  -- One gain agrees, and equality of the products then forces the other to agree.
  have hprod := hP'.trans hQ'.symm
  have hdiff : (u₁ - v₁) * (u₂ - v₂) = 0 := by linear_combination hP' + hQ' - hmix'
  apply hxy
  suffices u₁ = v₁ ∧ u₂ = v₂ from Prod.ext (sub_left_inj.mp this.1) (sub_left_inj.mp this.2)
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero] at hdiff
  rcases hdiff with h | h
  · rw [← h] at hprod
    exact ⟨h, mul_left_cancel₀ hu₁0.ne' hprod⟩
  · rw [← h] at hprod
    exact ⟨mul_right_cancel₀ hu₂0.ne' hprod, h⟩

-- Derived from `strictQuasiconcaveOn_nashProduct_of_convex`, which needs neither compactness, nor
-- `d ∈ S`, nor a pair of `S` above `d`.
set_option linter.unusedVariables false in
/-- **The Nash product is strictly quasi-concave where both players gain.** Let $S$ be a compact
convex subset of the plane $\mathbb{R}^2$, and write $s_1$ and $s_2$ for the first and second
coordinates of a point $s$ of the plane. Let $d = (d_1, d_2)$ be a point of $S$, and assume that
some $s \in S$ satisfies $s_1 > d_1$ and $s_2 > d_2$. Let
$S_{>d} = \{s \in S : s_1 > d_1 \text{ and } s_2 > d_2\}$, and let
$H(s) = (s_1 - d_1)(s_2 - d_2)$ for every point $s$ of the plane. Then $H$ is strictly
quasi-concave on $S_{>d}$: the set $S_{>d}$ is convex, and $H(ax + by) > \min(H(x), H(y))$ for
all distinct $x, y \in S_{>d}$ and all real numbers $a, b > 0$ with $a + b = 1$.

Source: [M. J. Osborne and A. Rubinstein, *Bargaining and Markets* (authors' reprint of
23 February 2005: Definition 2.1, §2.1, p. 10, and proof of Theorem 2.2, part (a), §2.3, p. 13;
PDF pages 22 and 25)][osborne2005bargaining]. The hypotheses are those of Definition 2.1,
and part (a) states that $H$ is strictly quasi-concave on $S_{>d}$. The source does not define
strict quasi-concavity, and it does not prove that $S_{>d}$ is convex. -/
@[nolint unusedArguments]
public theorem strictQuasiconcaveOn_nashProduct {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hconv : Convex ℝ S) {d : ℝ × ℝ} (hd : d ∈ S) (hstrict : ∃ s ∈ S, d.1 < s.1 ∧ d.2 < s.2) :
    MathlibExt.Economics.Consumer.StrictQuasiconcaveOn {s ∈ S | d.1 < s.1 ∧ d.2 < s.2}
      fun s : ℝ × ℝ ↦ (s.1 - d.1) * (s.2 - d.2) :=
  strictQuasiconcaveOn_nashProduct_of_convex hconv d

end MathlibExt.GameTheory.NashBargainingSolution
