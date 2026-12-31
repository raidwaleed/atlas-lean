/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.StarHullSubRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The maximum-weighted class lies in the localized star hull

Localization arguments rescale each function $f$ of a class $\mathcal F$ by the weight
$r/\max\{r, T(f)\}$, where $T$ measures the size of $f$ (a variance, say) and $r > 0$ is the
radius. When $T$ grows at most quadratically under scaling, does the rescaled class stay inside the
part of the star hull of $\mathcal F$ where $T$ is at most $r$? It does.

* `CSLibExt.MachineLearning.GeneralizationBounds.image_maxWeight_subset_starHull`: let $r>0$ and
  let $\mathcal F$ be nonempty. If $T(\alpha f)\le\alpha^2T(f)$ for all $f\in\mathcal F$ and
  $\alpha\in[0,1]$, then each rescaled function $g=(r/\max\{r,T(f)\})f$ with $f\in\mathcal F$
  belongs to the star hull of $\mathcal F$ about zero and satisfies $T(g)\le r$.

**Reading.** The weight $\alpha = r/\max\{r, T(f)\}$ lies in $(0, 1]$. If $T(f) \le r$ it is $1$;
otherwise $\alpha^2T(f) = r^2/T(f) < r$. No sign of $T$ is needed.

## References

* P. L. Bartlett, O. Bousquet and S. Mendelson, *Local Rademacher complexities*, Ann. Statist.
  33(4) (2005), 1497–1537, <https://doi.org/10.1214/009053605000000282>.
-/

@[expose] public section

open Set

namespace CSLibExt.MachineLearning.GeneralizationBounds

variable {𝓧 : Type*}

/-- **For a set $\mathcal X$, a nonempty class $\mathcal F$ of functions $\mathcal X \to \mathbb R$,
a map $T$ from functions $\mathcal X \to \mathbb R$ to $\mathbb R$ with
$T(\alpha f) \le \alpha^2T(f)$ for every $f \in \mathcal F$ and $\alpha \in [0, 1]$, and a real
$r > 0$, every function $(r/\max\{r, T(f)\})f$ with $f \in \mathcal F$ lies in the star hull
$\operatorname{star}(\mathcal F, 0) = \{\alpha f : \alpha \in [0, 1],\ f \in \mathcal F\}$ and has
$T$ at most $r$.**

Source: in substance, P. L. Bartlett, O. Bousquet and S. Mendelson, *Local Rademacher
complexities*, Ann. Statist. 33(4) (2005), 1497–1537,
<https://doi.org/10.1214/009053605000000282>, Section 3.2. -/
theorem image_maxWeight_subset_starHull {F : Set (𝓧 → ℝ)} (hF : F.Nonempty)
    {T : (𝓧 → ℝ) → ℝ} (hT : ∀ f ∈ F, ∀ α ∈ Icc (0 : ℝ) 1, T (α • f) ≤ α ^ 2 * T f)
    {r : ℝ} (hr : 0 < r) :
    (fun f ↦ (r / max r (T f)) • f) '' F ⊆ {g ∈ starHull F hF | T g ≤ r} := by
  rintro _ ⟨f, hf, rfl⟩
  have hmax : 0 < max r (T f) := lt_of_lt_of_le hr (le_max_left _ _)
  have hα : r / max r (T f) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hmax).2 (le_max_left _ _)⟩
  refine ⟨⟨_, hα, f, hf, rfl⟩, (hT f hf _ hα).trans ?_⟩
  rcases le_or_gt (T f) r with h | h
  · rw [max_eq_left h, div_self hr.ne', one_pow, one_mul]
    exact h
  · have hTf : 0 < T f := hr.trans h
    rw [max_eq_right h.le, div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hTf 2)]
    have := mul_nonneg (mul_pos hr hTf).le (sub_nonneg.2 h.le)
    nlinarith

end CSLibExt.MachineLearning.GeneralizationBounds
