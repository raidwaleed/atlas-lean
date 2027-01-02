/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pipeline busy-time and stall-time model

The model adds a busy time to the sum of the stalls. Its time per instruction separates into a
constant, a term proportional to the reciprocal of the stage count, and a term proportional to
the stage count. With no stalls the last coefficient vanishes.
-/

@[expose] public section

namespace Cslib.ComputerScience.ProcessorPipelines

/-- **Pipeline busy-time and stall-time model.** Let $n,p$ be positive natural numbers of
instructions and stages, $h$ the natural number of hazards, $t_p,t_o$ positive real logic delay
and latch overhead, $\alpha>0$ the mean number of instructions processed together while busy,
and $\beta_i\in[0,1]$ the fractions of total pipeline delay lost to each hazard.

Return, in order, the stage delay $s=t_o+t_p/p$, busy time $b=ns/\alpha$ (scalar case
$\alpha=1$), mean stalled fraction $g=(\sum_i\beta_i)/h$ (set to zero when $h=0$), stall time
$u=\sum_i\beta_i(t_o p+t_p)$, total time $b+u$ and time per instruction $(b+u)/n$.
Here $ps=t_o p+t_p$, $0\le g\le 1$, $u=gh(t_o p+t_p)$ and
$(b+u)/n=t_o/\alpha+(gh/n)t_p+t_p/(\alpha p)+(gh/n)t_o p$.
With no hazards the stall time is zero. If there is at least one hazard and all fractions are
one, the mean is one and the stall time is $h(t_o p+t_p)$.

Sources: A. Hartstein and T. R. Puzak, *Optimum Power/Performance Pipeline Depth*
(not read; unverified), MICRO-36, 2003, §2, Eq. (1); *The optimum pipeline depth for a
microprocessor* (not read; unverified), ISCA, 2002, §2, Eqs. (1)–(8). -/
noncomputable def pipelineTiming (n h p : ℕ) (tp tover α : ℝ) (β : Fin h → ℝ)
    (hn : 0 < n) (hp : 0 < p) (_ht : 0 < tp) (_ho : 0 < tover) (ha : 0 < α)
    (hb : ∀ i, β i ∈ Set.Icc (0 : ℝ) 1) :
    let s := tover + tp / p
    let b := n * s / α
    let g := (∑ i, β i) / h
    let u := ∑ i, β i * (tover * p + tp)
    { t : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ //
      t = (s, b, g, u, b + u, (b + u) / n) ∧
      p * s = tover * p + tp ∧ (α = 1 → b = n * s) ∧
      g ∈ Set.Icc (0 : ℝ) 1 ∧ u = g * h * (tover * p + tp) ∧
      (b + u) / n = (tover / α + g * h / n * tp) + tp / (α * p) + g * h / n * tover * p ∧
      (h = 0 → g = 0 ∧ u = 0) ∧
      (0 < h → (∀ i, β i = 1) → g = 1 ∧ u = h * (tover * p + tp)) } := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hs : 0 ≤ ∑ i, β i := Finset.sum_nonneg fun i _ => (hb i).1
  have hl : ∑ i, β i ≤ (h : ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hb i).2)
  have hg : (∑ i, β i) / h * h = ∑ i, β i := by
    by_cases hz : h = 0
    · subst h; simp
    exact div_mul_cancel₀ _ (by positivity)
  have hu : (∑ i, β i * (tover * p + tp)) = (∑ i, β i) / h * h * (tover * p + tp) := by
    rw [hg, Finset.sum_mul]
  refine ⟨_, rfl, ?_, ?_, ⟨div_nonneg hs (by positivity), ?_⟩, hu, ?_, ?_, ?_⟩
  · field_simp
  · intro he; rw [he, div_one]
  · by_cases hz : h = 0
    · simp [hz]
    exact (div_le_one (by positivity : 0 < (h : ℝ))).mpr hl
  · rw [hu]
    generalize (∑ i, β i) / (h : ℝ) = g
    field_simp
    ring
  · rintro rfl; simp
  · intro hh he
    have hh' : (h : ℝ) ≠ 0 := by positivity
    simp [he, hh']

end Cslib.ComputerScience.ProcessorPipelines
