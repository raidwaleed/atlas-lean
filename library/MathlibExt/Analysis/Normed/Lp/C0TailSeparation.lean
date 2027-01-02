/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import MathlibExt.Analysis.Normed.Lp.DualC0

/-!
# Tail separation of null sequences in the supremum norm

The distance in `ℓ^∞(ℕ)` from a bounded complex sequence to the subspace `c₀(ℕ)` of null
sequences is the limit superior of the moduli of its terms; in particular `c₀(ℕ)` is closed.
The subspace is `MathlibExt.Analysis.Normed.Lp.DualC0.c0Submodule ℂ ℕ`.

* `infDist_c0Submodule_eq_limsup`: the formula for the distance. A null sequence `b` satisfies
  `‖a j‖ ≤ ‖a - b‖ + ‖b j‖` for every `j`, which gives the lower bound; cutting `a` off after
  finitely many terms gives null sequences that approach the bound.
* `isClosed_c0Submodule`: `c₀(ℕ)` is closed. A sequence at distance zero from `c₀(ℕ)` has moduli
  with limit superior zero.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, second edition, AMS, 2014, §0.2 (not read;
  unverified).
-/

@[expose] public section

namespace MathlibExt.Analysis.Normed.Lp.C0TailSeparationWanted

open scoped ENNReal Topology
open Filter MathlibExt.Analysis.Normed.Lp.DualC0

-- Membership in `c₀(ℕ)` is convergence to zero along `atTop`.
private lemma mem_c0Submodule_iff (b : lp (fun _ : ℕ => ℂ) ∞) :
    b ∈ c0Submodule ℂ ℕ ↔ Tendsto (fun j => (b : ℕ → ℂ) j) atTop (𝓝 0) := by
  rw [← Nat.cofinite_eq_atTop]
  rfl

private lemma isBoundedUnder_norm (a : lp (fun _ : ℕ => ℂ) ∞) :
    IsBoundedUnder (· ≤ ·) atTop fun j => ‖(a : ℕ → ℂ) j‖ :=
  isBoundedUnder_of ⟨‖a‖, fun j => lp.norm_apply_le_norm ENNReal.top_ne_zero a j⟩

private lemma isCoboundedUnder_norm (a : lp (fun _ : ℕ => ℂ) ∞) :
    IsCoboundedUnder (· ≤ ·) atTop fun j => ‖(a : ℕ → ℂ) j‖ :=
  (isBoundedUnder_of ⟨0, fun _ => norm_nonneg _⟩ :
    IsBoundedUnder (· ≥ ·) atTop fun j => ‖(a : ℕ → ℂ) j‖).isCoboundedUnder_le

/-- **Tail separation of null sequences in the supremum norm.** For every bounded complex
sequence $a \in \ell^\infty(\mathbb{N})$, its distance in the supremum norm
$\|a\|_\infty = \sup_j |a_j|$ to the subspace $c_0(\mathbb{N})$ of sequences tending to zero is
$$\operatorname{dist}(a, c_0(\mathbb{N})) = \inf_{b \in c_0(\mathbb{N})} \|a - b\|_\infty
  = \limsup_{j \to \infty} |a_j|.$$

Source: [G. Teschl, Mathematical Methods in Quantum Mechanics][teschl2014mathematical],
§0.2, (0.28) and the example after it, p. 16. The source states only that $c_0(\mathbb{N})$ is
closed in $\ell^\infty(\mathbb{N})$, by bounding $\|a - b\|_\infty$ below for every null
sequence $b$; it does not state the distance formula. -/
theorem infDist_c0Submodule_eq_limsup (a : lp (fun _ : ℕ => ℂ) ∞) :
    Metric.infDist a (c0Submodule ℂ ℕ : Set (lp (fun _ : ℕ => ℂ) ∞)) =
      limsup (fun j => ‖(a : ℕ → ℂ) j‖) atTop := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) (isBoundedUnder_norm a))
    -- `b` keeps the first `N` terms of `a`.
    have hb : Memℓp (fun j => if j < N then (a : ℕ → ℂ) j else 0) ∞ := by
      refine memℓp_infty ⟨‖a‖, ?_⟩
      rintro _ ⟨j, rfl⟩
      dsimp only
      split_ifs
      · exact lp.norm_apply_le_norm ENNReal.top_ne_zero a j
      · simp
    have hb₀ : (⟨_, hb⟩ : lp (fun _ : ℕ => ℂ) ∞) ∈ c0Submodule ℂ ℕ := by
      rw [mem_c0Submodule_iff]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with j hj
      exact (ite_eq_right hj.not_gt).symm
    refine (Metric.infDist_le_dist_of_mem hb₀).trans ?_
    rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le ((norm_nonneg _).trans (hN N le_rfl).le) fun j => ?_
    change ‖(a : ℕ → ℂ) j - (if j < N then (a : ℕ → ℂ) j else 0)‖ ≤ _
    split_ifs with hj
    · simpa using (norm_nonneg _).trans (hN N le_rfl).le
    · simpa using (hN j (not_lt.mp hj)).le
  · refine (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun b hb => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine limsup_le_of_le (isCoboundedUnder_norm a) ?_
    filter_upwards [((mem_c0Submodule_iff b).mp hb).norm.eventually_lt_const
      (by simpa using hε)] with j hj
    have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (a - b) j
    have h' := norm_le_norm_sub_add ((a : ℕ → ℂ) j) ((b : ℕ → ℂ) j)
    rw [dist_eq_norm]
    change ‖(a : ℕ → ℂ) j - (b : ℕ → ℂ) j‖ ≤ _ at h
    linarith

/-- **The null sequences form a closed subspace of $\ell^\infty$.** The subspace
$c_0(\mathbb{N})$ of complex sequences tending to zero is a closed subset of
$\ell^\infty(\mathbb{N})$ with the supremum norm.

Source: [G. Teschl, Mathematical Methods in Quantum Mechanics][teschl2014mathematical],
§0.2, the example after (0.28), p. 16. -/
theorem isClosed_c0Submodule :
    IsClosed (c0Submodule ℂ ℕ : Set (lp (fun _ : ℕ => ℂ) ∞)) := by
  refine isClosed_of_closure_subset fun a ha => ?_
  have h : limsup (fun j => ‖(a : ℕ → ℂ) j‖) atTop = 0 := by
    rw [← infDist_c0Submodule_eq_limsup]
    exact (Metric.mem_closure_iff_infDist_zero ⟨0, Submodule.zero_mem _⟩).mp ha
  refine (mem_c0Submodule_iff a).mpr (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  refine tendsto_order.mpr ⟨fun r hr => Eventually.of_forall fun j => hr.trans_le (norm_nonneg _),
    fun r hr => eventually_lt_of_limsup_lt (h.trans_lt hr) (isBoundedUnder_norm a)⟩

end MathlibExt.Analysis.Normed.Lp.C0TailSeparationWanted
