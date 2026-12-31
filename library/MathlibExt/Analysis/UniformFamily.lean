/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.RCLike.Basic
public import MathlibExt.Algebra.Algebra.FunctionAlgebra
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform approximation by families of functions

The domain is an arbitrary set. A function algebra in the sense of `Set.IsFunctionAlgebra`
can be empty and need not contain the constant one.
-/

@[expose] public section

namespace UniformFamily

variable {X E 𝕜 : Type*}

/-- A family $A$ uniformly approximates $f$ on $X$ if for every real $\varepsilon>0$ there is
one $g\in A$ such that $\|f(x)-g(x)\|<\varepsilon$ for every $x\in X$. This definition uses
only subtraction and a real-valued norm. For real or complex values the norm is the absolute
value.

Source: Jiří Lebl, *Guide to Cultivating Complex Analysis*, version 1.10 (November 5, 2026),
§9.2, paragraph before Exercise 9.2.1, p. 211 (not read; unverified). -/
def approx [Sub E] [Norm E] (A : Set (X → E)) (f : X → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g ∈ A, ∀ x, ‖f x - g x‖ < ε

/-- On any set $X$, let $A$ and $B$ be families of functions into a seminormed additive
group. If $B$ uniformly approximates $f$ and $A$ uniformly approximates every member of $B$,
then $A$ uniformly approximates $f$.

Source: Jiří Lebl, *Guide to Cultivating Complex Analysis*, version 1.10 (November 5, 2026),
§9.2, Exercise 9.2.1(c), p. 211 (not read; unverified). The extension to seminormed additive
groups is derived here. -/
theorem approx_transitive [SeminormedAddGroup E] (A B : Set (X → E)) (f : X → E)
    (hf : approx B f) (hB : ∀ g ∈ B, approx A g) : approx A f := by
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨a, ha, hga⟩ := hB g hg (ε / 2) (half_pos hε)
  refine ⟨a, ha, fun x => ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g x) _).trans_lt
    ((add_lt_add (hfg x) (hga x)).trans_eq (add_halves ε))

private theorem approx_sum_smul [SeminormedRing E] {A : Set (X → E)}
    (hadd : ∀ g ∈ A, ∀ h ∈ A, g + h ∈ A) (hsmul : ∀ c : E, ∀ g ∈ A, c • g ∈ A)
    {n : ℕ} (hn : 0 < n) (c : Fin n → E) (f : Fin n → X → E)
    (hf : ∀ i, approx A (f i)) : approx A (fun x => ∑ i, c i * f i x) := by
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt hε (∑ i, ‖c i‖)
  obtain ⟨g, hg⟩ := Classical.skolem.mp fun i => hf i δ hδ
  refine ⟨∑ i, c i • g i, ?_, fun x => ?_⟩
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    exact Finset.sum_induction_nonempty _ (· ∈ A) (fun a b ha hb => hadd a ha b hb)
      Finset.univ_nonempty (fun i _ => hsmul (c i) (g i) (hg i).1)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
    refine (norm_sum_le _ _).trans_lt (lt_of_le_of_lt ?_ hsmall)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => norm_mul_le_of_le le_rfl ((hg i).2 x).le

variable [RCLike 𝕜]

/-- Let $A$ be a real or complex function algebra on any set $X$, with every member bounded.
For $n>0$, if $A$ uniformly approximates each $f_i$ for $1\le i\le n$, it uniformly
approximates $\sum_i c_i f_i$ for arbitrary scalars $c_i$. The boundedness hypothesis
`_hb` is retained from the statement but is not needed for finite linear combinations.
The list is nonempty because the algebra itself is allowed to be empty.

Source: Jiří Lebl, *Guide to Cultivating Complex Analysis*, version 1.10 (November 5, 2026),
§9.2, Exercise 9.2.1(b), p. 211 (not read; unverified). -/
theorem approx_linear_combination (A : Set (X → 𝕜)) (n : ℕ) (hA : A.IsFunctionAlgebra)
    (_hb : ∀ g ∈ A, ∃ B : ℝ, ∀ x, ‖g x‖ ≤ B) (hn : 0 < n)
    (c : Fin n → 𝕜) (f : Fin n → X → 𝕜) (hf : ∀ i, approx A (f i)) :
    approx A (fun x => ∑ i, c i * f i x) :=
  approx_sum_smul hA.1 hA.2.2 hn c f hf

private theorem approx_pow_of_mul_mem {A : Set (X → 𝕜)} {f : X → 𝕜}
    (hmul : ∀ g ∈ A, ∀ h ∈ A, g * h ∈ A) (hb : ∀ g ∈ A, ∃ B : ℝ, ∀ x, ‖g x‖ ≤ B)
    (hf : approx A f) (n : ℕ) (hn : 1 ≤ n) : approx A (fun x => f x ^ n) := by
  obtain ⟨u, hu, hfu⟩ := hf 1 one_pos
  obtain ⟨B, hB⟩ := hb u hu
  have hfB (x : X) : f x ∈ Metric.closedBall (0 : 𝕜) (1 + B) := by
    apply (dist_triangle (f x) (u x) 0).trans
    rw [dist_zero_right, dist_eq_norm]
    exact add_le_add (hfu x).le (hB x)
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.mem_uniformity_dist.mp
    ((isCompact_closedBall (0 : 𝕜) (1 + B)).uniformContinuousAt_of_continuousAt
      (fun z => z ^ n) (fun _ _ => (continuous_id.pow n).continuousAt)
      (Metric.dist_mem_uniformity hε))
  obtain ⟨g, hg, hfg⟩ := hf δ hδ
  refine ⟨g ^ n, ?_, fun x => ?_⟩
  · have hne := Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)
    simpa using Finset.prod_induction_nonempty (fun _ => g) (· ∈ A)
      (fun a b ha hb => hmul a ha b hb) hne (fun _ _ => hg)
  · have hd : dist (f x) (g x) < δ := by rw [dist_eq_norm]; exact hfg x
    rw [Pi.pow_apply, ← dist_eq_norm]
    exact hclose hd (hfB x)

/-- For a real or complex function algebra $A$ of bounded functions on an arbitrary set $X$,
if $A$ uniformly approximates $f$, it uniformly approximates $x\mapsto f(x)^n$ for every
integer $n\ge 1$. The constant one need not belong to $A$.

Source: Jiří Lebl, *Guide to Cultivating Complex Analysis*, version 1.10 (November 5, 2026),
§9.2, Exercise 9.2.1(a), p. 211 (not read; unverified). -/
theorem approx_positive_power (A : Set (X → 𝕜)) (f : X → 𝕜) (hA : A.IsFunctionAlgebra)
    (hb : ∀ g ∈ A, ∃ B : ℝ, ∀ x, ‖g x‖ ≤ B) (hf : approx A f) :
    ∀ n : ℕ, 1 ≤ n → approx A (fun x => f x ^ n) :=
  approx_pow_of_mul_mem hA.2.1 hb hf

end UniformFamily
