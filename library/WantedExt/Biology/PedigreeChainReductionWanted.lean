/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.LanderGreenLikelihoodEqForward
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace WantedExt.Biology.PedigreeChainReductionWanted

open Finset
open WantedExt.Biology.StatisticalGenetics.LanderGreenWanted

open Classical in
/-- **Chain reduction of pedigree selectors.** Number the individuals of a finite pedigree so
that parents precede children. Each meiosis enters one of the child's two haplotype slots,
and no slot receives two meioses. Suppose the first $l$ of the $l+k$ meioses form a directed
chain. Every chain vertex has exactly one incoming meiosis; every nonterminal chain vertex
is untyped and has no outgoing meiosis other than its chain edge. A chain selector is on
when it selects the slot filled by the incoming meiosis at its own parent.

At each of $m+1$ loci, slots without an incoming meiosis draw alleles independently from
a common probability law on a finite alphabet. Other slots copy the selected parental
allele. The emission $q_i(x)$ averages a nonnegative marker weight depending only on the
typed individuals' allele pairs. The interval parameters satisfy $0\leq\theta_i\leq 1/2$.

The marker likelihood is the sum of the final forward vector on states $(c,y)$, where
$c\in\{0,\ldots,l\}$ counts on selectors and $y\in\{0,1\}^k$ retains the outside selectors.
Any representative with that count and those outside selectors gives the emission.
The class prior is $\binom{l}{c}2^{-(l+k)}$. Its transition to $(c',y')$ multiplies the
ordinary outside transition by the probability that $d$ on selectors turn off and $g$
off selectors turn on, summed over all feasible pairs satisfying $c-d+g=c'$.

Source: D. Geiger, C. Meek and Y. Wexler, “Speeding up HMM algorithms for genetic linkage
analysis via chain reductions of the state space,” Bioinformatics 25 (2009), §4.2,
Theorem 2. -/
theorem_wanted likelihood_eq_chain_reduced_forward
    (p a l k m : ℕ)
    (parent : Fin (l + k) → Fin p)
    (dest : Fin (l + k) → Fin p × Bool)
    (_horder : ∀ e, parent e < (dest e).1)
    (_hslots : Function.Injective dest)
    (v : Fin (l + 1) → Fin p) (slot : Fin (l + 1) → Bool)
    (typed : Finset (Fin p))
    (_hchain : ∀ j : Fin l,
      parent (Fin.castAdd k j) = v j.castSucc ∧
      dest (Fin.castAdd k j) = (v j.succ, slot j.succ))
    (_hin : ∀ j : Fin (l + 1), ∃ e : Fin (l + k),
      dest e = (v j, slot j) ∧
      ∀ e' : Fin (l + k), (dest e').1 = v j → e' = e)
    (_hout : ∀ (j : Fin l) (e : Fin (l + k)),
      parent e = v j.castSucc → e = Fin.castAdd k j)
    (_huntyped : ∀ j : Fin l, v j.castSucc ∉ typed)
    (θ : ℕ → ℝ) (_hθ : ∀ i : Fin m, 0 ≤ θ i ∧ θ i ≤ (1 / 2 : ℝ))
    (freq : ℕ → Fin a → ℝ)
    (_hfreq : ∀ i : Fin (m + 1),
      (∀ z, 0 ≤ freq i z) ∧ (∑ z : Fin a, freq i z) = 1)
    (marker : ℕ → ({w : Fin p // w ∈ typed} → Bool → Fin a) → ℝ)
    (_hmarker : ∀ (i : Fin (m + 1)) g, 0 ≤ marker i g)
    (rep : (Fin (l + 1) × InheritanceVector k) → InheritanceVector (l + k))
    (_hcount : ∀ r, (Finset.univ.filter (fun j : Fin l =>
      rep r (Fin.castAdd k j) = slot j.castSucc)).card = r.1.val)
    (_hrest : ∀ r (j : Fin k), rep r (Fin.natAdd l j) = r.2 j) :
    let q : ℕ → InheritanceVector (l + k) → ℝ := fun i x =>
      ∑ g : (Fin p × Bool) → Fin a,
        marker i (fun w b => g (w.1, b)) *
          (∏ h ∈ Finset.univ.filter (fun h : Fin p × Bool =>
            ∀ e : Fin (l + k), dest e ≠ h), freq i (g h)) *
          (∏ e : Fin (l + k),
            if g (dest e) = g (parent e, x e) then (1 : ℝ) else 0)
    let R := Fin (l + 1) × InheritanceVector k
    let B : ℝ → Fin (l + 1) → Fin (l + 1) → ℝ := fun t c c' =>
      ∑ d ∈ Finset.range (c.val + 1),
        ∑ g ∈ Finset.range (l - c.val + 1),
          if c.val - d + g = c'.val then
            (Nat.choose c.val d : ℝ) * (Nat.choose (l - c.val) g : ℝ) *
              t ^ (d + g) * (1 - t) ^ (l - (d + g))
          else 0
    let α : ℕ → R → ℝ :=
      Nat.rec (motive := fun _ : ℕ => R → ℝ)
        (fun s => (Nat.choose l s.1.val : ℝ) * uniformPrior (l + k) * q 0 (rep s))
        (fun i prev s => q (i + 1) (rep s) *
          ∑ u : R, prev u * B (θ i) u.1 s.1 * transition (θ i) u.2 s.2)
    likelihood m θ q = ∑ s : R, α m s

end WantedExt.Biology.PedigreeChainReductionWanted
