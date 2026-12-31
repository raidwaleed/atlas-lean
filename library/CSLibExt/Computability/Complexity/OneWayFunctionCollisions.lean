/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic

/-!
# One-way functions have negligible output collision probability

For a family $f$ of functions $f_n$ from $n$-bit strings to bitstrings, the output collision
probability at length $n$ is the probability that $f_n(x) = f_n(x')$ for independent uniform
$n$-bit strings $x$ and $x'$. It equals the inversion success probability, in the sense of
`Cslib.Complexity.Classes.invertSucc`, of the inverter that ignores the length and the image and
outputs its $n$ uniform coins as its guess. That inverter is polynomial-time computable, so the
output collision probability of every one-way function family is negligible. No injectivity,
regularity or length-preservation assumption is made.

## Main declarations

* `Cslib.Complexity.Classes.outputCollisionProb`: the output collision probability.
* `Cslib.Complexity.Classes.outputCollisionProb_eq_invertSucc_and_negligible`: the identity with
  the success probability of the guessing inverter, and negligibility for one-way families.

Source: O. Goldreich, Foundations of Cryptography, Volume 1: Basic Tools, Cambridge University
Press, 2001 (not read; unverified); the proof is derived here.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Classes

open MetaMathlibExt.ComplexityTheory

/-- **Output collision probability.** Let $f$ be a family of functions, $f_n$ mapping $n$-bit
strings to bitstrings, and let $n$ be a natural number. The output collision probability of $f$
at length $n$ is the fraction of the $2^{2n}$ pairs $(x, x')$ of $n$-bit strings such that
$f_n(x) = f_n(x')$, that is, the probability that $f_n(x) = f_n(x')$ for independent uniform
$n$-bit strings $x$ and $x'$. -/
noncomputable def outputCollisionProb (f : (n : ℕ) → (Fin n → Bool) → List Bool) (n : ℕ) : ℚ :=
  (Set.ncard {p : (Fin n → Bool) × (Fin n → Bool) | f n p.1 = f n p.2} : ℚ) / (2 : ℚ) ^ (2 * n)

/-- The first `n` bits of the list of an `n`-bit string `r`, with missing bits false, are `r`. -/
private theorem getD_ofFn {n : ℕ} (r : Fin n → Bool) (i : Fin n) :
    (List.ofFn r).getD i.val false = r i := by
  simp [List.getD_eq_getElem?_getD]

/-- The identity for a fixed length `n`. -/
private theorem outputCollisionProb_eq (f : (n : ℕ) → (Fin n → Bool) → List Bool) (n : ℕ) :
    outputCollisionProb f n = invertSucc f (fun t => t.2.2) n n := by
  have hset : {p : (Fin n → Bool) × (Fin n → Bool) |
        f n (fun i => (List.ofFn p.2).getD i.val false) = f n p.1} =
      {p : (Fin n → Bool) × (Fin n → Bool) | f n p.1 = f n p.2} := by
    ext p
    simp only [Set.mem_ofPred_eq, getD_ofFn]
    exact eq_comm
  simp only [outputCollisionProb, invertSucc, two_mul]
  rw [hset]

/-- The guessing inverter, which outputs its coins, is polynomial-time computable. -/
private theorem isPolyTime_guess :
    IsPolyTime (fun t : ℕ × List Bool × List Bool => t.2.2) :=
  PolyTimeKit.polySnd (PolyTimeKit.polySnd Cslib.Complexity.isPolyTime_id)

/-- **One-way functions have negligible output collision probability.** Let $f$ be a family of
functions, $f_n$ mapping $n$-bit strings to bitstrings. Two statements hold.

First, for every natural number $n$, the output collision probability of $f$ at length $n$, the
probability that $f_n(x) = f_n(x')$ for independent uniform $n$-bit strings $x$ and $x'$, equals
the inversion success probability of the guessing inverter against $f$ at length $n$ with $n$
coins. The guessing inverter maps a triple $(n, y, r)$ of a natural number and two bitstrings to
$r$: it ignores the length $n$ and the image $y$ and outputs its uniform coin string $r$, here an
$n$-bit string, so its guess needs no truncation or padding.

Second, if $f$ is a one-way function family, then its output collision probability is negligible
in $n$: for every natural number $c$ it is at most $1 / n^c$ for all large enough $n$. No
injectivity, regularity or length-preservation assumption on $f$ is made.

The guess $x'$ succeeds on the challenge $f_n(x)$ exactly when $f_n(x') = f_n(x)$, which gives
the identity. The guessing inverter is a polynomial-time projection, so hardness to invert with
$n$ coins makes its success probability negligible.

Source: O. Goldreich, Foundations of Cryptography, Volume 1: Basic Tools, Cambridge University
Press, 2001 (not read; unverified); the proof is derived here. -/
theorem outputCollisionProb_eq_invertSucc_and_negligible
    (f : (n : ℕ) → (Fin n → Bool) → List Bool) :
    (∀ n, outputCollisionProb f n = invertSucc f (fun t => t.2.2) n n) ∧
      (IsOneWayFunction f → Negligible (outputCollisionProb f)) := by
  refine ⟨outputCollisionProb_eq f, fun hf => ?_⟩
  have h := hf.2.2 Polynomial.X (fun t => t.2.2) isPolyTime_guess
  simp only [Polynomial.eval_X] at h
  have hfun : outputCollisionProb f = fun n => invertSucc f (fun t => t.2.2) n n :=
    funext (outputCollisionProb_eq f)
  rw [hfun]
  exact h

end Cslib.Complexity.Classes
