/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Privacy.Basic
public import CSLibExt.Privacy.DiscreteMechanisms

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace WantedExt.Biology.BeaconMembershipWanted

/-- **Biased randomized response.** The output law on `Bool` of the randomizing device with
bias `b` applied to a stored bit `x`, built from the library's randomized response
`CSLibExt.Privacy.DiscreteMechanisms.rrMech`, which reports its input bit with probability `b`
and its negation otherwise. A first coin, `rrMech b _ _ true`, comes up `true` with probability
`b`, and then the device reports `x`; otherwise it reports the output of `rrMech b _ _ x`, which is
`x` with probability `b` and `!x` with probability `1 - b`. -/
public noncomputable def biasedRandomizedResponse (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (x : Bool) : PMF Bool :=
  (CSLibExt.Privacy.DiscreteMechanisms.rrMech b hb0 hb1 true).bind fun c =>
    if c then PMF.pure x else CSLibExt.Privacy.DiscreteMechanisms.rrMech b hb0 hb1 x

/-- **Biased randomized response for beacon answers.** Let `0 < b < 1`. Then:

* for each stored bit `x`, the device reports `x` with probability `1 - (1 - b) ^ 2` and `!x` with
  probability `(1 - b) ^ 2`; with `x = true` and `x = false` these are the probabilities of a "yes"
  answer given a true "yes" and given a true "no";
* as a mechanism on one bit, with any two bits as neighbours, the law of the device is
  `ε`-differentially private (`Cslib.Crypto.Privacy.DifferentiallyPrivate` with `δ = 0`) for
  `ε = |log (1 / (1 - b) ^ 2 - 1)|`;
* for `b = 1 / 2` this `ε` is `log 3`;
* for each bit the device has the same output law as
  `CSLibExt.Privacy.DiscreteMechanisms.rrMech (2 * b - b ^ 2)`, which reports the true bit with
  probability `2 * b - b ^ 2`; the two bounds `0 ≤ 2 * b - b ^ 2 ≤ 1` that `rrMech` takes are
  hypotheses of this clause.

Sources: M. M. A. Aziz, R. Ghasemi, M. Waliullah and N. Mohammed, "Aftermath of Bustamante attack
on genomic beacon service", BMC Medical Genomics 10 (Suppl. 2) (2017), Algorithms 1 and 2 and
Theorem 1, https://doi.org/10.1186/s12920-017-0278-x (not read; unverified). -/
public theorem_wanted biasedRandomizedResponse_spec (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) :
    (∀ x : Bool,
      biasedRandomizedResponse b hb0.le hb1.le x x = ENNReal.ofReal (1 - (1 - b) ^ 2) ∧
        biasedRandomizedResponse b hb0.le hb1.le x (!x) = ENNReal.ofReal ((1 - b) ^ 2)) ∧
    Cslib.Crypto.Privacy.DifferentiallyPrivate (fun _ _ : Bool => True)
      (fun x => (biasedRandomizedResponse b hb0.le hb1.le x).toMeasure)
      |Real.log (1 / (1 - b) ^ 2 - 1)| 0 ∧
    (b = 1 / 2 → |Real.log (1 / (1 - b) ^ 2 - 1)| = Real.log 3) ∧
    ∀ (h0 : 0 ≤ 2 * b - b ^ 2) (h1 : 2 * b - b ^ 2 ≤ 1) (x : Bool),
      biasedRandomizedResponse b hb0.le hb1.le x =
        CSLibExt.Privacy.DiscreteMechanisms.rrMech (2 * b - b ^ 2) h0 h1 x

end WantedExt.Biology.BeaconMembershipWanted
