/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Periodic
public import Domains.Biology.SystemsBiology.MFALKGlobalAttractor

/-!
# Entrainment and detachment monotonicity of the MFALK

The chain model, its vector field, its right-end output and the two-sided persistence
hypothesis are those of `Domains.Biology.SystemsBiology.MFALKGlobalAttractor`: `MFALK.Rates`,
`MFALK.Rates.field`, `MFALK.Rates.output` and `MFALK.Rates.PersistentRates`. Solutions are
integral curves on `[0, ∞)`, as there; with time-varying rates `r t` the field at time `t` is
`(r t).field`. Sites and bonds are numbered from zero, so the page's site `i` is index `i - 1`
and its bond `i` is index `i`.

Source: Zarai, Margaliot and Tuller, "A deterministic mathematical model for bidirectional
excluded flow with Langmuir kinetics", PLoS ONE 12 (2017), doi:10.1371/journal.pone.0182178,
Eqs. (21)–(23), Theorem 1, Propositions 6–7 and the ribosome drop-off application.
-/

@[expose] public section

namespace WantedExt.Biology.SystemsBiology.MFALKEntrainmentWanted

open Set Filter Topology MFALK

/-- **Entrainment and detachment monotonicity of the MFALK.** Consider a chain of `m + 1` sites.

*Entrainment.* Let `r t` be time-varying rates (nonnegative by type) that are continuous in `t`,
uniformly bounded by some `B` and `T`-periodic with `T > 0`. Assume a uniform version of the
two-sided persistence hypothesis: for some `c > 0`, either at every time and every bond both
`λᵢ + βᵢ₊₁ > c` and `γᵢ + αᵢ₊₁ > c` (with zero site rates at `n + 1`, as in
`Rates.PersistentRates`), or `λᵢ > c` for all bonds and times, or `γᵢ > c` for all bonds and times;
and, with the same `c`, `λᵢ + γᵢ > c` on every internal bond at every time. Assume global existence:
from every initial state in the closed cube there is a solution, an integral curve of the
time-dependent field on `[0, ∞)`. Then there is a `T`-periodic `φ` with values in the open unit cube
such that every solution `x` starting in the closed cube satisfies `x t - φ t → 0`, and its output
`(r t).output (x t)` minus the `T`-periodic function
`(r t).output (φ t) = (λₙ + γₙ + βₙ + αₙ) φₙ - γₙ - βₙ` tends to `0`; and `φ` is the only
`T`-periodic function into the open cube with the first property.

*Monotonicity.* For constant rates `r` satisfying `Rates.PersistentRates` and with
`λᵢ + γᵢ > 0` on every internal bond: if two solutions start in the cube with `x 0 ≤ y 0`, then
`x t ≤ y t` for all `t ≥ 0`, and if moreover `x 0 ≠ y 0` then `x t i < y t i` for every `t > 0`
and every site `i`. Let `e s` be, for each `s ≥ 0`, a steady state in the closed cube of the
rates obtained by setting the detachment rate `αⱼ` (respectively the attachment rate `βⱼ`) of
site `j` to `s`. Then, at `s = αⱼ` (respectively `s = βⱼ`) and within `s ≥ 0` (a one-sided
derivative when the rate is zero), every component `e s i` has a negative (respectively
positive) derivative, and for every site `j` other than the last the output of `e s` has a
negative (respectively positive) derivative.

As on the page, the rates are continuous in time and solutions are classical: integral curves on
`[0, ∞)`, with a derivative at every time (from the right at time zero). Global existence of such
solutions from every initial state in the closed cube is a hypothesis, as on the page; main proves
it only for constant rates (`Rates.exists_solution`). Without it the convergence requirement on `φ`
could hold vacuously and `φ` need not be unique. The uniform bound `B` is on the page; it follows
from continuity and periodicity. Near the given rates the varied rates still satisfy both hypotheses
(they are strict inequalities, and raising an attachment or detachment rate keeps them), so near
`s = αⱼ` or `s = βⱼ` each `e s` is the unique steady state of
`Rates.globally_attracting_steadyState`.

Source: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Eqs. (21)–(23),
Theorem 1, Propositions 6–7 and the ribosome drop-off application; the persistence hypotheses
are the two-sided correction of `Rates.PersistentRates`, and the connectivity condition is read
with `λᵢ + γᵢ` on internal bonds. -/
public theorem_wanted entrainment_and_detachment_monotonicity (m : ℕ) :
    (∀ (r : ℝ → Rates (m + 1)) (T : ℝ), 0 < T → Function.Periodic r T →
      (∀ i, Continuous fun t => (r t).forward i) → (∀ i, Continuous fun t => (r t).backward i) →
      (∀ i, Continuous fun t => (r t).attach i) → (∀ i, Continuous fun t => (r t).detach i) →
      (∃ B : ℝ, ∀ t, (∀ i, ((r t).forward i : ℝ) ≤ B) ∧ (∀ i, ((r t).backward i : ℝ) ≤ B) ∧
        (∀ i, ((r t).attach i : ℝ) ≤ B) ∧ (∀ i, ((r t).detach i : ℝ) ≤ B)) →
      (∃ c : ℝ, 0 < c ∧
        ((∀ t, ((∀ i : Fin (m + 1), c < ((r t).forward i.castSucc : ℝ) + (r t).attach i) ∧
            c < (r t).forward (Fin.last (m + 1))) ∧
          ((∀ i : Fin (m + 1), c < ((r t).backward i.castSucc : ℝ) + (r t).detach i) ∧
            c < (r t).backward (Fin.last (m + 1)))) ∨
          (∀ t j, c < ((r t).forward j : ℝ)) ∨ (∀ t j, c < ((r t).backward j : ℝ))) ∧
        ∀ t, ∀ j : Fin m,
          c < ((r t).forward j.castSucc.succ : ℝ) + (r t).backward j.castSucc.succ) →
      (∀ a : Fin (m + 1) → ℝ, a ∈ Icc 0 1 → ∃ x : ℝ → Fin (m + 1) → ℝ,
        x 0 = a ∧ IsIntegralCurveOn x (fun t => (r t).field) (Ici 0)) →
      ∃ φ : ℝ → Fin (m + 1) → ℝ,
        (Function.Periodic φ T ∧ (∀ t i, φ t i ∈ Ioo (0 : ℝ) 1) ∧
          Function.Periodic (fun t => (r t).output (φ t)) T ∧
          ∀ x : ℝ → Fin (m + 1) → ℝ, IsIntegralCurveOn x (fun t => (r t).field) (Ici 0) →
            x 0 ∈ Icc 0 1 →
              Tendsto (fun t => x t - φ t) atTop (𝓝 0) ∧
              Tendsto (fun t => (r t).output (x t) - (r t).output (φ t)) atTop (𝓝 0)) ∧
        ∀ ψ : ℝ → Fin (m + 1) → ℝ, Function.Periodic ψ T → (∀ t i, ψ t i ∈ Ioo (0 : ℝ) 1) →
          (∀ x : ℝ → Fin (m + 1) → ℝ, IsIntegralCurveOn x (fun t => (r t).field) (Ici 0) →
            x 0 ∈ Icc 0 1 → Tendsto (fun t => x t - ψ t) atTop (𝓝 0)) → ψ = φ) ∧
    ∀ r : Rates (m + 1), r.PersistentRates →
      (∀ j : Fin m, 0 < (r.forward j.castSucc.succ : ℝ) + r.backward j.castSucc.succ) →
      (∀ x y : ℝ → Fin (m + 1) → ℝ, IsIntegralCurveOn x (fun _ => r.field) (Ici 0) →
        IsIntegralCurveOn y (fun _ => r.field) (Ici 0) → x 0 ∈ Icc 0 1 → y 0 ∈ Icc 0 1 →
          x 0 ≤ y 0 → (∀ t, 0 ≤ t → x t ≤ y t) ∧ (x 0 ≠ y 0 → ∀ t, 0 < t → ∀ i, x t i < y t i)) ∧
      (∀ (j : Fin (m + 1)) (e : ℝ → Fin (m + 1) → ℝ),
        (∀ s, 0 ≤ s → e s ∈ Icc 0 1 ∧
          ({ r with detach := Function.update r.detach j s.toNNReal } : Rates (m + 1)).field
            (e s) = 0) →
        (∀ i, ∃ d < 0, HasDerivWithinAt (fun s => e s i) d (Ici 0) (r.detach j)) ∧
        (j ≠ Fin.last m → ∃ d < 0, HasDerivWithinAt
          (fun s => ({ r with detach := Function.update r.detach j s.toNNReal } :
            Rates (m + 1)).output (e s)) d (Ici 0) (r.detach j))) ∧
      ∀ (j : Fin (m + 1)) (e : ℝ → Fin (m + 1) → ℝ),
        (∀ s, 0 ≤ s → e s ∈ Icc 0 1 ∧
          ({ r with attach := Function.update r.attach j s.toNNReal } : Rates (m + 1)).field
            (e s) = 0) →
        (∀ i, ∃ d > 0, HasDerivWithinAt (fun s => e s i) d (Ici 0) (r.attach j)) ∧
        (j ≠ Fin.last m → ∃ d > 0, HasDerivWithinAt
          (fun s => ({ r with attach := Function.update r.attach j s.toNNReal } :
            Rates (m + 1)).output (e s)) d (Ici 0) (r.attach j))

end WantedExt.Biology.SystemsBiology.MFALKEntrainmentWanted
