/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Defaultable claims and recovery of face value

Duffie and Singleton's continuous-time framework for defaultable claims, on a filtered probability
space indexed by the times `t ≥ 0`:

* `IsContingentClaim ℱ Z σ`: a contingent claim pays an `ℱ_σ`-measurable amount `Z` at a stopping
  time `σ`;
* `exDividendPrice ℱ r Q Z σ t`: its ex-dividend price at the time `t`, the conditional expectation
  under `Q` given `ℱ_t` of the amount discounted at the short rate `r`;
* `DefaultableClaim ℱ`: a defaultable claim, an underlying claim `(X, T)` and a default claim
  `(X', τ)`, and `DefaultableClaim.generatedClaim`, the contingent claim it generates;
* `DefaultableClaim.recoveryOfFaceValue`: the defaultable zero-coupon bond with recovery of face
  value.

## Conventions

Times are nonnegative reals and stopping times take values in `[0, ∞]`, as in Mathlib. The
discount factor integrates the short rate over real times, through `Real.toNNReal`. A contingent
claim is a pair `(Z, σ)` of an amount and a payment date.

## References

* For the definitions of this module, as credited on the repository page
  `graph/roadmap/Economics/asset-pricing-and-financial-risk/part-01/defaultable-zero-coupon-bonds/`
  `recovery-of-face-value.md`: [D. Duffie and K. J. Singleton, *Modeling Term Structures of
  Defaultable Bonds*][duffie1999defaultable] (Section 2.2 (contingent claims and their ex-dividend
  price (6), defaultable claims and the generated claim (7)) and Section 3.1 (the
  recovery-of-face-value formulation RFV)) (not read; unverified).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace Domains.Economics.Finance.DefaultableClaims

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- **Contingent claims.** Let $(\Omega, \mathcal{F}, P)$ be a probability space with a filtration
$(\mathcal{F}_t)_{t \ge 0}$ satisfying the usual conditions. A *contingent claim* $(Z, \sigma)$ pays
an $\mathcal{F}_\sigma$-measurable amount $Z$ at a stopping time $\sigma$.

Here stopping times take values in $[0, \infty]$. Allowing any filtration, without the usual
conditions, is introduced here; the setting above is the intended one.

Source: as defined on the repository page
`graph/roadmap/Economics/asset-pricing-and-financial-risk/part-01/defaultable-zero-coupon-bonds/`
`recovery-of-face-value.md`, which credits [D. Duffie and K. J. Singleton, *Modeling Term
Structures of Defaultable Bonds*][duffie1999defaultable] (Section 2.2 (contingent claims and their
ex-dividend price (6), defaultable claims and the generated claim (7)) and Section 3.1 (the
recovery-of-face-value formulation RFV)) (not read; unverified). -/
def IsContingentClaim (ℱ : Filtration ℝ≥0 m0) (Z : Ω → ℝ) (σ : Ω → WithTop ℝ≥0) : Prop :=
  ∃ hσ : IsStoppingTime ℱ σ, Measurable[hσ.measurableSpace] Z

/-- **Ex-dividend price of a contingent claim.** Let $(\Omega, \mathcal{F}, P)$ be a probability
space with a filtration $(\mathcal{F}_t)_{t \ge 0}$ satisfying the usual conditions, let $r$ be a
predictable short-rate process, and let $Q$ be an equivalent martingale measure for $r$. The
ex-dividend price of a contingent claim $(Z, \sigma)$ at a time $t < \sigma$ is

$$
U_t = E^Q_t\Big[\exp\Big(-\int_t^\sigma r_u \, du\Big) Z\Big],
$$

where $E^Q_t$ is the expectation under $Q$ given $\mathcal{F}_t$, and the existence of this
expectation is part of the assumption that $Q$ exists.

Here the price is this conditional expectation at every time $t$, of which the times $t < \sigma$
are the intended ones; on the event $\{\sigma = \infty\}$ the integral is over an empty interval,
and where the expectation does not exist the conditional expectation is $0$. Allowing any
filtration, any short-rate process and any measure $Q$ is introduced here; the setting above is the
intended one.

Source: as defined on the repository page
`graph/roadmap/Economics/asset-pricing-and-financial-risk/part-01/defaultable-zero-coupon-bonds/`
`recovery-of-face-value.md`, which credits [D. Duffie and K. J. Singleton, *Modeling Term
Structures of Defaultable Bonds*][duffie1999defaultable] (Section 2.2 (contingent claims and their
ex-dividend price (6), defaultable claims and the generated claim (7)) and Section 3.1 (the
recovery-of-face-value formulation RFV)) (not read; unverified). -/
noncomputable def exDividendPrice (ℱ : Filtration ℝ≥0 m0) (r : ℝ≥0 → Ω → ℝ) (Q : Measure Ω)
    (Z : Ω → ℝ) (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0) : Ω → ℝ :=
  Q[fun ω => Real.exp (-∫ u in (t : ℝ)..(((σ ω).untopD t : ℝ≥0) : ℝ), r u.toNNReal ω) * Z ω | ℱ t]

/-- **Defaultable claims.** Let $(\Omega, \mathcal{F}, P)$ be a probability space with a filtration
$(\mathcal{F}_t)_{t \ge 0}$ satisfying the usual conditions, in which a contingent claim
$(Z, \sigma)$ pays an $\mathcal{F}_\sigma$-measurable amount $Z$ at a stopping time $\sigma$. A
*defaultable claim* $((X, T), (X', \tau))$ consists of an underlying claim, the obligation to pay
$X$ at the date $T$, and a default claim: the issuer defaults at the stopping time $\tau$ and the
holder then receives $X'$.

Here the underlying claim $(X, T)$ and the default claim $(X', \tau)$ are contingent claims. The
Lean form is introduced here. Allowing any filtration, without the usual conditions, is introduced
here; the setting above is the intended one.

Source: as defined on the repository page
`graph/roadmap/Economics/asset-pricing-and-financial-risk/part-01/defaultable-zero-coupon-bonds/`
`recovery-of-face-value.md`, which credits [D. Duffie and K. J. Singleton, *Modeling Term
Structures of Defaultable Bonds*][duffie1999defaultable] (Section 2.2 (contingent claims and their
ex-dividend price (6), defaultable claims and the generated claim (7)) and Section 3.1 (the
recovery-of-face-value formulation RFV)) (not read; unverified). -/
structure DefaultableClaim (ℱ : Filtration ℝ≥0 m0) where
  -- The amount `X` of the underlying claim.
  X : Ω → ℝ
  -- The date `T` of the underlying claim.
  T : Ω → WithTop ℝ≥0
  -- The amount `X'` of the default claim.
  X' : Ω → ℝ
  -- The default time `τ`.
  τ : Ω → WithTop ℝ≥0
  -- The underlying claim `(X, T)` is a contingent claim.
  isContingentClaim_underlying : IsContingentClaim ℱ X T
  -- The default claim `(X', τ)` is a contingent claim.
  isContingentClaim_default : IsContingentClaim ℱ X' τ

attribute [nolint docBlame] DefaultableClaim.X DefaultableClaim.T DefaultableClaim.X'
  DefaultableClaim.τ

namespace DefaultableClaim

variable {ℱ : Filtration ℝ≥0 m0}

/-- **The contingent claim generated by a defaultable claim.** Let $(\Omega, \mathcal{F}, P)$ be a
probability space with a filtration $(\mathcal{F}_t)_{t \ge 0}$ satisfying the usual conditions. A
defaultable claim $((X, T), (X', \tau))$, the obligation to pay $X$ at the date $T$ together with
the payment of $X'$ at the default time $\tau$, generates the contingent claim paid at
$\sigma = \min(T, \tau)$ of amount

$$
Z = X \mathbf{1}_{\{T < \tau\}} + X' \mathbf{1}_{\{\tau \le T\}},
$$

so a default at the maturity date itself, $\tau = T$, is settled by the default claim.

Here the generated claim is the pair of its amount $Z$ and its payment date $\sigma$. The Lean form
is introduced here.

Source: as defined on the repository page
`graph/roadmap/Economics/asset-pricing-and-financial-risk/part-01/defaultable-zero-coupon-bonds/`
`recovery-of-face-value.md`, which credits [D. Duffie and K. J. Singleton, *Modeling Term
Structures of Defaultable Bonds*][duffie1999defaultable] (Section 2.2 (contingent claims and their
ex-dividend price (6), defaultable claims and the generated claim (7)) and Section 3.1 (the
recovery-of-face-value formulation RFV)) (not read; unverified). -/
noncomputable def generatedClaim (D : DefaultableClaim ℱ) : (Ω → ℝ) × (Ω → WithTop ℝ≥0) :=
  (fun ω => if D.T ω < D.τ ω then D.X ω else D.X' ω, fun ω => min (D.T ω) (D.τ ω))

/-- **Defaultable zero-coupon bond with recovery of face value.** Let $(\Omega, \mathcal{F}, P)$ be
a probability space with a filtration $(\mathcal{F}_t)_{t \ge 0}$ satisfying the usual conditions,
in which a defaultable claim $((X, T), (X', \tau))$ pays $X$ at the date $T$ on $\{T < \tau\}$ and
$X'$ at the default time $\tau$ on $\{\tau \le T\}$. Under *recovery of face value*, a defaultable
zero-coupon bond with face value $F$ and maturity $T$ is the defaultable claim with $X = F$ and
$X' = (1 - L_\tau) F$, for a (possibly random) fractional loss process $L$: on $\{\tau \le T\}$ the
holder receives the fraction $1 - L_\tau$ of the face value immediately at default, and on
$\{\tau > T\}$ the face value at $T$. The source takes the face value to be $1$; a general face
value $F$ is this page's convention.

Here the maturity is a fixed time, $L_\tau$ is the value of $L$ at the default time, and the default
claim is a contingent claim, that is, $L_\tau$ is $\mathcal{F}_\tau$-measurable; on the event
$\{\tau = \infty\}$, where the default claim is never paid, $L_\tau$ is the value of $L$ at the time
$0$. That $L$ takes values in $[0, 1]$ is the page's assumption; the definition does not use it.
Allowing any filtration, without the usual conditions, is introduced here; the setting above is the
intended one.

Source: as defined on the repository page
`graph/roadmap/Economics/asset-pricing-and-financial-risk/part-01/defaultable-zero-coupon-bonds/`
`recovery-of-face-value.md`, which credits [D. Duffie and K. J. Singleton, *Modeling Term
Structures of Defaultable Bonds*][duffie1999defaultable] (Section 2.2 (contingent claims and their
ex-dividend price (6), defaultable claims and the generated claim (7)) and Section 3.1 (the
recovery-of-face-value formulation RFV)) (not read; unverified). -/
def recoveryOfFaceValue (F : ℝ) (T : ℝ≥0) (L : ℝ≥0 → Ω → ℝ) (_hL01 : ∀ t ω, 0 ≤ L t ω ∧ L t ω ≤ 1)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (hL : Measurable[hτ.measurableSpace] fun ω => L ((τ ω).untopD 0) ω) : DefaultableClaim ℱ where
  X := fun _ => F
  T := fun _ => T
  X' := fun ω => (1 - L ((τ ω).untopD 0) ω) * F
  τ := τ
  isContingentClaim_underlying := ⟨isStoppingTime_const ℱ T, measurable_const⟩
  isContingentClaim_default := ⟨hτ, (measurable_const.sub hL).mul measurable_const⟩

end DefaultableClaim

end Domains.Economics.Finance.DefaultableClaims
