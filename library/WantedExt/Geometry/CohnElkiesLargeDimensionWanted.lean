/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Instances.EReal.Lemmas
public import MathlibExt.Geometry.Spherical.CohnElkiesAdmissible

/-!
# The full Cohn–Elkies program in large dimension

Two statements from which the limit $A_d/\sqrt d\to1/\pi$ of the rooted infima
$A_d=\inf_f Q(f)^{1/d}$ would follow: the lower side of the limit, and a Fourier pair whose sign
change gives the upper side. Both are on the admissible functions and quotients of
`MathlibExt.Geometry.Spherical.CohnElkiesAdmissible`. They are claimed in preprints and are not
proved here.
-/

set_option autoImplicit false

open Filter MathlibExt.Geometry.CohnElkies MathlibExt.Geometry.PackingBounds
open scoped FourierTransform Topology

namespace WantedExt.Geometry.CohnElkiesLargeDimensionWanted

/-- **Lower side of the rooted Cohn–Elkies limit.** For $d\in\mathbb N$ call a complex Schwartz
function $f$ on $\mathbb R^d$ admissible if $f$ and its Fourier transform $\hat f$, with kernel
$e^{-2\pi ix\cdot\xi}$, are real-valued, $\hat f\ge0$ everywhere, $\hat f(0)>0$, and $f(x)\le0$
whenever $\|x\|\ge1$. Put $Q(f)=f(0)/\hat f(0)$.

The statement to prove here: for every real $c$ with $0<c<1/\pi$,
$$\liminf_{d\to\infty}\frac1{\sqrt d}\inf_f Q(f)^{1/d}\ \ge\ c ,$$
where the infimum is over the admissible functions $f$ in dimension $d$. The lower limit is taken
in the extended real numbers.

It is claimed in OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 1
(version of 6 August 2026; a preprint), §3, inequality (31) in the proof of Theorem 3.8, p. 10
(not read; unverified). It also follows from A. Lewis, *Soft-edge extremal theory for Fourier sign
uncertainty and the Cohn–Elkies bound*, preprint (2026), https://hexagonmath.org/2612.00838,
Corollary 5.9. -/
public theorem_wanted le_liminf_rooted_quotient (c : ℝ) (hc₀ : 0 < c) (hc : c < 1 / Real.pi) :
    (c : EReal) ≤ liminf (fun d : ℕ ↦
      ((1 / √(d : ℝ) * ⨅ f : FullAdmissible d, fullQuotient f ^ (1 / (d : ℝ)) : ℝ) : EReal)) atTop

/-- **Sign-change radius of a Fourier pair in large dimension.** The statement to prove here: there
is $\epsilon_0>0$ such that for every fixed $0<\epsilon<\epsilon_0$ and every sufficiently large
dimension $d$ there are real radial Schwartz functions $f_-,f_+,f_0$ on $\mathbb R^d$ and a radius
$R_{\epsilon,d}>0$ with $f_+>0$ everywhere, with $f_-(x)<0<f_0(x)$ whenever
$\|x\|\ge R_{\epsilon,d}$, and with
$$\widehat{f_-}=f_+,\qquad\widehat{f_0}=f_0,\qquad f_-(0)=f_+(0)>0,\qquad f_0(0)=0 ,$$
and moreover the limit of $R_{\epsilon,d}/\sqrt d$ as $d\to\infty$ exists for every
$0<\epsilon<\epsilon_0$ and tends to $1/\pi$ as $\epsilon\downarrow0$. The Fourier transform has the
kernel $e^{-2\pi ix\cdot\xi}$.

It is claimed in OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 1
(version of 6 August 2026; a preprint), §4, Theorem 4.1, p. 11 (not read; unverified). It also
follows from A. Lewis, *Soft-edge extremal theory for Fourier sign uncertainty and the Cohn–Elkies
bound*, preprint (2026), https://hexagonmath.org/2612.00838, Proposition 5.7 and Corollary 5.9,
with one further step for the strict signs. -/
public theorem_wanted exists_fourier_pair_sign_change_radius :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ (R : ℝ → ℕ → ℝ) (L : ℝ → ℝ),
      (∀ ε, 0 < ε → ε < ε₀ → ∀ᶠ d : ℕ in atTop, 0 < R ε d ∧
        ∃ fMinus fPlus fZero : TestFunction d,
          (∀ f ∈ ({fMinus, fPlus, fZero} : Set (TestFunction d)),
            (∀ x, (f x).im = 0) ∧ ∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧
          (∀ x, 0 < (fPlus x).re) ∧
          (∀ x, R ε d ≤ ‖x‖ → (fMinus x).re < 0 ∧ 0 < (fZero x).re) ∧
          𝓕 fMinus = fPlus ∧ 𝓕 fZero = fZero ∧
          fMinus 0 = fPlus 0 ∧ 0 < (fPlus 0).re ∧ fZero 0 = 0) ∧
      (∀ ε, 0 < ε → ε < ε₀ → Tendsto (fun d : ℕ ↦ R ε d / √(d : ℝ)) atTop (𝓝 (L ε))) ∧
      Tendsto L (𝓝[>] 0) (𝓝 (1 / Real.pi))

end WantedExt.Geometry.CohnElkiesLargeDimensionWanted
