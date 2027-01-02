/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.DinurGapAmplificationDefs

/-!
# Gap amplification and alphabet reduction as properties of maps

The degree of a variable in a 2CSP instance, and what it means for a map of 2CSP instances to be
a gap amplification or an alphabet reduction with given constants.

Source: I. Dinur, "The PCP theorem by gap amplification", Journal of the ACM 54 (2007),
12:1-12:44.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification

/-- **Degree of a variable in a 2CSP instance.** For a 2CSP instance $(n, \Sigma, C)$ and a
natural number $v$, the degree of $v$ is the number of entries $(u, w, P)$ of the list $C$ with
$u = v$ or $w = v$. -/
def cspDegree (I : CSPInstance) (v : ℕ) : ℕ :=
  (I.2.2.filter (fun c => c.1 = v ∨ c.2.1 = v)).length

/-- **Gap amplification with given constants.** Let $S_0, d, D, e, V$ be natural numbers and
$c, \alpha$ rationals. A map $T$ from 2CSP instances to 2CSP instances is a gap amplification
with constants $S_0, c, \alpha, d, D, e, V$ when $S_0 \ge 2$, $c > 1$, $0 < \alpha < 1$,
$d \ge 1$, $D \ge 1$, $V \ge 1$, and for every 2CSP instance $I$ with $n$ variables, alphabet
size $\Sigma \le S_0$ and $m$ constraints: $T(I)$ has at most $V(m + n + 1)$ variables,
alphabet size at most $\Sigma^e$ and at most $d m$ constraints; if $I$ is well-formed then so
is $T(I)$; for every natural number $v$, if $v$ has degree $k$ in $I$, then $v$ has degree
at most $D(k + 1)$ in $T(I)$; if some assignment gives $I$ value $1$ then some assignment
gives $T(I)$ value $1$; and for every rational $\delta$ with $0 < \delta \le 1$, if every assignment
gives $I$ value at most $1 - \delta$, then every assignment gives $T(I)$ value at most
$1 - \min(\alpha, c\delta)$. -/
def gapAmplification (S0 : ℕ) (c α : ℚ) (d D e V : ℕ) (T : CSPInstance → CSPInstance) : Prop :=
  2 ≤ S0 ∧ 1 < c ∧ 0 < α ∧ α < 1 ∧ 1 ≤ d ∧ 1 ≤ D ∧ 1 ≤ V ∧
    ∀ I : CSPInstance, I.2.1 ≤ S0 →
      (T I).1 ≤ V * (I.2.2.length + I.1 + 1) ∧ (T I).2.1 ≤ I.2.1 ^ e ∧
      (CSPWellFormed I → CSPWellFormed (T I)) ∧
      (T I).2.2.length ≤ d * I.2.2.length ∧
      (∀ v, cspDegree (T I) v ≤ D * (cspDegree I v + 1)) ∧
      ((∃ assign, cspVal I assign = 1) → ∃ assign, cspVal (T I) assign = 1) ∧
      ∀ (δ : ℚ), 0 < δ → δ ≤ 1 →
        (∀ assign, cspVal I assign ≤ 1 - δ) →
          ∀ assign, cspVal (T I) assign ≤ 1 - min α (c * δ)

/-- **Alphabet reduction with given constants.** Let $S_0, e, d', V$ be natural numbers and
$c', \alpha'$ rationals. A map $T$ from 2CSP instances to 2CSP instances is an alphabet reduction
with constants $S_0, e, c', \alpha', d', V$ when $S_0 \ge 2$, $e \ge 2$, $0 < c' \le 1$,
$0 < \alpha' < 1$, $d' \ge 1$, $V \ge 1$, and for every 2CSP instance $I$ with $n$ variables,
alphabet size at most $S_0^e$ and $m$ constraints: $T(I)$ has at most $V(n + 1)$ variables,
alphabet size at most $S_0$ and at most $d' m$ constraints; if $I$ is well-formed then so is
$T(I)$; if some assignment gives $I$ value $1$ then some assignment gives $T(I)$ value $1$; and
for every rational $\delta$ with $0 < \delta \le 1$, if every assignment gives $I$ value at most
$1 - \delta$, then every assignment gives $T(I)$ value at most $1 - \min(\alpha', c'\delta)$.

The bounds $S_0 \ge 2$ and $e \ge 2$ give $S_0^e > S_0$, so the reduction must genuinely shrink
the alphabet. -/
def alphabetReduction (S0 e : ℕ) (c' α' : ℚ) (d' V : ℕ)
    (T : CSPInstance → CSPInstance) : Prop :=
  2 ≤ S0 ∧ 2 ≤ e ∧ 0 < c' ∧ c' ≤ 1 ∧ 0 < α' ∧ α' < 1 ∧ 1 ≤ d' ∧ 1 ≤ V ∧
    ∀ I : CSPInstance, I.2.1 ≤ S0 ^ e →
      (T I).1 ≤ V * (I.1 + 1) ∧ (T I).2.1 ≤ S0 ∧
      (CSPWellFormed I → CSPWellFormed (T I)) ∧
      (T I).2.2.length ≤ d' * I.2.2.length ∧
      ((∃ assign, cspVal I assign = 1) → ∃ assign, cspVal (T I) assign = 1) ∧
      ∀ (δ : ℚ), 0 < δ → δ ≤ 1 →
        (∀ assign, cspVal I assign ≤ 1 - δ) →
          ∀ assign, cspVal (T I) assign ≤ 1 - min α' (c' * δ)

end MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification
