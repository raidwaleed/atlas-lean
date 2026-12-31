/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Data.PNat.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Biparental Moran model with selection on death

The state records carriers and conditional ancestry probabilities at an unlinked locus.
The deterministic trajectory is the unique solution of the genome-mass system for positive
selection and an initial frequency strictly between zero and one.

## References

* [C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the biparental
  Moran model–finite selection* (arXiv:2502.01178v3, Theorem 1.1 and
  (2.11)–(2.12))][coronLeJan2026] (not read; unverified)
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Domains.Biology.PopulationGenetics.BiparentalMoran

variable {N : ℕ+}

/-- **A draw of the biparental Moran model.** An ordered triple $(m, f, i)$ of individuals of the
population: the mother $m$, the father $f$ and the individual $i$ that their offspring replaces,
with coincidences allowed.

Source: as defined on the repository page
`genome-share-of-advantaged-ancestors-in-the-biparental-moran-model.md` in the folder
`genetic-contribution-of-advantaged-ancestors/` of
`graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/`, which credits
[C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the biparental Moran
model–finite selection*][coronLeJan2026] (numbering as in the preprint arXiv:2502.01178v3:
Theorem 1.1, Corollary 1.2 and the remark after it, Propositions 2.2, 2.4 and 2.7, Eqs.
(2.11)–(2.12)) (not read; unverified). -/
abbrev Draw (N : ℕ+) := Fin N × Fin N × Fin N

-- An independent draw for each step and possible pre-step carrier set. Only the draw
-- indexed by the actual carrier set at that step is used.
abbrev Tape (N : ℕ+) := ℕ × Finset (Fin N) → Draw N

/-- **Death weight of a draw.** For the selection parameter $s$ and the set $A$ of advantaged
individuals, the draw $d$ has weight $1$ if the individual it replaces is in $A$ and $1 + s$
otherwise.

Here $s$ is any real number, and the weight $1 + s$ is replaced by $0$ when $1 + s < 0$. Allowing
this is introduced here; the page's $s > 0$ is the intended one.

Source: as defined on the repository page
`genome-share-of-advantaged-ancestors-in-the-biparental-moran-model.md` in the folder
`genetic-contribution-of-advantaged-ancestors/` of
`graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/`, which credits
[C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the biparental Moran
model–finite selection*][coronLeJan2026] (numbering as in the preprint arXiv:2502.01178v3:
Theorem 1.1, Corollary 1.2 and the remark after it, Propositions 2.2, 2.4 and 2.7, Eqs.
(2.11)–(2.12)) (not read; unverified). -/
def weight (s : ℝ) (A : Finset (Fin N)) (d : Draw N) : ℝ≥0∞ :=
  ENNReal.ofReal (if d.2.2 ∈ A then 1 else 1 + s)

/-- **Law of one step.** For the selection parameter $s > 0$ and the set $A$ of advantaged
individuals, the law of a draw $(m, f, i)$: the mother $m$ and the father $f$ are uniform with
replacement, and the replaced individual $i$ is chosen with probability proportional to its death
weight, $1$ in $A$ and $1 + s$ outside.

Source: as defined on the repository page
`genome-share-of-advantaged-ancestors-in-the-biparental-moran-model.md` in the folder
`genetic-contribution-of-advantaged-ancestors/` of
`graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/`, which credits
[C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the biparental Moran
model–finite selection*][coronLeJan2026] (numbering as in the preprint arXiv:2502.01178v3:
Theorem 1.1, Corollary 1.2 and the remark after it, Propositions 2.2, 2.4 and 2.7, Eqs.
(2.11)–(2.12)) (not read; unverified). -/
def drawLaw {s : ℝ} (hs : 0 < s) (A : Finset (Fin N)) : PMF (Draw N) :=
  PMF.normalize (weight s A) (by
    intro h
    have hp : 0 < weight s A default := by
      unfold weight
      rw [ENNReal.ofReal_pos]
      split <;> positivity
    exact hp.ne' (tsum_eq_zero_iff.mp h default)) (by
    rw [tsum_fintype, ENNReal.sum_ne_top]
    exact fun _ _ => ENNReal.ofReal_ne_top)

def law (N : ℕ+) {s : ℝ} (hs : 0 < s) : Measure (Tape N) :=
  Measure.infinitePi fun k : ℕ × Finset (Fin N) => (drawLaw hs k.2).toMeasure

/-- **State of the biparental Moran model.** The set of advantaged individuals and, for all
individuals $i$ and $j$, the probability that a gene of $i$ at an unlinked locus descends from the
ancestor $j$ at time $0$, given the pedigree, written $W(i, j)$.

Source: as defined on the repository page
`genome-share-of-advantaged-ancestors-in-the-biparental-moran-model.md` in the folder
`genetic-contribution-of-advantaged-ancestors/` of
`graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/`, which credits
[C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the biparental Moran
model–finite selection*][coronLeJan2026] (numbering as in the preprint arXiv:2502.01178v3:
Theorem 1.1, Corollary 1.2 and the remark after it, Propositions 2.2, 2.4 and 2.7, Eqs.
(2.11)–(2.12)) (not read; unverified). -/
structure Population (N : ℕ+) where
  /-- The set of advantaged individuals, those that carry the advantage, the mother's allele at
  the selected locus.

  Source: as defined on the repository page
  `genome-share-of-advantaged-ancestors-in-the-biparental-moran-model.md` in the folder
  `genetic-contribution-of-advantaged-ancestors/` of
  `graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/`, which
  credits [C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the
  biparental Moran model–finite selection*][coronLeJan2026] (numbering as in the preprint
  arXiv:2502.01178v3: Theorem 1.1, Corollary 1.2 and the remark after it, Propositions 2.2, 2.4
  and 2.7, Eqs. (2.11)–(2.12)) (not read; unverified). -/
  carriers : Finset (Fin N)
  /-- The descent probabilities: for individuals $i$ and $j$, the probability that a gene of $i$
  at an unlinked locus descends from the ancestor $j$ at time $0$, given the pedigree, written
  $W(i, j)$.

  Source: as defined on the repository page
  `genome-share-of-advantaged-ancestors-in-the-biparental-moran-model.md` in the folder
  `genetic-contribution-of-advantaged-ancestors/` of
  `graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/`, which
  credits [C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the
  biparental Moran model–finite selection*][coronLeJan2026] (numbering as in the preprint
  arXiv:2502.01178v3: Theorem 1.1, Corollary 1.2 and the remark after it, Propositions 2.2, 2.4
  and 2.7, Eqs. (2.11)–(2.12)) (not read; unverified). -/
  ancestry : Fin N → Fin N → ℝ

/-- **One step of the biparental Moran model.** The state after the draw $(m, f, i)$: the offspring
of the mother $m$ and the father $f$ replaces $i$. It is advantaged exactly when $m$ is, since the
advantage is the mother's allele at the selected locus. At an unlinked locus it inherits the allele
of a uniformly chosen parent, so its row of descent probabilities is
$(W(m, \cdot) + W(f, \cdot))/2$, both rows read before the replacement, where $W(k, j)$ is the
probability that a gene of $k$ at an unlinked locus descends from the ancestor $j$ at time $0$.

Source: as defined on the repository page
`genome-share-of-advantaged-ancestors-in-the-biparental-moran-model.md` in the folder
`genetic-contribution-of-advantaged-ancestors/` of
`graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/`, which credits
[C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the biparental Moran
model–finite selection*][coronLeJan2026] (numbering as in the preprint arXiv:2502.01178v3:
Theorem 1.1, Corollary 1.2 and the remark after it, Propositions 2.2, 2.4 and 2.7, Eqs.
(2.11)–(2.12)) (not read; unverified). -/
def replace (p : Population N) (d : Draw N) : Population N where
  carriers := if d.1 ∈ p.carriers then insert d.2.2 p.carriers else p.carriers.erase d.2.2
  ancestry := Function.update p.ancestry d.2.2 fun j =>
    (p.ancestry d.1 j + p.ancestry d.2.1 j) / 2

/-- **The biparental Moran model.** The state at step $n$. It starts from the set $A$ of advantaged
individuals and the descent probabilities $W_0(i, j)$, the probability that a gene of $i$ descends
from $j$ at time $0$, equal to $1$ if $i = j$ and $0$ otherwise. Here $\omega$ assigns a draw (a
mother, a father and a replaced individual) to every step and every set of individuals, and each
step applies to the current state the draw that $\omega$ gives for that step and the current set of
advantaged individuals.

Allowing any initial set $A$ is introduced here; the page's start, $\lfloor aN \rfloor$ advantaged
individuals among $N$ for the initial fraction $a$, is the intended one.

Source: as defined on the repository page
`genome-share-of-advantaged-ancestors-in-the-biparental-moran-model.md` in the folder
`genetic-contribution-of-advantaged-ancestors/` of
`graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/`, which credits
[C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the biparental Moran
model–finite selection*][coronLeJan2026] (numbering as in the preprint arXiv:2502.01178v3:
Theorem 1.1, Corollary 1.2 and the remark after it, Propositions 2.2, 2.4 and 2.7, Eqs.
(2.11)–(2.12)) (not read; unverified). -/
def population (A : Finset (Fin N)) (ω : Tape N) : ℕ → Population N
  | 0 => ⟨A, fun i j => if i = j then 1 else 0⟩
  | n + 1 =>
    let p := population A ω n
    replace p (ω (n, p.carriers))

/-- **Genome mass.** $\sum_{i \in B}\sum_{j \in A} W(i, j)$, where $W(i, j)$ is the state's
probability that a gene of $i$ at an unlinked locus descends from the ancestor $j$ at time $0$: the
genome mass that the individuals in $B$ carry from the ancestors in $A$.

Allowing any sets $A$ and $B$ is introduced here; the page's $A = \mathcal Y_0$, the individuals
advantaged at time $0$, with $B$ the set of advantaged individuals at step $n$ or its complement, is
the intended use.

Source: as defined on the repository page
`genome-share-of-advantaged-ancestors-in-the-biparental-moran-model.md` in the folder
`genetic-contribution-of-advantaged-ancestors/` of
`graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/`, which credits
[C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the biparental Moran
model–finite selection*][coronLeJan2026] (numbering as in the preprint arXiv:2502.01178v3:
Theorem 1.1, Corollary 1.2 and the remark after it, Propositions 2.2, 2.4 and 2.7, Eqs.
(2.11)–(2.12)) (not read; unverified). -/
def mass (p : Population N) (A B : Finset (Fin N)) : ℝ :=
  ∑ i ∈ B, ∑ j ∈ A, p.ancestry i j

abbrev Triple := ℝ × ℝ × ℝ

/-- **Scaled count and genome masses.** $(Y/N, U/N, V/N)$ for a state of a population of $N$
individuals: $Y$ is the number of advantaged individuals,
$U = \sum_{i \in \mathcal Y}\sum_{j \in A} W(i, j)$ and
$V = \sum_{i \notin \mathcal Y}\sum_{j \in A} W(i, j)$, where $\mathcal Y$ is the set of advantaged
individuals of the state, $A$ is a set of ancestors at time $0$ and $W(i, j)$ the probability that a
gene of $i$ at an unlinked locus descends from the ancestor $j$ at time $0$.

Allowing any set $A$ is introduced here; the page's $A = \mathcal Y_0$, the individuals advantaged
at time $0$, is the intended one.

Source: as defined on the repository page
`genome-share-of-advantaged-ancestors-in-the-biparental-moran-model.md` in the folder
`genetic-contribution-of-advantaged-ancestors/` of
`graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/`, which credits
[C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the biparental Moran
model–finite selection*][coronLeJan2026] (numbering as in the preprint arXiv:2502.01178v3:
Theorem 1.1, Corollary 1.2 and the remark after it, Propositions 2.2, 2.4 and 2.7, Eqs.
(2.11)–(2.12)) (not read; unverified). -/
def shares (A : Finset (Fin N)) (p : Population N) : Triple :=
  (p.carriers.card / (N : ℝ), mass p A p.carriers / (N : ℝ),
    mass p A p.carriersᶜ / (N : ℝ))

-- This event fails if the count never reaches k; in particular it never reads a mass
-- at infinite time. A hit at time zero is allowed.
def HitWithin (A : Finset (Fin N)) (ω : Tape N) (k : ℕ) (target ε : ℝ) : Prop :=
  ∃ n, IsLeast {m | (population A ω m).carriers.card = k} n ∧
    |(shares A (population A ω n)).2.1 - target| ≤ ε

/-- **Mean death weight.** $D(y) = y + (1 + s)(1 - y)$, for the fraction $y$ of advantaged
individuals and the selection parameter $s$.

Here $s$ and $y$ are any real numbers. Allowing this is introduced here; the page's $s > 0$ and
$0 \le y \le 1$ are the intended ones.

Source: as defined on the repository page
`genome-share-of-advantaged-ancestors-in-the-biparental-moran-model.md` in the folder
`genetic-contribution-of-advantaged-ancestors/` of
`graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/`, which credits
[C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the biparental Moran
model–finite selection*][coronLeJan2026] (numbering as in the preprint arXiv:2502.01178v3:
Theorem 1.1, Corollary 1.2 and the remark after it, Propositions 2.2, 2.4 and 2.7, Eqs.
(2.11)–(2.12)) (not read; unverified). -/
def death (s y : ℝ) : ℝ := y + (1 + s) * (1 - y)

/-- **Vector field of the limit dynamics.** At $z = (y, u, v)$, the vector with components
$s\,y(1-y)/D(y)$, $u/2 + (u+v)\,y/2 - u/D(y)$ and $v/2 + (u+v)(1-y)/2 - (1+s)\,v/D(y)$, where
$D(y) = y + (1+s)(1-y)$ and $s$ is the selection parameter: the right-hand side of the page's limit
system (the source's (2.11)).

Here $s$ is any real number, with division by $0$ read as $0$. Allowing this is introduced here; the
page's $s > 0$ is the intended one.

Source: as defined on the repository page
`genome-share-of-advantaged-ancestors-in-the-biparental-moran-model.md` in the folder
`genetic-contribution-of-advantaged-ancestors/` of
`graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/`, which credits
[C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the biparental Moran
model–finite selection*][coronLeJan2026] (numbering as in the preprint arXiv:2502.01178v3:
Theorem 1.1, Corollary 1.2 and the remark after it, Propositions 2.2, 2.4 and 2.7, Eqs.
(2.11)–(2.12)) (not read; unverified). -/
def drift (s : ℝ) (z : Triple) : Triple :=
  let (y, u, v) := z
  (s * y * (1 - y) / death s y,
    u / 2 + (u + v) / 2 * y - u / death s y,
    v / 2 + (u + v) / 2 * (1 - y) - (1 + s) * v / death s y)

/-- **Solution of the limit dynamics.** The statement that the curve
$t \mapsto z(t) = (y_t, u_t, v_t)$ starts at $z(0) = (a, a, 0)$ and, at every $t \ge 0$, has
derivative within $[0, \infty)$ given by $y' = s\,y(1-y)/D(y)$, $u' = u/2 + (u+v)\,y/2 - u/D(y)$ and
$v' = v/2 + (u+v)(1-y)/2 - (1+s)\,v/D(y)$, where $D(y) = y + (1+s)(1-y)$, $s$ is the selection
parameter and $a$ the initial fraction of advantaged individuals.

The condition $D(y_t) \ne 0$ at every $t \ge 0$, which keeps the curve where the system is defined,
and allowing any real $s$ and $a$ are introduced here; the page's $s > 0$ and $0 < a < 1$ are the
intended ones.

Source: as defined on the repository page
`genome-share-of-advantaged-ancestors-in-the-biparental-moran-model.md` in the folder
`genetic-contribution-of-advantaged-ancestors/` of
`graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/`, which credits
[C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the biparental Moran
model–finite selection*][coronLeJan2026] (numbering as in the preprint arXiv:2502.01178v3:
Theorem 1.1, Corollary 1.2 and the remark after it, Propositions 2.2, 2.4 and 2.7, Eqs.
(2.11)–(2.12)) (not read; unverified). -/
def Solves (s a : ℝ) (z : ℝ → Triple) : Prop :=
  z 0 = (a, a, 0) ∧ ∀ t ∈ Ici (0 : ℝ), death s (z t).1 ≠ 0 ∧
    HasDerivWithinAt z (drift s (z t)) (Ici 0) t

/-- **The map $F$.** $F(x) = x^{1+s}/(1-x)$ for the selection parameter $s$.

Here $s$ and $x$ are any real numbers, with division by $0$ read as $0$ and real powers defined for
all real bases ($0^0 = 1$, $0^r = 0$ for $r \ne 0$, and $x^r = |x|^r\cos(\pi r)$ for $x < 0$).
Allowing this is introduced here; the page's $s > 0$ and $0 \le x < 1$ are the intended ones.

Source: as defined on the repository page
`genome-share-of-advantaged-ancestors-in-the-biparental-moran-model.md` in the folder
`genetic-contribution-of-advantaged-ancestors/` of
`graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/`, which credits
[C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the biparental Moran
model–finite selection*][coronLeJan2026] (numbering as in the preprint arXiv:2502.01178v3:
Theorem 1.1, Corollary 1.2 and the remark after it, Propositions 2.2, 2.4 and 2.7, Eqs.
(2.11)–(2.12)) (not read; unverified). -/
def scale (s x : ℝ) : ℝ := x ^ (1 + s) / (1 - x)

/-- **Limiting frequency of advantaged individuals.** At time $t$,
$y_t = F^{-1}\bigl(\frac{a^{1+s}}{1-a}e^{st}\bigr)$, where $F(x) = x^{1+s}/(1-x)$, $F^{-1}$ is the
inverse of $F$ on $[0, 1)$, $s$ is the selection parameter and $a$ the initial fraction of
advantaged individuals.

Here $s$, $a$ and $t$ are any real numbers, with division by $0$ read as $0$ and real powers defined
for all real bases ($0^0 = 1$, $0^r = 0$ for $r \ne 0$, and $x^r = |x|^r\cos(\pi r)$ for $x < 0$);
when this value has no preimage under $F$ in $[0, 1)$, $y_t$ is an unspecified real number, and when
it has several, it is one of them. Allowing this is introduced here; the page's $s > 0$, $0 < a < 1$
and $t \ge 0$ are the intended ones.

Source: as defined on the repository page
`genome-share-of-advantaged-ancestors-in-the-biparental-moran-model.md` in the folder
`genetic-contribution-of-advantaged-ancestors/` of
`graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/`, which credits
[C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the biparental Moran
model–finite selection*][coronLeJan2026] (numbering as in the preprint arXiv:2502.01178v3:
Theorem 1.1, Corollary 1.2 and the remark after it, Propositions 2.2, 2.4 and 2.7, Eqs.
(2.11)–(2.12)) (not read; unverified). -/
def frequency (s a t : ℝ) : ℝ :=
  Function.invFunOn (scale s) (Ico 0 1) (scale s a * Real.exp (s * t))

-- The factor G(x) in the integral; the normalising constant Cₐ is 1/G(a).
def factor (s x : ℝ) : ℝ := (1 - x) ^ (1 / (2 * s)) / x ^ ((1 + s) / (2 * s))

def integrand (s x : ℝ) : ℝ := factor s x * (1 / 2 + 1 / (2 * s) / (1 - x))

/-- **The integral $I$.**
$I(y)=\int_a^y\frac{(1-x)^{1/(2s)}}{x^{(1+s)/(2s)}}(\frac12+\frac{1}{2s}\frac{1}{1-x})\,dx$, for the
selection parameter $s$ and the initial fraction $a$ of advantaged individuals: the page's $I_t$,
with its upper limit $y_t$ replaced by $y$.

Here $s$, $a$ and $y$ are any real numbers, with the integral oriented and $0$ where the integrand
is not integrable, division by $0$ read as $0$ and real powers defined for all real bases
($0^0 = 1$, $0^r = 0$ for $r \ne 0$, and $x^r = |x|^r\cos(\pi r)$ for $x < 0$). Allowing this is
introduced here; the page's $s > 0$, $0 < a < 1$ and $a \le y < 1$ are the intended ones.

Source: as defined on the repository page
`genome-share-of-advantaged-ancestors-in-the-biparental-moran-model.md` in the folder
`genetic-contribution-of-advantaged-ancestors/` of
`graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/`, which credits
[C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the biparental Moran
model–finite selection*][coronLeJan2026] (numbering as in the preprint arXiv:2502.01178v3:
Theorem 1.1, Corollary 1.2 and the remark after it, Propositions 2.2, 2.4 and 2.7, Eqs.
(2.11)–(2.12)) (not read; unverified). -/
def integral (s a y : ℝ) : ℝ := ∫ x in a..y, integrand s x

/-- **Limiting genome mass carried by advantaged individuals.**
$y\,C_a\bigl(\frac{(1-y)^{1/(2s)}}{y^{(1+s)/(2s)}} + I(y)\bigr)$, where
$C_a = a^{(1+s)/(2s)}/(1-a)^{1/(2s)}$ and
$I(y)=\int_a^y\frac{(1-x)^{1/(2s)}}{x^{(1+s)/(2s)}}(\frac12+\frac{1}{2s}\frac{1}{1-x})\,dx$, for the
selection parameter $s$ and the initial fraction $a$ of advantaged individuals: the page's formula
for $u_t$, with $y_t$ replaced by $y$.

Here $s$, $a$ and $y$ are any real numbers, with division by $0$ read as $0$, real powers defined
for all real bases ($0^0 = 1$, $0^r = 0$ for $r \ne 0$, and $x^r = |x|^r\cos(\pi r)$ for $x < 0$),
and the integral oriented and $0$ where the integrand is not integrable. Allowing this is introduced
here; the page's $s > 0$, $0 < a < 1$ and $a \le y < 1$ are the intended ones.

Source: as defined on the repository page
`genome-share-of-advantaged-ancestors-in-the-biparental-moran-model.md` in the folder
`genetic-contribution-of-advantaged-ancestors/` of
`graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/`, which credits
[C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the biparental Moran
model–finite selection*][coronLeJan2026] (numbering as in the preprint arXiv:2502.01178v3:
Theorem 1.1, Corollary 1.2 and the remark after it, Propositions 2.2, 2.4 and 2.7, Eqs.
(2.11)–(2.12)) (not read; unverified). -/
def carrierShare (s a y : ℝ) : ℝ := y / factor s a * (factor s y + integral s a y)

/-- **Explicit limit trajectory.** At time $t$, the point $(y_t, u_t, v_t)$ given by the page's
explicit formulas (the source's (2.12)): $y_t = F^{-1}\bigl(\frac{a^{1+s}}{1-a}e^{st}\bigr)$, where
$F(x) = x^{1+s}/(1-x)$ and $F^{-1}$ is its inverse on $[0, 1)$;
$u_t = y_t\,C_a\bigl(\frac{(1-y_t)^{1/(2s)}}{y_t^{(1+s)/(2s)}} + I_t\bigr)$ and
$v_t = (1-y_t)\,C_a\,I_t$, where $C_a = a^{(1+s)/(2s)}/(1-a)^{1/(2s)}$ and
$I_t=\int_a^{y_t}\frac{(1-x)^{1/(2s)}}{x^{(1+s)/(2s)}}(\frac12+\frac{1}{2s}\frac{1}{1-x})\,dx$; $s$
is the selection parameter and $a$ the initial fraction of advantaged individuals.

Here $s$, $a$ and $t$ are any real numbers, with division by $0$ read as $0$, real powers defined
for all real bases ($0^0 = 1$, $0^r = 0$ for $r \ne 0$, and $x^r = |x|^r\cos(\pi r)$ for $x < 0$),
an unspecified value of $F^{-1}$ where its argument has no preimage in $[0, 1)$ (one of them where
it has several), and the integral oriented and $0$ where the integrand is not integrable. Allowing
this is introduced here; the page's $s > 0$, $0 < a < 1$ and $t \ge 0$ are the intended ones.

Source: as defined on the repository page
`genome-share-of-advantaged-ancestors-in-the-biparental-moran-model.md` in the folder
`genetic-contribution-of-advantaged-ancestors/` of
`graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/`, which credits
[C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the biparental Moran
model–finite selection*][coronLeJan2026] (numbering as in the preprint arXiv:2502.01178v3:
Theorem 1.1, Corollary 1.2 and the remark after it, Propositions 2.2, 2.4 and 2.7, Eqs.
(2.11)–(2.12)) (not read; unverified). -/
def trajectory (s a t : ℝ) : Triple :=
  let y := frequency s a t
  (y, carrierShare s a y, (1 - y) / factor s a * integral s a y)

variable {s a x : ℝ}

private theorem scale_strictMono (hs : 0 < s) : StrictMonoOn (scale s) (Ico 0 1) := by
  intro x hx y hy hxy
  exact div_lt_div₀ (Real.rpow_lt_rpow hx.1 hxy (by positivity : 0 < 1 + s))
    (sub_le_sub_left hxy.le 1) (Real.rpow_nonneg hy.1 _) (sub_pos.mpr hy.2)

theorem scale_bijOn (hs : 0 < s) : BijOn (scale s) (Ico 0 1) (Ici 0) := by
  refine ⟨fun x hx => div_nonneg (Real.rpow_nonneg hx.1 _) (sub_pos.mpr hx.2).le,
    (scale_strictMono hs).injOn, ?_⟩
  intro r hr
  have hp : 0 < 1 + s := by positivity
  have hc : ContinuousOn (fun x : ℝ => x ^ (1 + s) - r * (1 - x)) (Icc 0 1) := by
    fun_prop (disch := exact hp.le)
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc zero_le_one hc (show (0 : ℝ) ∈ _ from by
    simp [Real.zero_rpow hp.ne', show 0 ≤ r from hr])
  have h1 : x < 1 := hx.2.lt_of_ne (by rintro rfl; simp at he)
  exact ⟨x, ⟨hx.1, h1⟩, (div_eq_iff (sub_pos.mpr h1).ne').mpr (sub_eq_zero.mp he)⟩

private theorem frequency_spec (hs : 0 < s) (ha : a ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    frequency s a t ∈ Ioo (0 : ℝ) 1 ∧
      scale s (frequency s a t) = scale s a * Real.exp (s * t) := by
  have hp := mul_pos (div_pos (Real.rpow_pos_of_pos ha.1 (1 + s)) (sub_pos.mpr ha.2))
    (Real.exp_pos (s * t))
  obtain ⟨hx, he⟩ := Function.invFunOn_pos ((scale_bijOn hs).surjOn hp.le)
  refine ⟨⟨hx.1.lt_of_ne ?_, hx.2⟩, he⟩
  intro h
  rw [← h] at he
  exact hp.ne' (he.symm.trans (by simp [scale, Real.zero_rpow (by positivity : 1 + s ≠ 0)]))

private theorem death_pos (hs : 0 < s) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < death s x :=
  add_pos hx.1 (mul_pos (by positivity) (sub_pos.mpr hx.2))

private theorem frequency_deriv (hs : 0 < s) (ha : a ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (frequency s a) (s * frequency s a t * (1 - frequency s a t) /
      death s (frequency s a t)) t := by
  let y := frequency s a t
  obtain ⟨hy, he⟩ := frequency_spec hs ha t
  have hy0 : 0 < y := hy.1
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  have hd := death_pos hs hy
  have hb := scale_bijOn hs
  have hi : StrictMonoOn (Function.invFunOn (scale s) (Ico 0 1)) (Ici 0) := by
    intro u hu v hv huv
    rw [← (scale_strictMono hs).lt_iff_lt (hb.surjOn.mapsTo_invFunOn hu)
      (hb.surjOn.mapsTo_invFunOn hv), hb.invOn_invFunOn.2 hu, hb.invOn_invFunOn.2 hv]
    exact huv
  have hcont : ContinuousAt (frequency s a) t := by
    have hp : 0 < scale s a * Real.exp (s * t) := by
      rw [← he]
      exact div_pos (Real.rpow_pos_of_pos hy0 _) hy1
    apply ContinuousAt.comp (f := fun t => scale s a * Real.exp (s * t)) _ (by fun_prop)
    apply hi.continuousAt_of_image_mem_nhds (Ici_mem_nhds hp)
    rw [(hb.symm hb.invOn_invFunOn.symm).image_eq]
    exact Ico_mem_nhds hy.1 hy.2
  have hp := Real.rpow_pos_of_pos hy0 (1 + s)
  have hscale : HasDerivAt (scale s) (scale s y * death s y / (y * (1 - y))) y := by
    convert! (Real.hasDerivAt_rpow_const (p := 1 + s) (Or.inl hy0.ne')).div
      ((hasDerivAt_id' y).const_sub 1) hy1.ne' using 1
    rw [Real.rpow_sub_one hy0.ne']
    unfold scale death
    field_simp
    ring
  have hcomp : scale s ∘ frequency s a =ᶠ[𝓝 t] fun u => scale s a * Real.exp (s * u) :=
    Eventually.of_forall fun u => (frequency_spec hs ha u).2
  have hne : scale s y * death s y / (y * (1 - y)) ≠ 0 := by
    exact (div_pos (mul_pos (div_pos hp hy1) hd) (mul_pos hy0 hy1)).ne'
  convert HasDerivAt.of_comp_left hcont hscale
    (((hasDerivAt_id' t).const_mul s).exp.const_mul (scale s a)) hne hcomp using 1
  change s * y * (1 - y) / death s y = _
  have hf : 0 < scale s y := div_pos hp hy1
  change scale s y = _ at he
  change 0 < death s y at hd
  rw [← mul_assoc (scale s a), ← he]
  field_simp

private theorem factor_pos (s : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < factor s x :=
  div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _) (Real.rpow_pos_of_pos hx.1 _)

private theorem factor_deriv (hs : 0 < s) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (factor s) (-factor s x * death s x / (2 * s * x * (1 - x))) x := by
  have h0 := hx.1.ne'
  have h1 := (sub_pos.mpr hx.2).ne'
  have hp := Real.rpow_pos_of_pos hx.1 ((1 + s) / (2 * s))
  convert! (((hasDerivAt_id' x).const_sub 1).rpow_const (p := 1 / (2 * s)) (Or.inl h1)).div
    (Real.hasDerivAt_rpow_const (p := (1 + s) / (2 * s)) (Or.inl h0)) hp.ne' using 1
  rw [Real.rpow_sub_one h0, Real.rpow_sub_one h1]
  unfold factor death
  field_simp
  ring

private theorem integral_deriv (hs : 0 < s) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt (integral s a) (integrand s x) x := by
  have hc : ∀ u ∈ Ioo (0 : ℝ) 1, ContinuousAt (integrand s) u := by
    intro u hu
    exact (factor_deriv hs hu).continuousAt.mul (continuousAt_const.add
      (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hu.2).ne'))
  have hi : ContinuousOn (integrand s) (uIcc a x) := by
    intro u hu
    exact (hc u ⟨lt_of_lt_of_le (lt_min ha.1 hx.1) hu.1,
      lt_of_le_of_lt hu.2 (max_lt ha.2 hx.2)⟩).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hc x hx) (hc x hx)

private theorem trajectory_deriv (hs : 0 < s) (ha : a ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (trajectory s a) (drift s (trajectory s a t)) t := by
  let y := frequency s a t
  have hy : y ∈ Ioo (0 : ℝ) 1 := (frequency_spec hs ha t).1
  have hd := death_pos hs hy
  have h0 := hy.1.ne'
  have h1 := (sub_pos.mpr hy.2).ne'
  have hC := factor_pos s ha
  have dy := frequency_deriv hs ha t
  change HasDerivAt _ (s * y * (1 - y) / death s y) t at dy
  have df : HasDerivAt (factor s ∘ frequency s a) (-factor s y / 2) t := by
    convert! (factor_deriv hs hy).comp t dy using 1
    field_simp
  have di : HasDerivAt (integral s a ∘ frequency s a) (factor s y * y / 2) t := by
    convert! (integral_deriv hs ha hy).comp t dy using 1
    unfold integrand
    field_simp
    unfold death
    ring
  have du := (dy.div_const (factor s a)).mul (df.add di)
  have dv := ((dy.const_sub 1).div_const (factor s a)).mul di
  convert! dy.prodMk (du.prodMk dv) using 1
  simp only [trajectory, drift, carrierShare, Function.comp_apply, Pi.add_apply,
    Prod.mk.injEq, ← show y = frequency s a t from rfl, true_and]
  constructor <;> field_simp <;> unfold death <;> ring

private theorem solves_unique {f g : ℝ → Triple} (hf : Solves s a f) (hg : Solves s a g) :
    EqOn f g (Ici 0) := by
  intro t ht
  have cf : ContinuousOn f (Icc 0 t) := fun u hu =>
    (hf.2 u hu.1).2.continuousWithinAt.mono Icc_subset_Ici_self
  have cg : ContinuousOn g (Icc 0 t) := fun u hu =>
    (hg.2 u hu.1).2.continuousWithinAt.mono Icc_subset_Ici_self
  let S := f '' Icc 0 t ∪ g '' Icc 0 t
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn cf).union
    (isCompact_Icc.image_of_continuousOn cg)
  have hl : LocallyLipschitzOn S (drift s) := by
    intro z hz
    have hd : death s z.1 ≠ 0 := by
      rcases hz with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact (hf.2 u hu.1).1
      · exact (hg.2 u hu.1).1
    have hc : ContDiffAt ℝ 1 (drift s) z := by
      unfold death at hd
      unfold drift death
      fun_prop (disch := exact hd)
    obtain ⟨K, U, hu, hU⟩ := hc.exists_lipschitzOnWith
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hu, hU⟩
  obtain ⟨K, hK⟩ := hl.exists_lipschitzOnWith_of_compact hS
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => drift s) (s := fun _ => S)
    (fun _ _ => hK) cf (fun u hu => (hf.2 u hu.1).2.mono (Ici_subset_Ici.mpr hu.1))
    (fun u hu => Or.inl ⟨u, Ico_subset_Icc_self hu, rfl⟩) cg
    (fun u hu => (hg.2 u hu.1).2.mono (Ici_subset_Ici.mpr hu.1))
    (fun u hu => Or.inr ⟨u, Ico_subset_Icc_self hu, rfl⟩) (hf.1.trans hg.1.symm) ⟨ht, le_rfl⟩

-- The deterministic clause of the genome-share theorem.
def LimitDynamics (s a : ℝ) : Prop :=
  BijOn (scale s) (Ico 0 1) (Ici 0) ∧ Solves s a (trajectory s a) ∧
    ∀ z, Solves s a z → EqOn z (trajectory s a) (Ici 0)

theorem explicitSolution (hs : 0 < s) (ha : a ∈ Ioo (0 : ℝ) 1) : LimitDynamics s a := by
  have h0 : frequency s a 0 = a := by
    simp only [frequency, mul_zero, Real.exp_zero, mul_one]
    exact (scale_bijOn hs).invOn_invFunOn.1 ⟨ha.1.le, ha.2⟩
  have h : Solves s a (trajectory s a) := by
    refine ⟨?_, fun t _ => ⟨(death_pos hs (frequency_spec hs ha t).1).ne',
      (trajectory_deriv hs ha t).hasDerivWithinAt⟩⟩
    simp [trajectory, h0, carrierShare, integral, div_mul_cancel₀ _ (factor_pos s ha).ne']
  exact ⟨scale_bijOn hs, h, fun _ hz => solves_unique hz h⟩

end Domains.Biology.PopulationGenetics.BiparentalMoran
