# Localization at inverse levels of a continuous compensator

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},P)$ be a filtered probability space with a right-continuous filtration containing all null sets at time zero. Let $N$ be an adapted, right-continuous counting process starting at zero with unit jumps and finite counts on bounded intervals. Let $A$ be continuous, adapted and nondecreasing, with $A_0=0$ and $A_t\to\infty$ almost surely. Assume only that $N-A$ is a local martingale. For $u\ge0$ define the inverse level

$$
\tau_u=\inf\{t\ge0:A_t>u\},\qquad \inf\varnothing=\infty.
$$

Write $Y_u=N_{\tau_u}$ on paths where the clock diverges, with $Y_u=0$ on the exceptional null set.

The one-clock problem is to establish the counting-process properties of $Y$ (adapted to $(\mathcal F_{\tau_u})_{u\ge0}$, starting at zero, right-continuous with unit jumps) and the **true** martingale property of $(Y_u-u)_{u\ge0}$ for that filtration. No integrability of the unstopped counts is assumed.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Stopped values at stopping times with countably many values](../../martingales/stopping-times-and-martingale-problems/stopped-values-at-countably-valued-stopping-times.md): item 1 for the definition of $\mathcal F_R$ and the σ-algebra assertion only.
- [Local martingales and localization](../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Intensity in a finite system of counting processes](intensity-in-a-finite-system-of-counting-processes.md): only the counting-path convention in the first paragraph, not the intensity assumption.
- [Greatest lower bound of a subset](../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md)

## Proof depends on

- [Hitting times of open sets by right-continuous adapted processes](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/open-set-hitting-times-of-right-continuous-proc.md): the clock hits the open ray $(u,\infty)$ at the inverse time in the infimum convention.
- [Greatest lower bounds under inclusion](../../../Analysis/sequences-and-series/limits-of-real-sequences/greatest-lower-bounds-under-inclusion.md): $\tau_u\le\tau_v$ for $u\le v$, with the empty-set convention.
- [Sampling an increasing process on the stopping-time σ-algebra](sampling-an-increasing-process-on-the-stopping-time-sigma-field.md): sample $N$ at $\tau_u$; the exceptional set belongs to $\mathcal F_0$.
- [Pasting two measurable maps on a measurable set](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/measurable-piecewise-function.md): set the count to zero on the null event of a nondiverging clock.
- [A count is constant on each flat of its compensator](a-count-is-constant-on-each-flat-of-its-compensator.md): use a single event of probability one for all the clock levels.
- [Jump levels of a count under a continuous clock](jump-levels-of-a-count-under-a-continuous-clock.md): apply pathwise on that event, including at level zero.
- [Sampling a local martingale under a compensator cap](sampling-a-local-martingale-under-a-compensator-cap.md): use $S=\tau_u$, $T=\tau_v$ and $H=v$; neither stopping time needs to be bounded in physical time.

## Expansion

The stopped σ-algebras form a filtration: if $B\in\mathcal F_{\tau_u}$ and $u\le v$, intersect $B\cap\{\tau_u\le t\}$ with $\{\tau_v\le t\}$ to obtain $B\cap\{\tau_v\le t\}\in\mathcal F_t$. The divergence event is measurable by testing the nondecreasing clock at integer times against all integer levels. Its null complement is known at time zero.

On diverging paths $A_{\tau_v}=v$ and $\tau_v<\infty$. The count has the asserted path properties almost surely by the flat-interval and jump-level results. On every bounded clock interval $[0,v]$ the sampled differences are dominated almost surely by the integrable variable $N_{\tau_v}+v$, using zero for the count at infinity. The sampling identity therefore gives

$$\mathbb E[Y_v-v\mid\mathcal F_{\tau_u}]=Y_u-u\qquad(0\le u\le v)$$

almost surely, without assuming integrable counts at fixed physical times.

Source check: identify a reference treating the one-clock statement under just the local martingale hypothesis.

## Background

- [Meyer's inverse-bracket time change](meyer-inverse-bracket-time-change.md) concerns true martingales, not the local martingale hypothesis here.

## Sources

- G. Pang, R. Talreja and W. Whitt, *Martingale proofs of many-server heavy-traffic limits for Markovian queues*, Probability Surveys 4 (2007), 193–267, [§§3.1–3.3, pp. 206–211](https://www.columbia.edu/~ww2040/PangTalrejaWhitt2007pub.pdf#page=14), for counting processes and localization.
- P.-A. Meyer, *Démonstration simplifiée d’un théorème de Knight*, Séminaire de probabilités (Strasbourg) 5 (1971), 191–195, [p. 191, footnote, and Theorem 2′, p. 195](https://www.numdam.org/item/SPS_1971__5__191_0.pdf#page=2), for the inverse convention and the true-martingale comparison.
