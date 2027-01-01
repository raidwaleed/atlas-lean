# Linearly separable dichotomies of a modular grid code

Let $M$ grid modules have periods $\lambda_1,\dots,\lambda_M$, where $M$ and the periods are natural numbers, zero allowed. Let $C_\lambda$ be the set of [grid-like patterns](grid-like-patterns-of-a-modular-grid-code.md): the vectors $c\in\mathbb R^{\lambda_1}\times\dots\times\mathbb R^{\lambda_M}$ whose entries $c_{m,i}$ lie in $\{0,1\}$ and satisfy $\sum_{i=1}^{\lambda_m}c_{m,i}=1$ for each module $m$.

A perceptron $(w,\theta)$ consists of weights $w\in\mathbb R^{\lambda_1}\times\dots\times\mathbb R^{\lambda_M}$ and a threshold $\theta\in\mathbb R$. It is active on a pattern $c$ when $w^{\mathsf T}c>\theta$, where

$$w^{\mathsf T}c=\sum_{m=1}^{M}\sum_{i=1}^{\lambda_m}w_{m,i}\,c_{m,i}.$$

A set $A\subseteq C_\lambda$ is called a **realizable**, or linearly separable, dichotomy of $C_\lambda$ when

$$A=\{c\in C_\lambda:\ w^{\mathsf T}c>\theta\}$$

for some perceptron $(w,\theta)$. The empty set and the whole of $C_\lambda$ are not excluded.

See [Number of linearly separable dichotomies of a two-module grid code](number-of-linearly-separable-dichotomies-of-a-two-module-grid-code.md) for their count when $M=2$, and [Growth of the number of linearly separable dichotomies for two equal periods](growth-of-the-number-of-dichotomies-for-two-equal-periods.md) for two equal periods. See [Linearly separable dichotomies of a grid code with two active patterns](realizable-dichotomies-of-a-grid-code-with-two-active-patterns.md) for the dichotomies that contain exactly two patterns. See [Nonnegative weights for linearly separable dichotomies of a grid code](nonnegative-weights-for-dichotomies-of-a-grid-code.md) and, for $M\ge1$, [Zero threshold for linearly separable dichotomies of a grid code with at least one module](zero-threshold-for-dichotomies-of-a-grid-code.md) for other perceptrons with the same active patterns. If every period is at least $1$ and at least two modules have at least two cells each, see [General position of grid-like patterns and Cover's count](general-position-of-grid-like-patterns-and-covers-count.md) on Cover's count of dichotomies.

## Remarks

The source's claims beyond the statement above. A place cell is modelled as a perceptron whose inputs are grid cells, and the set of patterns on which it is active is a place-field arrangement.

Let a perceptron have nonnegative weights, and order the cells of each module by increasing weight. A pattern is given by the numbers $(i_1,\dots,i_M)$ of its active cells. The set of patterns on which the perceptron is not active is then an $M$-dimensional Young diagram in $\{1,\dots,\lambda_1\}\times\dots\times\{1,\dots,\lambda_M\}$: with a tuple it contains every tuple with smaller or equal entries. The number of dichotomies that arise from one diagram of this kind by permutations of the cells within the modules is a product of multinomial coefficients, one for each module. For every $M\ge3$ there are periods for which some $M$-dimensional Young diagram does not arise from a perceptron.

## Sources

- M. Y. Yim, L. A. Sadun, I. R. Fiete, T. Taillefumier, "Place-cell capacity and volatility with grid-like inputs", eLife 10 (2021) e62702, Appendix 1, the paragraphs before and after Proposition 2, and Appendix, Propositions 4 and 6, <https://doi.org/10.7554/eLife.62702>, PMCID PMC8294848.
