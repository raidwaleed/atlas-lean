# Inner risks, calibration functions and calibrated losses

The calibration function of a surrogate loss says how small an excess of its conditional risk forces the excess conditional risk of a target loss below a given level.

Let $\mathcal Y$ be a measurable space. A *loss* on $\mathcal Y\times\mathbb R$ is a measurable function $L\colon\mathcal Y\times\mathbb R\to[0,\infty)$, where $L(y,t)$ is the cost of the prediction $t$ for the label $y$. For a probability measure $Q$ on $\mathcal Y$ the *inner risk* of $t\in\mathbb R$ and the *minimal inner risk* are

$$
\mathcal C_{L,Q}(t)=\int_{\mathcal Y}L(y,t)\,Q(dy)\in[0,\infty],\qquad \mathcal C^*_{L,Q}=\inf_{t\in\mathbb R}\mathcal C_{L,Q}(t).
$$

Let $L$ (the surrogate loss) and $L_{\mathrm{tar}}$ (the target loss) be losses on $\mathcal Y\times\mathbb R$, and let $Q$ be such that $\mathcal C^*_{L,Q}$ and $\mathcal C^*_{L_{\mathrm{tar}},Q}$ are finite. The *calibration function* of $L$ and $L_{\mathrm{tar}}$ at $Q$ is, for $\varepsilon\in[0,\infty]$,

$$
\delta_{\max}(\varepsilon,Q)=\inf\big\{\mathcal C_{L,Q}(t)-\mathcal C^*_{L,Q}:\ t\in\mathbb R,\ \mathcal C_{L_{\mathrm{tar}},Q}(t)-\mathcal C^*_{L_{\mathrm{tar}},Q}\ge\varepsilon\big\}\in[0,\infty],
$$

with $\inf\emptyset=\infty$.

The loss $L$ is *$L_{\mathrm{tar}}$-calibrated for $Q$* if for every $\varepsilon>0$ there is $\eta>0$ such that for all $t\in\mathbb R$

$$
\mathcal C_{L,Q}(t)<\mathcal C^*_{L,Q}+\eta\quad\text{implies}\quad \mathcal C_{L_{\mathrm{tar}},Q}(t)<\mathcal C^*_{L_{\mathrm{tar}},Q}+\varepsilon.
$$

Let $\mathcal Q$ be a nonempty set of probability measures $Q$ on $\mathcal Y$ for which both minimal inner risks are finite. The loss $L$ is *uniformly $L_{\mathrm{tar}}$-calibrated over $\mathcal Q$* if for every $\varepsilon>0$ one $\eta>0$ has this property for all $Q\in\mathcal Q$. The *uniform calibration function* over $\mathcal Q$ is $\delta_{\mathcal Q}(\varepsilon)=\inf_{Q\in\mathcal Q}\delta_{\max}(\varepsilon,Q)$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

This page gives definitions; there is no proof.

## Expansion

First compare the definitions with the cited sections: which losses the source allows, whether they may also depend on the input, and whether calibration is defined there with the same strict inequalities. A good expansion gives the inner risks, the calibration function and the two notions of calibration as separate definitions.

## Related topics

- [Conditional surrogate risk](../../supervised-learning/classification-calibrated-losses/cond-risk.md), the inner risk of a margin loss
- [Classification-calibrated loss](../../supervised-learning/classification-calibrated-losses/is-classification-calibrated.md)

## Sources

- I. Steinwart, *How to compare different loss functions and their risks*, Constructive Approximation 26(2) (2007), Sections 2–3. <https://doi.org/10.1007/s00365-006-0662-3>
