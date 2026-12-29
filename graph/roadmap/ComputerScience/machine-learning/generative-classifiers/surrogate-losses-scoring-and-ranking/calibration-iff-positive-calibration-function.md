# A loss is calibrated exactly when its calibration function is positive

Let $L$ and $L_{\mathrm{tar}}$ be losses on $\mathcal Y\times\mathbb R$ and let $Q$ be a probability measure on $\mathcal Y$ for which the minimal [inner risks](inner-risks-and-calibration-functions.md) $\mathcal C^*_{L,Q}$ and $\mathcal C^*_{L_{\mathrm{tar}},Q}$ are finite. For $t\in\mathbb R$ write

$$
e(t)=\mathcal C_{L,Q}(t)-\mathcal C^*_{L,Q},\qquad e_{\mathrm{tar}}(t)=\mathcal C_{L_{\mathrm{tar}},Q}(t)-\mathcal C^*_{L_{\mathrm{tar}},Q},
$$

both in $[0,\infty]$. Then:

1. $\delta_{\max}(e_{\mathrm{tar}}(t),Q)\le e(t)$ for every $t\in\mathbb R$, $\delta_{\max}(0,Q)=0$, and $\delta_{\max}(\cdot,Q)$ is the largest nondecreasing function $g\colon[0,\infty]\to[0,\infty]$ with $g(e_{\mathrm{tar}}(t))\le e(t)$ for every $t\in\mathbb R$;
2. $L$ is $L_{\mathrm{tar}}$-calibrated for $Q$ if and only if $\delta_{\max}(\varepsilon,Q)>0$ for every $\varepsilon>0$;
3. for a nonempty set $\mathcal Q$ of such probability measures, $L$ is uniformly $L_{\mathrm{tar}}$-calibrated over $\mathcal Q$ if and only if $\delta_{\mathcal Q}(\varepsilon)>0$ for every $\varepsilon>0$.

## Depends on

- [Inner risks, calibration functions and calibrated losses](inner-risks-and-calibration-functions.md)

## Proof depends on

- [Inner risks, calibration functions and calibrated losses](inner-risks-and-calibration-functions.md)

## Expansion

A good expansion states the comparison of item 1 as a lemma of its own and gets items 2 and 3 from it.

## Sources

- I. Steinwart, *How to compare different loss functions and their risks*, Constructive Approximation 26(2) (2007), Sections 2–3, <https://doi.org/10.1007/s00365-006-0662-3>, for the calibration function and the notion of calibration.
- The statement in this form and its proof are derived here.
