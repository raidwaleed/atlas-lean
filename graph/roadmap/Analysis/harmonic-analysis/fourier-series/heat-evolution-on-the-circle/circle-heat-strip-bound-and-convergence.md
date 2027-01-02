# Strip decay bound and uniform convergence of circle heat series

Let $\mathbb T=\mathbb R/2\pi\mathbb Z$ with probability measure
$d\mu=dx/(2\pi)$, let $\kappa>0$, and for $f\in L^2(\mu;\mathbb C)$
let $a_n=\int_{\mathbb T}f(x)e^{-inx}\,d\mu(x)$ for $n\in\mathbb Z$.
Fix $t>0$ and $R\ge 0$.

1. For every $n\in\mathbb Z$, completing the square yields

$$
e^{-\kappa n^2 t+|n|R}
\le \exp\!\left(\frac{R^2}{2\kappa t}\right) e^{-\kappa n^2 t/2}.
$$

2. For every $z\in\mathbb C$ with $|\operatorname{Im}z|\le R$ and every
   $n\in\mathbb Z$, one has $|a_n e^{-\kappa n^2 t} e^{inz}|\le
   \|f\|_2 \exp\bigl(R^2/(2\kappa t)\bigr) e^{-\kappa n^2 t/2}$.
3. Consequently, the series

$$
U_t(z)=\sum_{n\in\mathbb Z}a_ne^{-\kappa n^2t}e^{inz}
$$

converges absolutely and uniformly on every horizontal strip
$|\operatorname{Im}z|\le R$, and the same holds for the reflected
conjugate series $\sum_{n\in\mathbb Z}\overline{a_n}e^{-\kappa n^2 t}e^{-inz}$.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md):
  the complex exponential.

## Proof depends on

- [Parseval's identity on the circle](../convergence-of-fourier-series/parseval-identity-on-the-circle.md):
  $|a_n|\le\|f\|_2$.
- [Modulus of the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md):
  $|e^{inz}|=e^{-n\operatorname{Im}z}\le e^{|n|R}$ on the strip.
- [Summable exp neg mul sq](../../../../NumberTheory/modular-forms-q-series/modular-forms/epstein-zeta-kronecker-limit-formulas-eta-function/epstein-zeta-function-of-a-binary-form/summable-exp-neg-mul-sq.md):
  $\sum_n e^{-\kappa n^2 t/2}<\infty$.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md)

## Sources

- The result is derived here.
