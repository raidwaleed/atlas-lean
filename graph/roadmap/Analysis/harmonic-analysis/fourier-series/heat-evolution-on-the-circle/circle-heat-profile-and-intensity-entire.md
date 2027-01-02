# Circle heat profiles and their intensities extend to entire functions

Let $\mathbb T=\mathbb R/2\pi\mathbb Z$ with probability measure
$d\mu=dx/(2\pi)$, let $\kappa>0$, and for $f\in L^2(\mu;\mathbb C)$
let $a_n=\int_{\mathbb T}f(x)e^{-inx}\,d\mu(x)$, $n\in\mathbb Z$.
For every $t>0$, define

$$
U_t(z)=\sum_{n\in\mathbb Z}a_ne^{-\kappa n^2t}e^{inz},\qquad z\in\mathbb C.
$$

Then $U_t$ is an entire function, and its restriction to real $z=x$ is the
$2\pi$-periodic continuous function
$u_f(t,x)=\sum_n a_n e^{-\kappa n^2 t}e^{inx}$. Moreover, the function

$$
z\longmapsto U_t(z)\,\overline{U_t(\bar z)}
=\left(\sum_{n\in\mathbb Z}a_ne^{-\kappa n^2t}e^{inz}\right)
\left(\sum_{n\in\mathbb Z}\overline{a_n}e^{-\kappa n^2t}e^{-inz}\right)
$$

is entire, and at real $x$ it equals the intensity $|u_f(t,x)|^2$.

## Depends on

- [Strip decay bound and uniform convergence of circle heat series](circle-heat-strip-bound-and-convergence.md)
- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Strip decay bound and uniform convergence of circle heat series](circle-heat-strip-bound-and-convergence.md):
  uniform convergence of both series on every horizontal strip.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
  and
  [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md):
  each term $z\mapsto e^{\pm inz}$ is entire.
- [Locally uniform limits of holomorphic functions are holomorphic](../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md)
- [Product rule for holomorphic functions](../../../calculus-in-normed-spaces/frechet-derivatives/product-rule-holomorphic.md):
  the product $U_t(z)\overline{U_t(\bar z)}$ is entire.

## Sources

- The result is derived here.
