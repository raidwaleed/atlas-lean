# Inverting the Bernstein tail bound

Let $v, b \ge 0$ be real numbers, not both zero, and let $\delta \in (0, 1)$. With the natural logarithm, put

$$
\varepsilon = \sqrt{2 v \ln(1/\delta)} + \frac{2}{3}\, b \ln(1/\delta).
$$

Then

$$
\exp\Big(-\frac{\varepsilon^2}{2(v + b\varepsilon/3)}\Big) \le \delta.
$$

The left side is the second bound in [Bennett's inequality and its Bernstein relaxation](bennett-inequality.md).

## Proof sketch

Put $\ell = \ln(1/\delta) > 0$. By the quadratic formula, the Bernstein exponent $\varepsilon^2/(2(v + b\varepsilon/3))$ equals $\ell$ at $\varepsilon_0 = \frac{b\ell}{3} + \sqrt{\frac{b^2\ell^2}{9} + 2v\ell}$. This exponent is nondecreasing in $\varepsilon > 0$, and the $\varepsilon$ above is at least $\varepsilon_0$, since $\sqrt{x + y} \le \sqrt{x} + \sqrt{y}$ for $x, y \ge 0$. This proof is derived here.

## Sources

- D. A. Freedman, "On Tail Probabilities for Martingales", The Annals of Probability 3(1), 1975.
