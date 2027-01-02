# Asymptotes, monotonicity and shape parameters of the Gompertz growth curve

Let $y_i < y_f$ be real numbers, and for $\beta > 0$ and $\gamma > 0$ let

$$y_{\beta,\gamma}(x) = y_i + (y_f - y_i)\exp\!\left(-\beta\,e^{-\gamma x}\right) \qquad (x \in \mathbb{R})$$

be the [Gompertz growth curve](gompertz-growth-curve.md) with lower asymptote $y_i$, upper asymptote $y_f$ and shape
parameters $\beta$ and $\gamma$. Let $b > 0$ and $c > 0$. Then:

1. $y_{b,c}(x) \to y_i$ as $x \to -\infty$.
2. $y_{b,c}(x) \to y_f$ as $x \to \infty$.
3. $y_{b,c}$ is strictly increasing on $\mathbb{R}$.
4. $y_{b,c}(x) = y_{1,c}\big(x - (\ln b)/c\big)$ for every real $x$. So $b$ sets the horizontal position of the curve: its
   graph is that of $y_{1,c}$ shifted by $(\ln b)/c$, to the right if $b > 1$ and to the left if $b < 1$.
5. $y_{b,c}(x) = y_{b,1}(cx)$ for every real $x$. So $c$ sets the steepness of the curve, by a change of scale of $x$.

See [Inflection point, maximum rate and lag time of the Gompertz growth curve](gompertz-lag-time-and-maximum-rate.md) for
the inflection point.

## Remarks

The parameter $b$ sets the horizontal position of the curve, and so the position of its inflection point, and $c$ sets its steepness. This is not part of the formal statement.

## Sources

- G. Mockaitis, "Mono- and Polyauxic Growth Kinetics: A Semi-Mechanistic Framework for Complex Biological Dynamics", *Bulletin of Mathematical Biology* 88(4) (2026), Article 55, Section 4, Eq. (18), p. 11 (canonical form of the Gompertz function; $y_i$ and $y_f$ as the asymptotic minimum and maximum; roles of $b$ and $c$), <https://doi.org/10.1007/s11538-026-01621-7>; preprint arXiv:2507.05960.
