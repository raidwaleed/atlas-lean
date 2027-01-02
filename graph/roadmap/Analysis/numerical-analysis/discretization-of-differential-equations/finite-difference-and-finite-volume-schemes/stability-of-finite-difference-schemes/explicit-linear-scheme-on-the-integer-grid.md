# Explicit linear scheme on the integer grid

Let $r \ge 0$ be an integer and let $c_{-r}, \dots, c_r$ be real numbers. The explicit linear scheme of radius $r$ with coefficients $c_m$ is the map $S$ that sends a sequence $U : \mathbb{Z} \to \mathbb{R}$ to the sequence

$$
(SU)_j = \sum_{m=-r}^{r} c_m\, U_{j+m}, \qquad j \in \mathbb{Z}.
$$

The coefficients are the same at every grid point $j$. For $r = 0$ this is $SU = c_0 U$.

See [Monotonicity preservation by explicit linear schemes](monotonicity-preservation-by-explicit-linear-schemes.md) and [Godunov's order barrier for linear monotone schemes](godunov-order-barrier-for-linear-monotone-schemes.md) for results on these schemes.

## Remarks

As a time-stepping method the scheme is used in the form $U^{n+1} = S U^n$, with coefficients that do not depend on $n$. This is not part of the definition.

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 3.5, formula (3.5.1), p. 135: the explicit scalar one-step formula $v^{n+1}_j = \sum_{\mu=-\ell}^{r} \alpha_\mu v^n_{j+\mu}$ with fixed coefficients on the infinite grid. <https://people.maths.ox.ac.uk/trefethen/pdetext.html>
