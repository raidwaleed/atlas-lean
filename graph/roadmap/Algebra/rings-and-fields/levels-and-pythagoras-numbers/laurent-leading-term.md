# The leading term of a Laurent series

Let $k$ be a field of any characteristic and let $k[[t]]$ be the formal power series ring in one variable. Write $k((t))$ for its fraction field, the Laurent series field. A series has no leading term exactly when it is zero. For a nonzero $f\in k((t))$, there is a unique least exponent $N\in\mathbb Z$ with nonzero coefficient $a_N$. There is a unique sequence $(b_j)_{j\ge 0}$ with $b_0\ne 0$ such that

$$
f=t^N\sum_{j\ge 0}b_j t^j.
$$

The **$t$-adic order** $v_t(f)$, **leading coefficient** and **leading term** are $N$, $a_N$ and $a_Nt^N$, respectively. The normalized series $t^{-N}f$ is a unit of $k[[t]]$. Its coefficient $b_j$ is the coefficient of $t^{N+j}$ in $f$, so its constant coefficient is $a_N$.

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258. See the notation and conventions on p. 3 of arXiv:1303.1005v2 for the fraction-field notation, and the paragraph immediately before Theorem 5.1, p. 13, for the order of a one-variable power series. The Laurent-series definition extends this order by allowing negative exponents.
