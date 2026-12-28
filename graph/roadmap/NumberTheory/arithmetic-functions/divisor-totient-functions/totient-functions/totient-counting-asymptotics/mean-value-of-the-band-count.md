# The weighted sum over totient values is a mean value of the band count

Let $k \ge 1$ be a natural number, let $N_k(x)$ be the number of [totient values $v \le x$ with $kx < \ell(v) \le (k+1)x$](weighted-totient-counts.md), and let $f_k$ be the [weight of the band](weighted-totient-counts.md). For every set $S$ of totient values let $N_k(x; S)$ be the number of the $v \in S$ that are counted by $N_k(x)$. Then

$$
\int_0^\infty N_k(x; S)\, \frac{dx}{x^2} = \sum_{v \in S} \frac{1}{v}\, f_k\Bigl(\frac{\ell(v)}{v}\Bigr) ,
$$

where both sides may be infinite. In particular a single totient value $v$ contributes $f_k(\ell(v)/v)/v$, which is positive exactly if $\ell(v) > kv$.

## Depends on

- [Totients with least preimages in a moving band](weighted-totient-counts.md)

## Proof depends on

- [The band count of least totient preimages is a difference of two counts](band-count-as-a-difference.md)
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

A good expansion computes the integral for a single totient value, and then sums over $S$.

## Sources

- ATLAS, [Totients with least preimages in a moving band](weighted-totient-counts.md), for the definitions only. The main result is derived here.
