# Losert–Akin convergence theorem for diploid selection

Let $W$ be a real $n\times n$ matrix with nonnegative entries, the fitnesses of the genotypes formed by $n$ alleles at one locus; $W$ need not be symmetric. Let $\Delta=\{x\in\mathbb R^n:x_i\ge0,\ \sum_ix_i=1\}$, let

$$
w_i(x)=\sum_j\frac{W_{ij}+W_{ji}}2\,x_j,\qquad\bar w(x)=\sum_{i,j}x_ix_jW_{ij}
$$

be the marginal fitness of the allele $i$ and the [mean fitness](../../natural-selection-fisher-s-theorem-and-the-price/diploid-mean-fitness.md), and let

$$
f_i(x)=x_i\,\frac{w_i(x)}{\bar w(x)}
$$

be one generation of [diploid selection](../../natural-selection-fisher-s-theorem-and-the-price/diploid-select.md), with the convention that $f_i(x)=0$ when $\bar w(x)=0$. For every $x_0\in\Delta$ with $\bar w(x_0)>0$ there is a point $x\in\Delta$ with $f(x)=x$ such that

$$
f^m(x_0)\to x\qquad(m\to\infty).
$$

See [Stability hierarchy for fixed points of diploid selection](stability-hierarchy-of-fixed-points-of-diploid-selection.md).

## Remarks

If all entries of $W$ are positive, then $\bar w(x_0)>0$ for every $x_0\in\Delta$, so every orbit in $\Delta$ converges to a fixed point.

This is not part of the formal statement.

## Sources

- V. Losert and E. Akin, "Dynamics of games and genes: discrete versus continuous time", *Journal of Mathematical Biology* 17 (1983), 241–251 (not read; unverified).
- J. Hofbauer, "The selection mutation equation", *Journal of Mathematical Biology* 23 (1985), 41–53, p. 41 (not read; unverified).
