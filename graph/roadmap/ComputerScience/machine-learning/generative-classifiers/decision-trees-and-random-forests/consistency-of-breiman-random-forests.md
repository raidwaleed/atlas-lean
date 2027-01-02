# Scornet-Biau-Vert consistency of Breiman's random forests

Breiman's original random forest algorithm, with CART splits on subsamples, is $L^2$-consistent for additive regression models when the number of leaves grows slowly relative to the subsample size.

**Theorem (Scornet–Biau–Vert).** Let $X$ be uniform on $[0,1]^d$ and $Y=\sum_{j=1}^dm_j(X^{(j)})+\varepsilon$, with each $m_j$ continuous and $\varepsilon\sim N(0,\sigma^2)$ independent of $X$. Let the training data be $n$ i.i.d. copies of $(X,Y)$, independent of the query point $X$. Let $m_n$ be Breiman's random forest estimate: each tree is grown on a subsample of size $a_n$ drawn uniformly without replacement, choosing at each node a fresh uniformly random set of $m_{\mathrm{try}}$ coordinates, for a fixed $1\le m_{\mathrm{try}}\le d$, and among them the CART split maximizing the decrease in empirical variance, splitting only nodes admitting a nonempty split, level by level, skipping singleton leaves, all nodes of one level before any node of the next, stopping when the tree has $t_n$ leaves, and predicting the mean response in the leaf of the query point; the forest averages infinitely many trees. If $a_n\to\infty$, $t_n\to\infty$ and

$$
\frac{t_n(\log a_n)^9}{a_n}\to0,
$$

then $\mathbb E\,(m_n(X)-m(X))^2\to0$, where $m=\sum_jm_j$.

## Remarks

The source's claims beyond the statement above.

- Fully grown trees, $t_n=a_n$: the source's Theorem 2 gives the same conclusion $\mathbb E\,(m_n(X)-m(X))^2\to0$ when $a_n\to\infty$ and $a_n\log n/n\to0$, under an additional hypothesis on the dependence of the CART partitions on the responses. That hypothesis is not spelled out here, and the two rates alone are not claimed to be enough.

## Expansion

Define the CART split criterion and the theoretical (population) CART splits. Show that for additive models, cells of trees built with theoretical splits have vanishing variation of $m$ (a key lemma exploiting additivity). Prove that empirical CART splits are close to theoretical ones uniformly, by a stochastic equicontinuity argument. Combine with a variance bound depending on $t_n$, $a_n$ and the Gaussian noise, which produces the logarithmic factor. For fully grown trees ($t_n=a_n$), the source's Theorem 2 gives the same conclusion $\mathbb E\,(m_n(X)-m(X))^2\to0$ when $a_n\to\infty$ and $a_n\log n/n\to0$, under its additional hypothesis on the dependence of the CART partitions on the responses. This case is not part of the theorem above; to state it as a separate target, spell out that hypothesis first.

## Depends on

- [Information gain of a split](../../supervised-learning/information-gain-in-decision-trees/info-gain.md)

## Proof depends on

- [Information gain of a split](../../supervised-learning/information-gain-in-decision-trees/info-gain.md)

## Related results

- [Two sufficient conditions for the consistency of fully grown random forests](fully-grown-random-forests-consistency-conditions.md): derived on that page, and not claimed to be the source's hypothesis.

## Sources

- E. Scornet, G. Biau and J.-P. Vert, *Consistency of random forests*, Annals of Statistics 43(4) (2015), main theorems (Section 3). <https://doi.org/10.1214/15-AOS1321>
