# Two sufficient conditions for the consistency of fully grown random forests

If every tree of a random forest is grown on a small subsample until each leaf holds one observation, then two conditions on the weights of the observations are enough for consistency in mean square. One controls the variation of the regression function, the other the noise, also when the splits depend on the responses.

**Theorem.** Let $X_1,\dots,X_n$ and $X$ be independent and uniform on $[0,1]^d$. Let $Y_i=m(X_i)+\varepsilon_i$, where $m$ is continuous on $[0,1]^d$ and $\varepsilon_1,\dots,\varepsilon_n\sim N(0,\sigma^2)$ are independent of each other and of $X_1,\dots,X_n,X$. For every $n$ consider a random forest of fully grown trees. Each tree draws $a_n$ of the $n$ observations, $1\le a_n\le n$, uniformly without replacement and independently of the data and of $X$. It divides $[0,1]^d$ into leaves that hold exactly one of the drawn observations each; the division may depend on these observations, on their responses and on further randomness. The tree predicts the response of the observation in the leaf of $X$, and the forest averages over the randomness of the trees. Let $W_i$ be the probability, given the data and $X$, that the $i$-th observation is among those drawn and lies in the leaf of $X$, so that the forest predicts

$$
m_n(X)=\sum_{i=1}^nW_iY_i.
$$

If $a_n\log n/n\to0$ and

$$
\mathbb E\sum_iW_i\,(m(X_i)-m(X))^2\to0\qquad\text{and}\qquad\sum_{i\ne j}\mathbb E\,W_iW_j\varepsilon_i\varepsilon_j\to0
$$

as $n\to\infty$, then $\mathbb E\,(m_n(X)-m(X))^2\to0$.

This result is derived here. It does not say that the condition on $a_n$ alone is enough.

## Expansion

A good expansion separates three bounds: for the variation of $m$, by Jensen's inequality for the weights; for the terms with $i=j$, by $W_i\le a_n/n$ and the expected maximum of squared Gaussian noise; and for the terms with $i\ne j$, which are the second condition.

## Depends on

None.

## Proof depends on

None.

## Related results

- [Scornet-Biau-Vert consistency of Breiman's random forests](consistency-of-breiman-random-forests.md): the theorem for trees with few leaves and, under Remarks, the source's own result for fully grown trees.

## Sources

- E. Scornet, G. Biau and J.-P. Vert, *Consistency of random forests*, Annals of Statistics 43(4) (2015), main theorems (Section 3). <https://doi.org/10.1214/15-AOS1321> For the setting only; the result is derived here.
