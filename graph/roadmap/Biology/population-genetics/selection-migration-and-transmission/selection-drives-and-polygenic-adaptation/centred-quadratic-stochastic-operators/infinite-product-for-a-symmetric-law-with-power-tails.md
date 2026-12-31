# Convergence of the infinite product for a symmetric law with power tails

Let $G$ be a symmetric probability measure on $\mathbb R$ with $G(-\infty,-x]=G[x,\infty)\le C\,x^{-(1+\epsilon)}$ for all $x>0$, for some $C>0$ and $\epsilon\in(0,1)$, and let $\varphi_G$ be its characteristic function. Then for every $s\in\mathbb R$ the products

$$
\prod_{j=0}^{n-1}\Bigl(\varphi_G\bigl(s/2^j\bigr)\Bigr)^{2^j}
$$

converge as $n\to\infty$.

These are the products in the [weak limit of the iterates of a centred quadratic stochastic operator](weak-limit-of-iterates-of-a-centred-quadratic-stochastic-operator.md), here without assuming that $G$ has a finite second moment.

## Depends on

None.

## Proof depends on

- [Characteristic function of a symmetric law with power tails near the origin](characteristic-function-of-a-symmetric-law-with-power-tails.md)

## Expansion

The bound $|1-\varphi_G(s)|<C'|s|^{1+\epsilon}$ suffices: the power-tail condition replaces the variance with a summable bound $\sum_j2^j|s/2^j|^{1+\epsilon}$ for the distances of the factors from $1$.

## Sources

- Krzysztof Bartoszek, Joachim Domsta and Małgorzata Pułka, *Weak stability of centred quadratic stochastic operators*, Bull. Malays. Math. Sci. Soc. 42(4) (2019), 1813–1830. <https://doi.org/10.1007/s40840-017-0575-8> Theorem 4.3 (iii) and Remark 4.4, pp. 11–12, and Proposition 5.1, pp. 13–14. Locators use the numbering of the preprint, titled *Centred quadratic stochastic operators*, arXiv:1511.07506.
