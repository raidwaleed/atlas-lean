# Characteristic function of a symmetric law with power tails near the origin

Let $G$ be a probability measure on $\mathbb R$ that is symmetric, with

$$
G(-\infty,-x]=G[x,\infty)\le C\,x^{-(1+\epsilon)}\qquad\text{for all }x>0,
$$

for some $C>0$ and $\epsilon\in(0,1)$, and let $\varphi_G$ be its characteristic function. Then there is a constant $C'>0$ such that

$$
|1-\varphi_G(s)|<C'|s|^{1+\epsilon}\qquad\text{for every }s\ne0 .
$$

## Remarks

The source's claims beyond the statement above. Bartoszek, Domsta and Pułka, *Centred quadratic stochastic operators* ([arXiv:1511.07506v1](https://arxiv.org/abs/1511.07506v1), 2015), Corollary 5.3 (p. 15), give a separate limit for symmetric $G$ whose two tails are each $C/x + o(1/x)$ as $x\to\infty$, with $C>0$ (Eq. (9), p. 14, at $\varepsilon=0$). For each real $s$, the powers $(\varphi_G(s/n))^n$ converge to $\exp(-C\pi|s|)$. The preprint cites Borovkov (1972) and Feller (1966) for the claim rather than giving a proof. The journal article, *Weak stability of centred quadratic stochastic operators*, Bull. Malays. Math. Sci. Soc. 42 (2019), gives the same limit in [Proposition 5, using Eq. (13)](https://doi.org/10.1007/s40840-017-0575-8).

## Depends on

None.

## Proof depends on

None.

## Expansion

As $G$ is symmetric, $1-\varphi_G(s)=\int(1-\cos(sx))\,dG(x)$. Split the integral at $|x|=1/|s|$. On the inner part use $1-\cos(sx)\le\frac12s^2x^2$ and compute the truncated second moment from the tails; on the outer part use the tail bound.

## Sources

- Krzysztof Bartoszek, Joachim Domsta and Małgorzata Pułka, *Weak stability of centred quadratic stochastic operators*, Bull. Malays. Math. Sci. Soc. 42(4) (2019), 1813–1830. <https://doi.org/10.1007/s40840-017-0575-8> Proposition 5.1, pp. 13–14, and Corollary 5.3. Locators use the numbering of the preprint, titled *Centred quadratic stochastic operators*, arXiv:1511.07506.
