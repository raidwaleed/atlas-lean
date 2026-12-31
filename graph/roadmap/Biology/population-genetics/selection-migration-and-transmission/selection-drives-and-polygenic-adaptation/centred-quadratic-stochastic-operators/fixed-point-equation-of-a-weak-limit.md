# Fixed-point equation of a weak limit of centred quadratic stochastic iterates

For probability measures $F$ and $G$ on $\mathbb R$ let $\mathbb Q_G^n(F)$, $n\ge0$, be the [iterates](../centred-qsoiter.md) of the [centred quadratic stochastic operator](../centred-qso.md) $\mathbf Q_G$, that is, $\mathbb Q_G^0(F)=F$ and $\mathbb Q_G^{n+1}(F)=\mathbf Q_G(\mathbb Q_G^n(F),\mathbb Q_G^n(F))$. The offspring trait under $\mathbf Q_G(F,F)$ is $\tfrac12(X+X')+Y$ with independent $X,X'\sim F$ and $Y\sim G$. Write $\varphi_\mu$ for the characteristic function of $\mu$.

Suppose that $\mathbf Q_G$ is weakly asymptotically stable at $F$ with limit $H^{(\infty)}$: the iterates $\mathbb Q_G^n(F)$ converge weakly to the probability measure $H^{(\infty)}$. Then

$$
\varphi_{H^{(\infty)}}(s)=\bigl(\varphi_{H^{(\infty)}}(s/2)\bigr)^2\varphi_G(s)\qquad\text{for all }s\in\mathbb R .
$$

## Depends on

- [Centred quadratic stochastic operator](../centred-qso.md)
- [Iterates of a centred quadratic stochastic operator](../centred-qsoiter.md)

## Proof depends on

- [Characteristic functions detect a specified weak limit](../../../../../Probability/characteristic-functions/testing-weak-convergence-against-a-known-charact/characteristic-functions-detect-a-specified-weak.md)
- [Characteristic function of a sum of independent random variables](../../../../../Probability/characteristic-functions/independence-and-characteristic-functions/characteristic-function-independent-sum.md)

## Expansion

The characteristic function of $\mathbf Q_G(F,F)$ is $\varphi_F(s/2)^2\varphi_G(s)$. Apply this to $\mathbb Q_G^n(F)$ and pass to the limit on both sides.

## Sources

- Krzysztof Bartoszek, Joachim Domsta and Małgorzata Pułka, *Weak stability of centred quadratic stochastic operators*, Bull. Malays. Math. Sci. Soc. 42(4) (2019), 1813–1830. <https://doi.org/10.1007/s40840-017-0575-8> Theorem 4.5 (i) and Equation (8), p. 12. Locators use the numbering of the preprint, titled *Centred quadratic stochastic operators*, arXiv:1511.07506.
