# Weak limits of centred quadratic stochastic iterates as the solutions of a fixed-point equation

For probability measures $F$ and $G$ on $\mathbb R$ let $\mathbb Q_G^n(F)$, $n\ge0$, be the [iterates](../centred-qsoiter.md) of the [centred quadratic stochastic operator](../centred-qso.md) $\mathbf Q_G$, that is, $\mathbb Q_G^0(F)=F$ and $\mathbb Q_G^{n+1}(F)=\mathbf Q_G(\mathbb Q_G^n(F),\mathbb Q_G^n(F))$. The offspring trait under $\mathbf Q_G(F,F)$ is $\tfrac12(X+X')+Y$ with independent $X,X'\sim F$ and $Y\sim G$. Write $\varphi_\mu$ for the characteristic function of $\mu$.

A probability measure $H$ on $\mathbb R$ is the weak limit of $\mathbb Q_G^n(F)$ for some probability measures $F$ and $G$ on $\mathbb R$ if and only if there is a characteristic function $\varphi$ of a probability measure on $\mathbb R$ with

$$
\varphi_H(s)=\bigl(\varphi_H(s/2)\bigr)^2\varphi(s)\qquad\text{for all }s\in\mathbb R .
$$

## Depends on

- [Centred quadratic stochastic operator](../centred-qso.md)
- [Iterates of a centred quadratic stochastic operator](../centred-qsoiter.md)

## Proof depends on

- [Fixed-point equation of a weak limit of centred quadratic stochastic iterates](fixed-point-equation-of-a-weak-limit.md)
- [Characteristic functions determine finite measures](../../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/char-fun-determines-finite-measures.md)
- [Characteristic function of a sum of independent random variables](../../../../../Probability/characteristic-functions/independence-and-characteristic-functions/characteristic-function-independent-sum.md)

## Expansion

One direction is the fixed-point equation of a weak limit. For the other one, if $\varphi=\varphi_G$ solves the equation, then $\mathbf Q_G(H,H)$ and $H$ have the same characteristic function, so $H$ is a fixed point and the iterates that start at $H$ are constant.

## Sources

- Krzysztof Bartoszek, Joachim Domsta and Małgorzata Pułka, *Weak stability of centred quadratic stochastic operators*, Bull. Malays. Math. Sci. Soc. 42(4) (2019), 1813–1830. <https://doi.org/10.1007/s40840-017-0575-8> Theorem 4.5 (ii), p. 12. Locators use the numbering of the preprint, titled *Centred quadratic stochastic operators*, arXiv:1511.07506.
