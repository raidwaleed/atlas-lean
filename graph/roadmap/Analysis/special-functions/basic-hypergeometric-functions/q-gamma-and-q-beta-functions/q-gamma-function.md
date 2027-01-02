# The $q$-gamma function

Let $0<q<1$. For real $a>0$ and complex $w$ write $a^w=\exp(w\ln a)$, with the real logarithm $\ln a$, and for complex $b$ let $(b;q)_\infty=\prod_{n=0}^{\infty}(1-bq^n)$ be the [infinite $q$-Pochhammer symbol](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/q-pochhammer-symbol/q-pochhammer-inf.md). The **$q$-gamma function** is given by

$$\Gamma_q(x)=\frac{(q;q)_\infty}{(q^x;q)_\infty}\,(1-q)^{1-x}$$

for every complex number $x$ such that $q^{x+n}\ne1$ for every integer $n\ge0$. The excluded points are the numbers $-n+2\pi ik/\ln q$ with integers $n\ge0$ and $k$. For every other $x$ the denominator is not zero, so $\Gamma_q(x)$ is defined.

If $x$ is not an excluded point, then neither is $x+1$. Since $(q^x;q)_\infty=(1-q^x)\,(q^{x+1};q)_\infty$, the definition gives the functional equation

$$\Gamma_q(x+1)=\frac{1-q^x}{1-q}\,\Gamma_q(x).$$

In particular, $\Gamma_q(1)=1$ and $\Gamma_q(n+1)=\prod_{k=1}^{n}\frac{1-q^k}{1-q}$ for every integer $n\ge0$.

## Expansion

*Excluded points.* For complex $w$ the equation $q^w=\exp(w\ln q)=1$ holds exactly when $w\ln q=2\pi ik$ for an integer $k$. With $w=x+n$ this gives the stated points. If $q^{x+n}\ne1$ for every integer $n\ge0$, then $q^{(x+1)+n}=q^{x+(n+1)}\ne1$ for every integer $n\ge0$.

*The denominator is not zero.* The product of the factors $1+|q^x|q^n$ converges, because it is $(-|q^x|;q)_\infty$. So the product $(q^x;q)_\infty$ converges absolutely, and it can vanish only if one of its factors $1-q^{x+n}$ is zero.

*Functional equation.* The first factor of $(q^x;q)_\infty$ is $1-q^x$, and the product of the other factors is $(q^{x+1};q)_\infty$. Here $1-q^x\ne0$, because $x$ is not an excluded point. Hence

$$\Gamma_q(x+1)=\frac{(q;q)_\infty}{(q^{x+1};q)_\infty}(1-q)^{-x}=\frac{(1-q^x)\,(q;q)_\infty}{(q^x;q)_\infty}\cdot\frac{(1-q)^{1-x}}{1-q}=\frac{1-q^x}{1-q}\,\Gamma_q(x).$$

The point $x=1$ is not excluded, because $q^{1+n}<1$ for every integer $n\ge0$. The definition gives $\Gamma_q(1)=1$, and induction on $n$ gives the values at the positive integers. This is the proof, and it is not part of the definition.

- Source-check: look in the book of Gasper and Rahman and in Askey's article for the definition of the $q$-gamma function and its functional equation, compare them with this page and give the places.

## Depends on

- [Infinite $q$-Pochhammer symbol](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/q-pochhammer-symbol/q-pochhammer-inf.md)
- [Real logarithm](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Convergence of the infinite $q$-Pochhammer product](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/q-pochhammer-symbol/has-prod-q-pochhammer-inf.md)
- [An absolutely convergent complex product can vanish only at a zero factor](../../../complex-analysis/infinite-products-of-complex-numbers/a-zero-limit-requires-a-zero-factor.md)

## Sources

- R. Askey, "The $q$-gamma and $q$-beta functions", *Applicable Analysis* 8 (1978), 125–141 (not read; unverified).
- G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Encyclopedia of Mathematics and its Applications 96, Cambridge University Press, 2004 (not read; unverified).
