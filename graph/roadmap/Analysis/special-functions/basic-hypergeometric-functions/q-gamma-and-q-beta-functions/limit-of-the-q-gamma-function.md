# Limit of the $q$-gamma function as $q$ increases to one

Let $x$ be a complex number that is not one of $0,-1,-2,\ldots$. Then there is a number $q_0$ with $0<q_0<1$ such that the [$q$-gamma function](q-gamma-function.md) $\Gamma_q$ is defined at $x$ for every real $q$ with $q_0<q<1$, and

$$\lim_{q\to1^-}\Gamma_q(x)=\Gamma(x),$$

where $\Gamma$ is the [gamma function](../../gamma-function/euler-gamma-function/complex-gamma.md).

## Expansion

For $0<q<1$ and complex $y$ write $[y]_q=(1-q^y)/(1-q)$, where $q^y=\exp(y\ln q)$. The derivative of $q\mapsto q^y$ at $q=1$ is $y$, so $[y]_q\to y$ as $q\to1^-$.

*The value is defined.* If $\Gamma_q$ is not defined at $x$, then $(x+n)\ln q=2\pi ik$ for integers $n\ge0$ and $k$. Here $k\ne0$, because $x\ne-n$. Taking imaginary parts gives $|\operatorname{Im}x|\,|\ln q|=2\pi|k|\ge2\pi$. This is false when $q<1$ is so close to $1$ that $|\operatorname{Im}x|\,|\ln q|<2\pi$.

*Real $x$ with $0<x\le1$.* For $x=1$ both sides are $1$. Let $0<x<1$ and let $n\ge1$ be an integer. On $(0,\infty)$ the function $\Gamma_q$ is positive and $\ln\Gamma_q$ is convex, by the page on Askey's form of the Bohr–Mollerup theorem. The slopes of adjacent chords of a convex function are nondecreasing, and the slope of the chord over $[n+1,n+2]$ is a weighted mean of the slopes over $[n+1,n+1+x]$ and $[n+1+x,n+2]$. With the functional equation at $n$ and $n+1$ this gives

$$\ln[n]_q\le\frac{\ln\Gamma_q(n+1+x)-\ln\Gamma_q(n+1)}{x}\le\ln[n+1]_q.$$

By the functional equation $\Gamma_q(n+1)=[1]_q\cdots[n]_q$ and $\Gamma_q(n+1+x)=[x]_q[x+1]_q\cdots[x+n]_q\,\Gamma_q(x)$. Hence

$$\frac{[n]_q^{\,x}\,[1]_q\cdots[n]_q}{[x]_q\cdots[x+n]_q}\le\Gamma_q(x)\le\frac{[n+1]_q^{\,x}\,[1]_q\cdots[n]_q}{[x]_q\cdots[x+n]_q}.$$

Keep $n$ fixed and let $q\to1^-$. With $a_n=n^x\,n!/\bigl(x(x+1)\cdots(x+n)\bigr)$ this gives

$$a_n\le\liminf_{q\to1^-}\Gamma_q(x)\le\limsup_{q\to1^-}\Gamma_q(x)\le\left(\frac{n+1}{n}\right)^{x}a_n .$$

Now let $n\to\infty$. By Euler's limit $a_n\to\Gamma(x)$, and $((n+1)/n)^x\to1$, so $\Gamma_q(x)\to\Gamma(x)$.

*Real $x>1$.* Write $x=y+m$ with $0<y\le1$ and an integer $m\ge1$. Then $\Gamma_q(x)=[y]_q[y+1]_q\cdots[y+m-1]_q\,\Gamma_q(y)$ tends to $y(y+1)\cdots(y+m-1)\,\Gamma(y)=\Gamma(x)$.

*Complex $x$ with $\operatorname{Re}x>0$.* Let $H=\{x\in\mathbb C:\operatorname{Re}x>0\}$. Fix $q$. For $x\in H$ and integers $k\ge0$ we have $|q^{x+k}|=q^{\operatorname{Re}x+k}<q^k$, so $\Gamma_q$ is defined on $H$. The series $\sum_kq^k$ converges, so the product $(q^x;q)_\infty=\prod_{k\ge0}(1-q^{x+k})$ converges uniformly absolutely on $H$. It is therefore a holomorphic function of $x$ on $H$ without zeros, and $\Gamma_q$ is holomorphic on $H$. Moreover, with $\sigma=\operatorname{Re}x$,

$$|1-q^{x+k}|\ge1-q^{\sigma+k}>0\quad(k\ge0),\qquad\bigl|(1-q)^{1-x}\bigr|=(1-q)^{1-\sigma},\qquad\text{so}\qquad|\Gamma_q(x)|\le\Gamma_q(\sigma).$$

Let $(q_j)$ be any sequence in $(0,1)$ with $q_j\to1$. Let $0<a<b$. For $a\le\sigma\le b$ the convexity of $\ln\Gamma_{q_j}$ gives $\Gamma_{q_j}(\sigma)\le\max(\Gamma_{q_j}(a),\Gamma_{q_j}(b))$. The sequences $(\Gamma_{q_j}(a))$ and $(\Gamma_{q_j}(b))$ converge by the real case, so they are bounded. So the functions $\Gamma_{q_j}$ are bounded on the strip $a<\operatorname{Re}x<b$ by a constant that does not depend on $j$, and such strips cover $H$. By the real case $\Gamma_{q_j}(t)\to\Gamma(t)$ for every real $t>0$, and these $t$ have accumulation points in $H$. Vitali's theorem gives a holomorphic function $g$ on $H$ with $\Gamma_{q_j}\to g$ at every point of $H$ and $g=\Gamma$ on $(0,\infty)$. Since $\Gamma$ is holomorphic on $H$, the identity theorem gives $g=\Gamma$ on $H$. The sequence was arbitrary, so $\Gamma_q(x)\to\Gamma(x)$ as $q\to1^-$ for every $x\in H$.

*The other $x$.* Let $\operatorname{Re}x\le0$ and choose an integer $m\ge1$ with $\operatorname{Re}x+m>0$. For $q<1$ close enough to $1$ the value $\Gamma_q(x)$ is defined, and then $[x+j]_q\ne0$ for every integer $j\ge0$. By the functional equation

$$\Gamma_q(x)=\frac{\Gamma_q(x+m)}{[x]_q[x+1]_q\cdots[x+m-1]_q}\longrightarrow\frac{\Gamma(x+m)}{x(x+1)\cdots(x+m-1)}=\Gamma(x)\qquad(q\to1^-),$$

where no factor $x+j$ is zero. This is the proof, and it is not part of the statement.

- Source-check: look in the book of Gasper and Rahman for the limit of the $q$-gamma function as $q$ tends to one, compare the statement and the range of $x$ with it and give the place.

## Depends on

- [The $q$-gamma function](q-gamma-function.md)
- [Euler gamma function of a complex variable](../../gamma-function/euler-gamma-function/complex-gamma.md)

## Proof depends on

- [Askey's form of the Bohr–Mollerup theorem for the $q$-gamma function](askey-bohr-mollerup-theorem-for-the-q-gamma-function.md): $\Gamma_q$ is positive and $\ln\Gamma_q$ is convex on $(0,\infty)$.
- [Ordered slopes of adjacent chords](../../../convex-analysis-and-variations/convex-functions/secant-slopes-of-convex-functions/ordered-slopes-of-adjacent-chords.md)
- [Euler’s limit for gamma in the right half-plane](../../gamma-function/euler-gamma-function/euler-limit-for-gamma-in-the-right-half-plane.md)
- [Recurrence of the gamma function](../../gamma-function/gamma-function-recurrence.md)
- [Uniform convergence tests for products of complex-valued functions](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/uniform-convergence-tests-for-complex-products.md)
- [Compact-uniform absolute convergence of a product of holomorphic functions](../../../complex-analysis/weierstrass-products-on-open-sets/holomorphic-product-and-zeros.md)
- [Vitali's convergence theorem](../../../complex-analysis/cauchy-theory/normal-families/vitali.md)
- [Analyticity of the Gamma function](../../gamma-function/digamma-and-trigamma-functions/analytic-at-gamma.md)
- [Identity theorem for agreement on a sequence](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/identity-theorem-for-agreement-on-a-sequence.md)

## Sources

- G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Encyclopedia of Mathematics and its Applications 96, Cambridge University Press, 2004 (not read; unverified).
