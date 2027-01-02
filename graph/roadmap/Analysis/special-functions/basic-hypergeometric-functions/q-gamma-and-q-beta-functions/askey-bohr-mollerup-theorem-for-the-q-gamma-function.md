# Askey's form of the Bohr–Mollerup theorem for the $q$-gamma function

Let $0<q<1$, and let $f:(0,\infty)\to(0,\infty)$ be a function such that

- $f(1)=1$;
- $f(x+1)=\dfrac{1-q^x}{1-q}\,f(x)$ for every real $x>0$;
- $\ln f$ is convex on $(0,\infty)$.

Then $f(x)=\Gamma_q(x)$ for every real $x>0$, where $\Gamma_q$ is the [$q$-gamma function](q-gamma-function.md). Conversely, the restriction of $\Gamma_q$ to $(0,\infty)$ has positive real values and these three properties.

## Remarks

The [Bohr–Mollerup theorem](../../gamma-function/bohr-mollerup-theorem.md) states the corresponding uniqueness for the gamma function, with the factor $x$ in place of $(1-q^x)/(1-q)$. This is not part of the statement.

## Expansion

For real $y>0$ write $[y]=(1-q^y)/(1-q)$, which is positive.

*The function $\Gamma_q$ has the properties.* Let $x>0$ be real. The factors $1-q^{x+k}$ with $k\ge0$ are in $(0,1)$, and their product $(q^x;q)_\infty$ is not zero, so it is positive. The same holds for $(q;q)_\infty$, so $\Gamma_q(x)>0$. The first two properties are on the page of the $q$-gamma function. For the third, the logarithm is continuous on $(0,\infty)$, so

$$\ln\Gamma_q(x)=\ln(q;q)_\infty+(1-x)\ln(1-q)+\lim_{N\to\infty}\sum_{k=0}^{N}\bigl(-\ln(1-q^{x+k})\bigr),\qquad -\ln(1-q^{x+k})=\sum_{m=1}^{\infty}\frac{q^{m(x+k)}}{m}.$$

Each function $x\mapsto q^{m(x+k)}/m$ is a positive constant times the exponential of an affine function of $x$, hence convex. Finite sums of convex functions are convex, and the convexity inequality passes to pointwise limits. So each $-\ln(1-q^{x+k})$ is convex on $(0,\infty)$, then the limit over $N$ is convex there, and adding a function of the form $\alpha+\beta x$ keeps convexity.

*Uniqueness for $0<x<1$.* Let $f$ have the three properties and put $\varphi=\ln f$. Let $n\ge1$ be an integer. The first two properties give $f(n+1)=[1][2]\cdots[n]$ and $\varphi(n+1)-\varphi(n)=\ln[n]$, and also $\varphi(n+2)-\varphi(n+1)=\ln[n+1]$. The points $n<n+1<n+1+x<n+2$ are in $(0,\infty)$, and the slopes of adjacent chords of a convex function are nondecreasing. The slope of the chord over $[n+1,n+2]$ is a weighted mean of the slopes over $[n+1,n+1+x]$ and $[n+1+x,n+2]$. So

$$\ln[n]\le\frac{\varphi(n+1+x)-\varphi(n+1)}{x}\le\ln[n+1].$$

By the second property $f(n+1+x)=[x][x+1]\cdots[x+n]\,f(x)$. Hence, with

$$A_n=\frac{[n]^x\,[1][2]\cdots[n]}{[x][x+1]\cdots[x+n]}>0,\qquad\text{we get}\qquad A_n\le f(x)\le\left(\frac{[n+1]}{[n]}\right)^{x}A_n.$$

As $n\to\infty$, both $[n]$ and $[n+1]$ tend to $1/(1-q)>0$, so $([n+1]/[n])^x\to1$ and $A_n\to f(x)$. The numbers $A_n$ do not depend on $f$, and the argument applies to $\Gamma_q$ as well. So $f(x)=\Gamma_q(x)$.

*Uniqueness for all $x>0$.* At $x=1$ both functions have the value $1$. A real $x>1$ is $y+m$ with $0<y\le1$ and an integer $m\ge1$, and the second property gives $f(x)=[y][y+1]\cdots[y+m-1]\,f(y)$, and the same formula for $\Gamma_q$. So $f(x)=\Gamma_q(x)$. This is the proof, and it is not part of the statement.

- Source-check: look in Askey's article and in the book of Gasper and Rahman for the characterisation of the $q$-gamma function by logarithmic convexity, compare the statement with it and give the places.

## Depends on

- [The $q$-gamma function](q-gamma-function.md)

## Proof depends on

- [Power series for the real logarithm](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/power-series-for-the-real-logarithm.md)
- [Strict convexity of the exponential](../../../convex-analysis-and-variations/convex-functions/convexity-of-powers-exponentials-and-logarithms/strict-convexity-of-the-exponential.md)
- [Finite sums of convex functions are convex](../../../convex-analysis-and-variations/convex-functions/convex-on-finset-sum.md)
- [Ordered slopes of adjacent chords](../../../convex-analysis-and-variations/convex-functions/secant-slopes-of-convex-functions/ordered-slopes-of-adjacent-chords.md)

## Sources

- R. Askey, "The $q$-gamma and $q$-beta functions", *Applicable Analysis* 8 (1978), 125–141 (not read; unverified).
- G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Encyclopedia of Mathematics and its Applications 96, Cambridge University Press, 2004 (not read; unverified).
