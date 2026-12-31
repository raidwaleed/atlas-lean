# Normalized weighted norm for moment-curve decoupling

Let $n\ge0$ be an integer, let $1\le p<\infty$, and let $B=B(c_B,R)$ be the open Euclidean ball in $\mathbb R^n$ with centre $c_B$ and radius $R>0$, with its [ball weight](moment-curve-ball-weight.md) $w_B(x)=(1+|x-c_B|/R)^{-100n}$. Let $|B|$ be the Lebesgue measure of $B$. For $F:\mathbb R^n\to\mathbb C$ put

$$
\|F\|_{L^p_\sharp(w_B)}=\begin{cases}\displaystyle\left(\frac1{|B|}\int_{\mathbb R^n}|F(x)|^p\,w_B(x)\,dx\right)^{1/p}&\text{if }F\text{ is Lebesgue measurable},\\\infty&\text{otherwise,}\end{cases}
$$

where $dx$ is Lebesgue measure. The value lies in $[0,\infty]$, and it is $\infty$ when the integral diverges.

See [Weighted norm for moment-curve decoupling](moment-curve-weighted-norm.md) for the norm $\|F\|_{L^p(w_B)}$ without the factor $1/|B|$, and [Extension operator for the moment curve](moment-curve-extension-operator.md) for the functions to which it is applied.

## Remarks

The two norms satisfy $\|F\|_{L^p_\sharp(w_B)}=|B|^{-1/p}\,\|F\|_{L^p(w_B)}$. This is not part of the definition.

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Sections 1 and 2, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).
