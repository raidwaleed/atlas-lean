# Extension operator for the moment curve

Let $n\ge0$ be an integer, let $\gamma_n(t)=(t,t^2,\ldots,t^n)$ for $t\in\mathbb R$ be the [moment curve](../../../Combinatorics/polytopes-simplicial-complexes/cyclic-polytopes/moment-curve.md), let $J\subseteq\mathbb R$, and let $g:\mathbb R\to\mathbb C$. For $x=(x_1,\ldots,x_n)\in\mathbb R^n$ put

$$
E_J^{(n)}g(x)=\begin{cases}\displaystyle\int_Jg(t)\exp\!\left(2\pi i\sum_{\ell=1}^n x_\ell t^\ell\right)\,dt&\text{if the integrand is integrable over }J,\\0&\text{otherwise.}\end{cases}
$$

Here $dt$ is Lebesgue measure restricted to $J$; if $J$ is not measurable, this is the measure $A\mapsto\lambda^*(A\cap J)$ on the Lebesgue measurable sets $A$, with $\lambda^*$ the Lebesgue outer measure. The integrand is called integrable over $J$ when, for this measure, it is equal almost everywhere to a Lebesgue measurable function whose absolute value has a finite integral. The map $E_J^{(n)}$ is called the extension operator for the moment curve over $J$. It is abbreviated to $E_J$ when the dimension is fixed.

See [Ball weight for moment-curve decoupling](moment-curve-ball-weight.md), [Weighted norm for moment-curve decoupling](moment-curve-weighted-norm.md) and [Normalized weighted norm for moment-curve decoupling](moment-curve-normalized-weighted-norm.md) for the weight and the norms that are used for $E_J^{(n)}g$.

## Remarks

The exponential is continuous in $t$ and has absolute value $1$, so the integrand is integrable over $J$ for one $x$, and then for all $x$, exactly when $g$ is integrable over $J$. When $J$ is Lebesgue measurable, only the values of $g$ at almost every point of $J$ matter. So $E_J^{(n)}g$ is given by the integral at every $x\in\mathbb R^n$ when $J\subseteq[0,1]$ is an interval and $g\in L^1([0,1])$ is complex valued, extended to $\mathbb R$ in any way. This is not part of the definition.

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Sections 1 and 2, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).
