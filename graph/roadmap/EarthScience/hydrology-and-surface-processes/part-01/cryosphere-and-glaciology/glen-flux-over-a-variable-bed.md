# Shallow-ice flux from Glen's law over a variable bed

Let $b:\mathbb R^2\to\mathbb R$ and $h:\mathbb R^2\times\mathbb R\to\mathbb R$ be functions, put $s(x,t)=b(x)+h(x,t)$, and let $A$, $\rho$, $g$ and $n$ be real numbers. The shallow-ice flux at $x\in\mathbb R^2$ and $t\in\mathbb R$ is the vector

$$
\mathbf q(x,t)=-\frac{2A(\rho g)^n}{n+2}\,h(x,t)^{n+2}
\lvert\nabla_x s(x,t)\rvert^{n-1}\nabla_x s(x,t)\in\mathbb R^2.
$$

Here $\nabla_x s(x,t)$ is the [gradient](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md) of $s$ in $x$ at fixed $t$ if $s$ is differentiable in $x$ there, and the zero vector if it is not. Its norm is [Euclidean](../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md). The powers are [real powers](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers-of-a-nonnegative-real-number/restricting-the-real-power-to-nonnegative-bases.md) with $0^0=1$. For $n=1$ the factor with exponent $n-1$ is one even at zero slope.

The formula has a value for all real $h(x,t)$, $A$, $\rho$, $g$ and $n$, by these conventions: $0^p=0$ for $p\neq0$; $r^p=e^{p\log\lvert r\rvert}\cos(\pi p)$ for $r\lt0$; the fraction is $0$ when $n=-2$.

## Remarks

The source's claims beyond the statement above. Use a shallow-ice approximation for isothermal ice with no sliding at the bed. Write $x$ for horizontal position and $t$ for time. The ice has thickness $h(x,t)$ above a fixed bed of elevation $b(x)$, so its surface lies at $s(x,t)$. Take a constant density $\rho>0$, gravitational acceleration of magnitude $g>0$, and constants $A>0$ (rate factor) and $n\ge 1$ (real stress exponent) in Glen's law. At an ice-covered point ($h>0$) where $s$ is differentiable in $x$, the model takes $\mathbf q(x,t)$ as the depth-integrated horizontal ice flux per unit width.

The horizontal gradient here measures surface slope, not just variation in thickness.

## Sources

- A. H. Jarosch, C. G. Schoof and F. S. Anslow, [*Restoring mass conservation to shallow ice flow models over complex terrain*](https://tc.copernicus.org/articles/7/229/2013/tc-7-229-2013.pdf), The Cryosphere 7 (2013), §2, p. 230, (1b)–(1c) and the restriction to positive thickness immediately below, and p. 231, (10) for the slope of $b+h$. Here $x$ collects both horizontal coordinates.
- E. Bueler, [*Stable finite volume element schemes for the shallow-ice approximation*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/229B340A46F2EE14CDEC82C5045731AE/S0022143015000039a.pdf/div-class-title-stable-finite-volume-element-schemes-for-the-shallow-ice-approximation-div.pdf), Journal of Glaciology 62 (2016), §2, p. 231, (1)–(3) and the discussion following (3), for the basal condition, integrated flux, exponent range and distinction between the two gradients. The thickness $H$ is written $h$ here.
