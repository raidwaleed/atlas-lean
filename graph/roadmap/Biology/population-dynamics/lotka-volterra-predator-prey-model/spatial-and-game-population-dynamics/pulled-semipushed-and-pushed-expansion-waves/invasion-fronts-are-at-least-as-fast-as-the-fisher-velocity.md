# Invasion fronts are at least as fast as the Fisher velocity

Let $D,N>0$ and let $r:[0,N]\to\mathbb R$ be continuous with $r(0)>0$. Let $v\in\mathbb R$ and let $n:\mathbb R\to(0,N)$ be a twice differentiable nonincreasing function with

$$
D\,n''+v\,n'+r(n)\,n=0,\qquad \lim_{\zeta\to-\infty}n(\zeta)=N,\qquad \lim_{\zeta\to+\infty}n(\zeta)=0 .
$$

So $n(x-vt)$ is a monotone front that invades $n=0$ with speed $v$ in the equation $\partial_tn=D\,\partial_x^2n+r(n)\,n$. Then

$$v\ge v_F=2\sqrt{D\,r(0)}.$$

For $N=1$ and $r(n)=r_0(1-n)$ these are the nonincreasing [traveling fronts of the Fisher–KPP equation](../../../../../Analysis/ordinary-differential-equations/is-front.md).

## Depends on

- [Traveling front of the Fisher–KPP equation](../../../../../Analysis/ordinary-differential-equations/is-front.md)

## Proof depends on

None.

## Related results

- [Every Fisher–KPP front speed is at least the minimal speed](../../../../pattern-formation/fisher-kpp-travelling-waves/two-mul-sqrt-le-of-is-front.md), the case of logistic growth

## Expansion

The statement for a general growth rate and its proof are derived here; no further steps need pages.

## Sources

- G. Birzu, O. Hallatschek and K. S. Korolev, "Fluctuations uncover a distinct class of traveling waves", *Proceedings of the National Academy of Sciences USA* (2018), Eq. 2 and the surrounding text, for the Fisher velocity and the inequality. <https://doi.org/10.1073/pnas.1715737115> (PMC5910819)
- The statement in this form and its proof are derived here.
