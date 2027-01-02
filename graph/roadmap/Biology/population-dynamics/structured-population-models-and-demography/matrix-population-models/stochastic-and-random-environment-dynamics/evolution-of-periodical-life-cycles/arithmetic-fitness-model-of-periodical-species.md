# Global fitness of two periodical species

Two species $\mathcal C_1$ and $\mathcal C_2$ have emergence periods $c_1$ and $c_2$, which are natural numbers: species $\mathcal C_i$ emerges in the years $t$ that are multiples of $c_i$. Let $v=(\nu_1,\nu_2,\nu_3,\nu_4)$ be a tuple of integers, called the fitness tuple. The local fitness of the two species in the year $t$ is

$$
f_1(t)=\begin{cases}\nu_3&\text{if }c_1\mid t\text{ and }c_2\mid t,\\ \nu_1&\text{if }c_1\mid t\text{ and }c_2\nmid t,\\ 0&\text{if }c_1\nmid t,\end{cases}
\qquad
f_2(t)=\begin{cases}\nu_4&\text{if }c_1\mid t\text{ and }c_2\mid t,\\ \nu_2&\text{if }c_2\mid t\text{ and }c_1\nmid t,\\ 0&\text{if }c_2\nmid t.\end{cases}
$$

So $\nu_1$ and $\nu_2$ are the payoffs of emerging alone, and $\nu_3$ and $\nu_4$ those of emerging together. For $c_1,c_2\ge1$ the global fitness of the pair of periods is the pair $(F_1,F_2)$ of rational numbers

$$
F_1(c_1,c_2)=\frac1{c_2}\sum_{t=1}^{c_1c_2}f_1(t),\qquad F_2(c_1,c_2)=\frac1{c_1}\sum_{t=1}^{c_1c_2}f_2(t).
$$

When $c_1=0$ or $c_2=0$, both values are $0$ by convention.

See [Numbers of emergences of two periodical species](emergences-of-two-periodical-species.md), [Closed form of the global fitness of two periodical species](closed-form-of-the-global-fitness.md) and [Fixed points of period mutations of bounded size](p-fixed-point-of-period-mutations.md).

## Remarks

For $c_1,c_2\ge1$, species $\mathcal C_1$ emerges $c_2$ times and species $\mathcal C_2$ emerges $c_1$ times in the years $1,\dots,c_1c_2$, so $F_i$ is the average payoff of $\mathcal C_i$ per emergence.

In the model of periodical life cycles the periods are at least $2$ and the payoffs are $-1$ (bad), $0$ (neutral) or $1$ (good).

Arithmetically, the four principles ([coprime periods](coprime-periods-under-mutual-avoidance.md), a prime period under [competition](prime-periods-under-competition.md) or [predation](prime-periods-under-predation.md), and [equal periods and one period a multiple of the other](multiple-or-equal-periods-under-dependence.md)) reproduce prime life cycles such as the 13- and 17-year cicadas and the large composite cycles of bamboos, such as multiples of small primes up to 120 years. Prime periods arise because a prime $c$ shares no factor greater than $1$ with any smaller period $d\ge1$, so a predator or competitor with a shorter cycle coincides with it only once in the years $1,\dots,c_1c_2$, the minimum possible for periods of at least $1$.

These remarks are not part of the definition.

## Sources

- Eric Goles, Ivan Slapničar and Marco A. Lardies, "Universal evolutionary model for periodical species", arXiv (2020), Section 2 (model and fitness tuples), <https://doi.org/10.48550/arXiv.2010.00940>.
