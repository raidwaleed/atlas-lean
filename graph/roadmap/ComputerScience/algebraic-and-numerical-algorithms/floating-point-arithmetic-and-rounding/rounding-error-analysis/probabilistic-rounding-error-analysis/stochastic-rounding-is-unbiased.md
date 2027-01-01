# Mean of stochastic rounding

Let $F$ be a set of real numbers (in the source, the floating-point numbers) and $x$ a real number such that $F$ has a largest member $\lfloor x \rfloor$ at most $x$ and a smallest member $\lceil x \rceil$ at least $x$. Then the value $\mathrm{fl}(x)$ produced by [stochastic rounding](stochastic-rounding.md) satisfies $\mathbb{E}[\mathrm{fl}(x)] = x$, and if $x \ne 0$ the relative error $\delta = (\mathrm{fl}(x) - x)/x$ has mean zero.

If $x \notin F$, rounding $x$ to $\lceil x \rceil$ or $\lfloor x \rfloor$ with probability $1/2$ each has mean $(\lceil x \rceil + \lfloor x \rfloor)/2$. This is not the input in general: there is then a real number $z \notin F$, for which $F$ also has a largest member at most $z$ and a smallest member at least $z$, whose rounded value under this second law has a mean different from $z$.

## Remarks

Stochastic rounding is unbiased: this is the equation $\mathbb{E}[\mathrm{fl}(x)] = x$ above.

## Sources

- M. P. Connolly, N. J. Higham and T. Mary, "Stochastic rounding and its probabilistic backward error analysis", *SIAM J. Sci. Comput.* 43(1):A566–A585, 2021; MIMS EPrint 2020.12, Section 4.1, Lemma 4.4 and its proof, and the remark after it on mode 1. <https://eprints.maths.manchester.ac.uk/2763/1/paper.pdf>
