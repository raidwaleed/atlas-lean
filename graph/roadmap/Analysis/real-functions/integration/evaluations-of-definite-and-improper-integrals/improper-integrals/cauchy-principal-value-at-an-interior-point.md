# Cauchy principal value at an interior point of a finite interval

Let $f:\mathbb R\to\mathbb R$ be a function and let $a,b,c,L$ be real numbers. The function $f$ *has principal value $L$ at $c$ on $[a,b]$* if

- $a < c < b$;
- there is a $\delta>0$ such that, for every $\varepsilon$ with $0 < \varepsilon < \delta$, the function $f$ is Lebesgue integrable on $[a,c-\varepsilon]$ and on $[c+\varepsilon,b]$;
- the sums of the two integrals converge to $L$ as $\varepsilon$ tends to $0$ from above:

$$
\lim_{\varepsilon\to0^+}\left(\int_a^{c-\varepsilon}f(x)\,dx+\int_{c+\varepsilon}^b f(x)\,dx\right)=L.
$$

## Remarks

The two cutoffs have the same distance $\varepsilon$ from $c$, and the limit is taken of the sum. For the definition that takes the limits of the two integrals separately, for a function that is continuous on $[a,b]$ except at $c$, see [Improper Riemann integral at a finite singularity](improper-riemann-integral-at-a-finite-singularity.md).

These remarks are not part of the definition.

## Sources

- Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §5.5, p. 225: the definition with symmetric cutoffs before Exercise 5.5.13. The use of Lebesgue integrals, with integrability asked for all sufficiently small $\varepsilon$, is an adaptation.
