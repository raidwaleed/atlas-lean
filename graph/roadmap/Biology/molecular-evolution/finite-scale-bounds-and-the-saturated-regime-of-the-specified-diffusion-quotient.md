# Finite-scale bounds and the saturated regime of the specified diffusion quotient

Let the target size $n\ge 0$ be an integer and let $0\le u < 1$ be the probability of a
lethal hit at each site. In the independent-site model the relative expected contribution
is $w=(1-u)^n$. Its deficit $s=1-w$ satisfies $0\le s < 1$ and $s\le nu$.

Use the Wright–Fisher diffusion approximation with integer copy scale $M\ge 1$, initial
frequency $1/M$ and scaled coefficient $\sigma=-Ms$. Write $U_\sigma$ for
[Kimura's fixation function](../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md).
This scaling specifies a real function, not an exact formula for a finite population.

The fixation probability relative to one neutral copy is the
[exponential quotient](a-uniform-exponential-quotient-comparison-for-integer-scales.md)

$$
M U_{-Ms}(1/M)=R_M(s)=\frac{M}{\sum_{j=0}^{M-1}e^{2js}}.
$$

With $g(0)=1$ and $g(y)=y/(e^y-1)$ for $y > 0$, the bounds are

$$
1-Mnu\le 1-Ms\le g(2Ms)\le R_M(s)\le 1.
$$

For $s > 0$ the exact ratio is $R_M(s)=g(2Ms)(e^{2s}-1)/(2s)$. If $n=0$ or $u=0$,
then $s=0$ and $R_M(0)=1$. If $M=1$, the initial frequency is one and $R_1(s)=1$.

Along any sequence with $Mnu\to 0$, the relative probability tends to one. If
$M\to\infty$ and $Ms\to c$ for a finite $c\ge 0$, then $R_M(s)\to g(2c)$.
For fixed $s > 0$, $R_M(s)\to 0$ as $M\to\infty$.

Divergence of $Mnu$ alone does not force this last limit. For $M=2$, $u=1/2$ and
$n\to\infty$, the deficit tends to one and $Mnu\to\infty$, but
$R_2(s)\to 2/(1+e^2) > 0$.

## Depends on

- [Kimura's fixation probability](../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md)
- [A uniform exponential quotient comparison for integer scales](a-uniform-exponential-quotient-comparison-for-integer-scales.md)

## Proof depends on

- [Closed form at a nonzero coefficient](../population-genetics/diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/kimura-fixation-eq-of-ne-zero.md)
- [Neutral fixation probability](../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-neutral.md)
- [Fixation at frequency one](../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-one-right.md)
- [Powers of a nonnegative number below one tend to zero](../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/powers-of-a-nonnegative-number-below-one-tend-to-zero.md)

## Sources

- The target model and diffusion comparison are derived here using `kimuraFixation` and Bernoulli's inequality `one_add_mul_le_pow`. They do not establish an empirical explanation of genome complexity.

- M. Lynch and J. S. Conery, *The origins of genome complexity*, Science 302 (2003), 1401–1404, abstract (not read; unverified), for the hypothesis that passive population-size effects largely explain the origins of genome complexity. <https://doi.org/10.1126/science.1089370>
