# Microcanonical energy-shell measure and Boltzmann entropy density

For $n=0,1,2,\ldots$ let $(\Omega_n,\mathcal F_n,\nu_n)$ be a $\sigma$-finite measure space, for instance a probability space, let $V_n>0$ be real numbers with $V_n\to\infty$, and let $H_n:\Omega_n\to\mathbb R$ be measurable. The function $h_n=H_n/V_n$ is the mean energy. For $u\in\mathbb R$ and $\delta>0$ the energy shell at $u$ of half-width $\delta$ is

$$
\Sigma_{n,\delta}(u)=\{\omega\in\Omega_n:|h_n(\omega)-u|\le\delta\}.
$$

1. When $0<\nu_n(\Sigma_{n,\delta}(u))<\infty$, the microcanonical probability measure on the shell is the normalised restriction of $\nu_n$, given for $A\in\mathcal F_n$ by

    $$
    \mu_{n,u,\delta}(A)=\frac{\nu_n(A\cap\Sigma_{n,\delta}(u))}{\nu_n(\Sigma_{n,\delta}(u))}.
    $$

    It is not defined for the other shells.

2. The upper and lower microcanonical Boltzmann entropy densities at $u\in\mathbb R$ are the limits

    $$
    \overline s(u)=\lim_{\delta\downarrow0}\limsup_{n\to\infty}\frac1{V_n}\log\nu_n(\Sigma_{n,\delta}(u)),
    \qquad
    \underline s(u)=\lim_{\delta\downarrow0}\liminf_{n\to\infty}\frac1{V_n}\log\nu_n(\Sigma_{n,\delta}(u)),
    $$

    in units with $k_B=1$, where $\log0=-\infty$ and $\log\infty=\infty$. Both limits exist in $[-\infty,\infty]$.

3. When $\underline s(u)=\overline s(u)$ for every $u\in\mathbb R$, the common function $s:\mathbb R\to[-\infty,\infty]$ is called the microcanonical Boltzmann entropy density. Otherwise no entropy density is defined.

4. If every $\nu_n$ is a probability measure and the laws of the $h_n$ under $\nu_n$ satisfy the [large deviation principle at speed](../../../Probability/large-deviations/large-deviation-principle/satisfies-ldpat-speed.md) $V_n$ with rate function $I:\mathbb R\to[0,\infty]$, then the entropy density exists and $s(u)=-I(u)$ for every $u\in\mathbb R$.

See [Corrected Liouville measure of a classical particle system](corrected-liouville-measure.md) for the reference measure of particles in a bounded region.

## Remarks

The shells grow with $\delta$, so the upper and lower limits in $n$ of $V_n^{-1}\log\nu_n(\Sigma_{n,\delta}(u))$ are nondecreasing functions of $\delta$, and the limits as $\delta\downarrow0$ are their infima over $\delta>0$. This is not part of the definition.

## Sources

- D. Ruelle, *Statistical Mechanics: Rigorous Results*, W. A. Benjamin, 1969 (reprinted World Scientific, 1999), Chapter 3, §§3.1–3.4, [doi:10.1142/4090](https://doi.org/10.1142/4090).
- R. S. Ellis, *Entropy, Large Deviations, and Statistical Mechanics*, Grundlehren der mathematischen Wissenschaften 271, Springer, 1985, Chapter I and §II.4, [doi:10.1007/978-1-4613-8533-2](https://doi.org/10.1007/978-1-4613-8533-2).
- H. Touchette, "Equivalence and nonequivalence of ensembles: Thermodynamic, macrostate, and measure levels", *Journal of Statistical Physics* 159 (2015), 987–1016, §2, [doi:10.1007/s10955-015-1212-2](https://doi.org/10.1007/s10955-015-1212-2).
