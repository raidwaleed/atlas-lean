# Persistence exponents for fractional Brownian motion and non-Markovian Gaussian fields

Fractional Brownian motion of Hurst index $H \in (0, 1)$ has exact persistence exponent $\theta = 1 - H$, while general stationary Gaussian processes with nonnegative correlations satisfy a rigorous continuity criterion for their persistence exponents.

**Molchan's theorem for fractional Brownian motion.** Let $(B_t^H)_{t \ge 0}$ be a standard fractional Brownian motion with Hurst parameter $H \in (0, 1)$ and covariance $\mathbb{E}[B_s^H B_t^H] = \frac{1}{2}(s^{2H} + t^{2H} - |t - s|^{2H})$. Then for every $x_0 > 0$,

$$
\lim_{T \to \infty} \frac{\ln \mathbb{P}\bigl(\sup_{0 \le t \le T} B_t^H < x_0\bigr)}{\ln T} = -(1 - H),
$$

so the persistence exponent of $B^H$ is exactly $\theta(H) = 1 - H$ (recovering $\theta(1/2) = 1/2$ for Brownian motion).

**Dembo–Mukherjee continuity of persistence exponents.** All processes below are separable, so that the probabilities of their suprema are those of suprema over countable dense sets of times. For a centered, unit-variance, stationary Gaussian process $(Z_t)_{t\ge0}$ with nonnegative autocorrelation $A(\tau)=\mathbb{E}[Z_0Z_\tau]$, the limit

$$
b(A)=-\lim_{T\to\infty}\frac{1}{T}\ln\mathbb{P}\Bigl(\sup_{0\le t\le T}Z_t<0\Bigr)
$$

exists in $[0,\infty]$. Let $Z^{(k)}$, $1\le k\le\infty$, be such processes, with autocorrelations $A_k$, and put $S^{(k)}_M=\sup_{0\le t\le M}Z^{(k)}_t$. Suppose that

1. $\limsup_{k,\tau\to\infty}\ln A_k(\tau)/\ln\tau<-1$;
2. $\limsup_{M\to\infty}\frac{1}{M}\ln\mathbb{P}\bigl(S^{(\infty)}_M<M^{-\eta}\bigr)=-b(A_\infty)$ for every $\eta>0$;
3. there are $\zeta>0$ and $M_1<\infty$ such that for every $z\in[0,\zeta]$ and every $M\ge M_1$

    $$
    \mathbb{P}\bigl(S^{(\infty)}_M<z\bigr)\le\liminf_{k\to\infty}\mathbb{P}\bigl(S^{(k)}_M<z\bigr)\le\limsup_{k\to\infty}\mathbb{P}\bigl(S^{(k)}_M<z\bigr)\le\mathbb{P}\bigl(S^{(\infty)}_M\le z\bigr).
    $$

Then $b(A_k)\to b(A_\infty)$, the value $+\infty$ included. Condition 2 holds when $Z^{(\infty)}$ has continuous sample paths and $A_\infty$ is decreasing with

$$
\inf_{0<t\le h}\frac{A_\infty(\theta t)-A_\infty(t)}{1-A_\infty(t)}>0
$$

for every finite $h>0$ and every $\theta\in(0,1)$. Condition 3 holds when $A_k\to A_\infty$ pointwise and, for some $\eta>1$,

$$
\limsup_{u\downarrow 0}\,|\ln u|^{\eta}\sup_{1\le k\le\infty}\Bigl(2-2\inf_{0\le\tau\le u}A_k(\tau)\Bigr)<\infty.
$$

Dembo and Mukherjee prove their Lemma 1.1 with their Lemma 1.8, which contains this last criterion. By Lemma 1.1, the persistence exponent of the stationary process with autocorrelation $(\operatorname{sech}(\tau/2))^{d/2}$ lies between $\sqrt{d/2}\,b_0$ and $(d/2)\,b_0$, where $b_0$ is its value for $d=2$. For the $d$-dimensional heat equation started from white noise, the probability that the solution does not vanish at a fixed point for $t\in[1,T]$ is $T^{-b+o(1)}$, with $b$ this exponent.

## Depends on


- [Persistence exponent of a real process](stationary-gaussian-persistence-exponent.md)
- [Slepian's comparison inequality and existence of the persistence exponent](slepian-comparison-inequality-for-gaussian-persistence.md)
- [Lamperti's correspondence for self-similar processes](lamperti-transform-for-self-similar-processes.md)
- [Standard fractional Brownian motion](fractional-brownian-motion.md)

## Proof depends on


- [Slepian's comparison inequality and existence of the persistence exponent](slepian-comparison-inequality-for-gaussian-persistence.md)
- [Lamperti's correspondence for self-similar processes](lamperti-transform-for-self-similar-processes.md)
- [First hitting-time scaling for fractional Brownian motion](fractional-brownian-hitting-time-scaling.md)

## Expansion

1. Prove existence of standard fractional Brownian motion for $H\in(0,1)$: establish that the defining covariance kernel is positive semidefinite and use Gaussian increment moments and Kolmogorov continuity to obtain a continuous version.
2. Establish Molchan’s upper and lower bounds for $\mathbb P(\sup_{0\le t\le T} B_t^H<1)$, including the time-reversal and self-similarity argument for the inverse exponential functional, its relation to the expected maximum on $[0,1]$, and the deduction of the two bounds. The hitting-time scaling law handles only the reduction from other positive levels to level one.
3. Establish the Newell–Rosenblatt upper and lower persistence bounds for stationary Gaussian processes with $C(t)\ge 0$ and $\int_0^\infty C(t)\,dt<\infty$.
4. Prove the continuity of $b(A)$ stated above under its three conditions, with the two sufficient conditions given there, and derive explicit Slepian comparison bounds for the $d$-dimensional heat-equation correlation $C_d(t)=(\operatorname{sech}(t/2))^{d/2}$.

## Sources

- G. M. Molchan, *Maximum of a fractional Brownian motion: probabilities of small values*, Commun. Math. Phys. 205 (1999), 97–111, Theorem 1, [Springer](https://doi.org/10.1007/s002200050669).
- G. F. Newell and M. Rosenblatt, *Zero crossing probabilities for Gaussian stationary processes*, Ann. Math. Statist. 33(4) (1962), 1306–1313, [Project Euclid](https://doi.org/10.1214/aoms/1177704363).
- A. Dembo and S. Mukherjee, *No zero-crossings for random polynomials and the heat equation*, Ann. Probab. 43(1) (2015), 85–118, Theorem 1.6, [Project Euclid](https://doi.org/10.1214/13-AOP878); Remark 1.7 and Lemma 1.8, and for the heat equation Lemma 1.1, Remark 1.2 and (1.12); read as arXiv:1208.2382v4, Sections 1.1–1.3, pp. 3–7.
- F. Aurzada and T. Simon, *Persistence probabilities and exponents*, in *Lévy Matters V*, Lecture Notes in Mathematics 2149, Springer (2015), 183–224, Sections 2–4, [Springer](https://doi.org/10.1007/978-3-319-23138-9_3).
