# Energy of an equatorial Kelvin wave coupled to dispersive modes

Let $I\subseteq\mathbb R$ be an open interval of slow time $\tau$, let $m\ge0$ be an integer and let $\gamma_1,\ldots,\gamma_m\in\mathbb R$ be coupling constants. Let $K:\mathbb R\times I\to\mathbb R$, written $K(\theta,\tau)$ with phase $\theta\in\mathbb R$ and $\tau\in I$, be continuously differentiable in both variables jointly and $2\pi$-periodic in $\theta$. Let $R_1,\ldots,R_m:I\to\mathbb C$ be differentiable. With $i^2=-1$, write

$$
\widehat K(j,\tau)=\frac{1}{2\pi}\int_0^{2\pi}K(\theta,\tau)e^{-ij\theta}\,d\theta.
$$

Suppose that, for all $\tau\in I$ and $\theta\in\mathbb R$,

$$
\begin{aligned}
\partial_\tau K+\partial_\theta(K^2/2)
 &=\sum_{j=1}^m\gamma_j\big(R_j e^{ij\theta}+\overline{R_j}e^{-ij\theta}\big),\\
\frac{dR_j}{d\tau}&=-\gamma_j\widehat K(j,\tau)\quad(1\le j\le m),
\end{aligned}
$$

where the bar denotes complex conjugation and sums over no index are zero. Then the energy

$$
E(\tau)=\int_0^{2\pi}\frac{K(\theta,\tau)^2}{2}\,d\theta
 +2\pi\sum_{j=1}^m |R_j(\tau)|^2
$$

has the same value at all $\tau\in I$.

See [Matsuno equatorial wave spectrum and the equatorial Kelvin wave](equatorial-beta-plane-kelvin-and-matsuno-waves.md) for the linear Kelvin wave.

## Remarks

In the reduced model for topographic resonance, $K$ is the amplitude of the equatorial Kelvin wave, $R_1,\ldots,R_m$ are the amplitudes of $m\ge1$ dispersive modes, and the constants $\gamma_j$ measure their coupling through topography. For $m=0$ the first equation is the inviscid Burgers equation $\partial_\tau K+\partial_\theta(K^2/2)=0$. This is not part of the formal statement.

On every interval on which the solution is smooth, the energy is constant, also when the interval contains one or both of its endpoints, since $E$ is constant in the interior and continuous on the whole interval. This is not part of the formal statement.

The source's claims beyond the statement above. In the first baroclinic example, the Kelvin wave couples through topography to a Rossby mode at its first harmonic and to Yanai modes at its second and fourth harmonics (§2d, p. 4122, (2.15)).

## Proof sketch

Argument given here; not taken from the source. Multiply the first equation by $K$. The left side becomes $\partial_\tau(K^2/2)+\partial_\theta(K^3/3)$, and the integral of $\partial_\theta(K^3/3)$ over one period is zero because $K$ is $2\pi$-periodic; compare the [oriented integral balance law](../../../Analysis/ordinary-differential-equations/mechanical-and-engineering-models/continuum-balances/has-deriv-at-integral-of-local-conservat.md). Since $K$ is real, $\int_0^{2\pi}Ke^{ij\theta}\,d\theta=2\pi\overline{\widehat K(j,\tau)}$, so

$$
\frac{d}{d\tau}\int_0^{2\pi}\frac{K^2}{2}\,d\theta=4\pi\sum_{j=1}^m\gamma_j\operatorname{Re}\big(R_j\overline{\widehat K(j,\tau)}\big).
$$

By the [derivative of the squared norm](../../../Analysis/hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md) on $\mathbb C$, viewed as a real inner product space, and the [chain rule](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md), the second equation gives

$$
\frac{d}{d\tau}\,2\pi|R_j|^2=-4\pi\gamma_j\operatorname{Re}\big(R_j\overline{\widehat K(j,\tau)}\big).
$$

Summing the rates of the modes over $j$ and adding the rate of the wave energy gives $E'(\tau)=0$ for every $\tau\in I$; for $m=0$ the sum is empty. So $E$ is constant on the interval $I$.

## Sources

- A. J. Majda, R. R. Rosales, E. G. Tabak and C. V. Turner, [*Interaction of Large-Scale Equatorial Waves and Dispersion of Kelvin Waves through Topographic Resonances*](https://math.nyu.edu/inmemoriam/majda/pdfFiles/JAS%201999%20Majda%20Tabak%20Rosales%20Turner.pdf), Journal of the Atmospheric Sciences 56 (1999), pp. 4120–4123. Sections 2b–2c give the Kelvin harmonics and the $2\pi$ phase convention, especially the paragraph after (2.14). Section 2d, (2.15), gives the Rossby and Yanai example. The amplitudes $K,R_j$, slow time $\tau$ and real couplings $\gamma_j$ here are those of §3, (3.1)–(3.2), p. 4122, without further rescaling. The integral defining $\widehat K$ makes explicit the coefficient convention in the calculation before (3.4), p. 4123. Section 3a, (3.4)–(3.5), gives the smoothness qualification and the multiwave energy, including the factor $2\pi$ on the modal sum.
