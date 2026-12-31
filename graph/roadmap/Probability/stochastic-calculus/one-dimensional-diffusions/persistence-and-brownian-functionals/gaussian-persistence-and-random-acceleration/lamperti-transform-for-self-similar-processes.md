# Lamperti's correspondence for self-similar processes

Exponential rescaling in time and space establishes a bijection between $H$-self-similar processes on $(0, \infty)$ and strictly stationary processes on $\mathbb{R}$, converting algebraic persistence decay into exponential persistence decay.

Fix a self-similarity index $H > 0$. A real-valued stochastic process $(Y_t)_{t > 0}$ is **$H$-self-similar** if for every $c > 0$, $(Y_{ct})_{t > 0} \stackrel{d}{=} (c^H Y_t)_{t > 0}$ in the sense of equality of all finite-dimensional distributions.

**Bijection with stationary processes.** If $(Y_t)_{t > 0}$ is $H$-self-similar, then the **Lamperti-transformed process**

$$
X_T = e^{-H T} Y_{e^T} \qquad (T \in \mathbb{R})
$$

is strictly stationary: $(X_{T+h})_{T \in \mathbb{R}}$ and $(X_T)_{T \in \mathbb{R}}$ have the same finite-dimensional distributions for every $h \in \mathbb{R}$. Conversely, if $(X_T)_{T \in \mathbb{R}}$ is strictly stationary, then $Y_t = t^H X_{\ln t}$ ($t > 0$) is $H$-self-similar, and the two maps are mutual inverses.

**Persistence correspondence.** Assume in addition that $Y$ (equivalently $X$) has continuous sample paths. Because $e^{-HT} > 0$, the sign of $Y_t$ agrees with the sign of $X_{\ln t}$ for every $t > 0$. Setting $T = \ln s$ and using the stationarity of $X$ gives, for any $0 < t_0 < t$,

$$
\mathbb{P}\!\left(\inf_{s \in [t_0, t]} Y_s \ge 0\right) = \mathbb{P}\!\left(\inf_{T \in [0, \ln(t / t_0)]} X_T \ge 0\right),
$$

so, for a finite $\theta \ge 0$, the process $(-X_T)_{T \ge 0}$ has [persistence exponent](stationary-gaussian-persistence-exponent.md) $\theta$ if and only if the left-hand side is $(t / t_0)^{-\theta + o(1)}$ as $t \to \infty$, which for $\theta > 0$ is a power-law persistence decay for $Y$.

## Depends on

- [Persistence exponent of a real process](stationary-gaussian-persistence-exponent.md)

## Proof depends on

- [Persistence exponent of a real process](stationary-gaussian-persistence-exponent.md)

## Sources

- J. Lamperti, *Semi-stable stochastic processes*, Trans. Amer. Math. Soc. 104(1) (1962), 62–78, §1, the correspondence (7), p. 64, [AMS](https://doi.org/10.1090/S0002-9947-1962-0138128-7).
- A. J. Bray, S. N. Majumdar, and G. Schehr, *Persistence and first-passage properties in nonequilibrium systems*, Adv. Phys. 62(3) (2013), 225–361, Section 2.2, [Taylor & Francis](https://doi.org/10.1080/00018732.2013.803819).
