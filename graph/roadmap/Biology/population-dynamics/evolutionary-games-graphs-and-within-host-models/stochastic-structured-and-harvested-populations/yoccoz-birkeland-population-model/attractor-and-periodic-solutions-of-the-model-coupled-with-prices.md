# Attractor and periodic solutions of the Yoccoz–Birkeland model coupled with prices

**Theorem (Theorems 4.10–4.11).** In the coupled livestock–market model (3.8a)–(3.8c), assuming no mortality before the end of reproduction (no survival factor $\varsigma(a)$ in the integral), a price-dependent fraction $R(P) \in [R_0, R_1] \subseteq [0,1]$ of newborn females is kept for reproduction while all males and the remaining females (weight $2 - R$) are sent to slaughter over ages $[\Omega_0, \Omega_1]$: $N_r(t) = \int_{A_0}^{A_1} N_r(t-a)\,m(N_r(t-a))\,m_\rho(t-a)\,R(P(t-a))\,da$ (Eq. (3.8a)), slaughter supply $S(t)$ averages $N_r(t-a)\,m(N_r(t-a))\,m_\rho(t-a)\,(2 - R(P(t-a)))$ over $[\Omega_0, \Omega_1]$ (Eq. (3.8c)), and the commodity price obeys $P'/P = \lambda\,\frac{D(P) - S}{D(P) + S}$ (Eq. (3.8b)). Under the standing assumptions at the start of Section 4—in particular, strictly decreasing, locally Lipschitz demand $D$ with $\lim_{P\to\infty} D(P) = 0$, seasonal integral bounds $0 < c_0 \le \int_{A_0}^{A_1} m_\rho(t-a)\,da \le c_1$ (Eq. (4.1)), and the induced supply bounds $S_{min}, S_{max}$ (Eqs. (4.2)–(4.3))—if $m_0 R_0 c_0 > 2$, $D(0) > S_{max}$, and $S_{min} > 0$ (Eqs. (4.7)–(4.9)), then the time-one map $\Pi$ of the coupled system has an attractor $\Lambda_P$, a non-empty compact set with $\Pi(\Lambda_P)=\Lambda_P$, whose basin contains every initial datum $(N_0,P_0)$ with $N_0>0$ almost everywhere on $[-A_1,0]$ and $P_0(0)>0$ (semi-trivial solutions such as $P\equiv0$ when $P_0(0)=0$ show that the basin is not everything), and the coupled system admits a non-trivial 1-periodic solution.

Here $A_0$ is the maturation age, $A_1$ the maximal age and $m(N)$ the density-dependent fertility, with the scale $m_0$ in its bounds.

## Remarks

In the source, simulations show chaotic price cycles.

## Depends on

None.

## Proof depends on

None.

## Expansion

The text gives the model and its assumptions only in part. A good expansion takes the rest from the article and states, on separate pages:

- the coupled model (3.8a)–(3.8c) as a definition, with the space of initial data, the seasonal factor $m_\rho$ and all standing assumptions at the start of Section 4;
- the attractor of the time-one map with its basin, and the non-trivial 1-periodic solution, each with the number of its theorem and exactly the assumptions that it needs.

## Related results

- [Invariant compact set and attractor of the Yoccoz–Birkeland integral equation](invariant-compact-set-of-the-yoccoz-birkeland-integral-equation.md): the model without prices. Its theorem is not used for the coupled model.

## Sources

- Sylvain Arlot, Stefano Marmi and Duccio Papini, "Coupling the Yoccoz–Birkeland population model with price dynamics: chaotic livestock commodities market cycles", arXiv:1803.05404 (2018), Eqs. (3.8a)–(3.8c), for the model, and Section 4 (Propositions 4.2, 4.4, Theorems 4.10–4.11), <https://doi.org/10.48550/arXiv.1803.05404>. Published version: Nonlinearity, Volume 32 (2019), Number 7, 2564-2592, <https://doi.org/10.1088/1361-6544/ab0eb7>.
